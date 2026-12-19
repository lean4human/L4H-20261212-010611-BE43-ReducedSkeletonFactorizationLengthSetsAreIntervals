import Target

private def beValid (a : AddMonoidAlgebra ℕ ℝ × ℕ) : Prop :=
  a.1 ≠ 0 ∧
  (∀ t : ℝ, a.1.coeff t = a.1.coeff (-t)) ∧
  a.2 ≤ a.1.coeff 0 ∧
  a.2 % 2 = a.1.coeff 0 % 2

private noncomputable def beId : AddMonoidAlgebra ℕ ℝ × ℕ := (1, 1)

private def beAtom (a : AddMonoidAlgebra ℕ ℝ × ℕ) : Prop :=
  beValid a ∧ a ≠ beId ∧
  (∀ b c : AddMonoidAlgebra ℕ ℝ × ℕ,
    beValid b → beValid c → b * c = a → b = beId ∨ c = beId)

private def beHasLength (a : AddMonoidAlgebra ℕ ℝ × ℕ) (n : ℕ) : Prop :=
  ∃ factors : List (AddMonoidAlgebra ℕ ℝ × ℕ),
    (∀ b ∈ factors, beAtom b) ∧ factors.prod = a ∧ factors.length = n

private noncomputable def mkC (c m : ℕ) : AddMonoidAlgebra ℕ ℝ × ℕ :=
  (AddMonoidAlgebra.single 0 c, m)

private lemma mkC_mul (c1 m1 c2 m2 : ℕ) :
    mkC c1 m1 * mkC c2 m2 = mkC (c1 * c2) (m1 * m2) := by
  apply Prod.ext
  · simp [mkC, AddMonoidAlgebra.single_mul_single]
  · rfl

private lemma mkC_one_eq_id : mkC 1 1 = beId := by
  apply Prod.ext
  · simp [mkC, beId, AddMonoidAlgebra.one_def]
  · rfl

private lemma coeff_single_apply (c : ℕ) (t : ℝ) :
    (AddMonoidAlgebra.single (0 : ℝ) c).coeff t = if (0 : ℝ) = t then c else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma mkC_valid {c m : ℕ} (hc : c ≠ 0) (hm : m ≤ c) (hpar : m % 2 = c % 2) :
    beValid (mkC c m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h0 : (AddMonoidAlgebra.single (0 : ℝ) c).coeff 0 = 0 := by
      change (mkC c m).1.coeff 0 = 0
      rw [h]; simp
    simp at h0
    exact hc h0
  · intro t
    change (AddMonoidAlgebra.single (0 : ℝ) c).coeff t =
      (AddMonoidAlgebra.single (0 : ℝ) c).coeff (-t)
    rw [coeff_single_apply, coeff_single_apply]
    by_cases ht : (0 : ℝ) = t
    · subst ht; simp
    · have hnt : (0 : ℝ) ≠ -t := by intro h; exact ht (by linarith)
      simp [ht, hnt]
  · change m ≤ (AddMonoidAlgebra.single (0 : ℝ) c).coeff 0
    simp [hm]
  · change m % 2 = (AddMonoidAlgebra.single (0 : ℝ) c).coeff 0 % 2
    simp [hpar]

private lemma coeff_ne_zero {f : AddMonoidAlgebra ℕ ℝ} (hf : f ≠ 0) :
    f.coeff ≠ 0 := by
  intro h
  apply hf
  ext t
  have := congrArg (fun g : ℝ →₀ ℕ => g t) h
  simpa using this

private lemma max_support_nonneg {f : AddMonoidAlgebra ℕ ℝ} (hf : f ≠ 0)
    (hsym : ∀ t : ℝ, f.coeff t = f.coeff (-t)) :
    0 ≤ f.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hf)) := by
  set M := f.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hf))
  have hM : M ∈ f.coeff.support := Finset.max'_mem _ _
  have hneg : -M ∈ f.coeff.support := by
    rw [Finsupp.mem_support_iff] at hM ⊢
    rw [← hsym M]
    exact hM
  have hle : -M ≤ M := Finset.le_max' _ _ hneg
  linarith

private lemma support_subset_zero_of_max_eq_zero {f : AddMonoidAlgebra ℕ ℝ} (hf : f ≠ 0)
    (hsym : ∀ t : ℝ, f.coeff t = f.coeff (-t))
    (hmax : f.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hf)) = 0) :
    f = AddMonoidAlgebra.single 0 (f.coeff 0) := by
  ext t
  rw [coeff_single_apply]
  by_cases ht : (0 : ℝ) = t
  · subst ht; simp
  · simp only [ht, ↓reduceIte]
    by_contra hne
    have ht_mem : t ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
    have hnt_mem : -t ∈ f.coeff.support := by
      rw [Finsupp.mem_support_iff]
      rw [← hsym t]
      exact hne
    have h1 : t ≤ 0 := hmax ▸ Finset.le_max' _ _ ht_mem
    have h2 : -t ≤ 0 := hmax ▸ Finset.le_max' _ _ hnt_mem
    exact ht (by linarith)

private lemma mul_coeff_max_pos {f g : AddMonoidAlgebra ℕ ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    0 < (f * g).coeff
      (f.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hf)) +
       g.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hg))) := by
  set M1 := f.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hf))
  set M2 := g.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hg))
  have hM1 : M1 ∈ f.coeff.support := Finset.max'_mem _ _
  have hM2 : M2 ∈ g.coeff.support := Finset.max'_mem _ _
  rw [AddMonoidAlgebra.coeff_mul]
  have hpos : 0 < f.coeff M1 * g.coeff M2 := by
    have h1 : 0 < f.coeff M1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hM1)
    have h2 : 0 < g.coeff M2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hM2)
    exact Nat.mul_pos h1 h2
  have hsum : (f.coeff.sum fun a1 b1 => g.coeff.sum fun a2 b2 =>
      if a1 + a2 = M1 + M2 then b1 * b2 else 0) =
      ∑ p ∈ (f.coeff.support ×ˢ g.coeff.support),
        if p.1 + p.2 = M1 + M2 then f.coeff p.1 * g.coeff p.2 else 0 := by
    rw [Finset.sum_product]
    rfl
  rw [hsum]
  have hmem2 : (M1, M2) ∈ f.coeff.support ×ˢ g.coeff.support := Finset.mem_product.mpr ⟨hM1, hM2⟩
  have hle := Finset.single_le_sum
    (f := fun p : ℝ × ℝ => if p.1 + p.2 = M1 + M2 then f.coeff p.1 * g.coeff p.2 else 0)
    (fun _ _ => Nat.zero_le _) hmem2
  simp only [↓reduceIte] at hle
  exact lt_of_lt_of_le hpos hle

private lemma mul_eq_single_zero {f g : AddMonoidAlgebra ℕ ℝ} {c : ℕ}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hsymf : ∀ t : ℝ, f.coeff t = f.coeff (-t))
    (hsymg : ∀ t : ℝ, g.coeff t = g.coeff (-t))
    (hmul : f * g = AddMonoidAlgebra.single 0 c) :
    f = AddMonoidAlgebra.single 0 (f.coeff 0) ∧
    g = AddMonoidAlgebra.single 0 (g.coeff 0) ∧
    f.coeff 0 * g.coeff 0 = c := by
  have h1 := max_support_nonneg hf hsymf
  have h2 := max_support_nonneg hg hsymg
  have hpos := mul_coeff_max_pos hf hg
  rw [hmul, coeff_single_apply] at hpos
  have hsum : f.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hf)) +
      g.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hg)) = 0 := by
    by_contra hne
    have hne' : (0 : ℝ) ≠ f.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hf)) +
        g.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hg)) := Ne.symm hne
    simp [hne'] at hpos
  have hm1 : f.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hf)) = 0 := by linarith
  have hm2 : g.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hg)) = 0 := by linarith
  have hf' := support_subset_zero_of_max_eq_zero hf hsymf hm1
  have hg' := support_subset_zero_of_max_eq_zero hg hsymg hm2
  refine ⟨hf', hg', ?_⟩
  have hprod : AddMonoidAlgebra.single (0 : ℝ) (f.coeff 0 * g.coeff 0) =
      AddMonoidAlgebra.single (0 : ℝ) c := by
    calc AddMonoidAlgebra.single (0 : ℝ) (f.coeff 0 * g.coeff 0)
        = AddMonoidAlgebra.single (0 : ℝ) (f.coeff 0) *
          AddMonoidAlgebra.single (0 : ℝ) (g.coeff 0) := by
            simp [AddMonoidAlgebra.single_mul_single]
      _ = f * g := by rw [← hf', ← hg']
      _ = AddMonoidAlgebra.single (0 : ℝ) c := hmul
  have h0 := congrArg (fun x : AddMonoidAlgebra ℕ ℝ => x.coeff 0) hprod
  simp at h0
  exact h0

private lemma factor_mkC {b c : AddMonoidAlgebra ℕ ℝ × ℕ} {n k : ℕ}
    (hb : beValid b) (hc : beValid c) (hbc : b * c = mkC n k) :
    ∃ c1 m1 c2 m2 : ℕ,
      b = mkC c1 m1 ∧ c = mkC c2 m2 ∧
      c1 ≠ 0 ∧ c2 ≠ 0 ∧
      m1 ≤ c1 ∧ m1 % 2 = c1 % 2 ∧
      m2 ≤ c2 ∧ m2 % 2 = c2 % 2 ∧
      c1 * c2 = n ∧ m1 * m2 = k := by
  have h1 : b.1 * c.1 = AddMonoidAlgebra.single 0 n := congrArg Prod.fst hbc
  have h2 : b.2 * c.2 = k := congrArg Prod.snd hbc
  obtain ⟨hb1, hc1, hprod⟩ := mul_eq_single_zero hb.1 hc.1 hb.2.1 hc.2.1 h1
  refine ⟨b.1.coeff 0, b.2, c.1.coeff 0, c.2, Prod.ext hb1 rfl, Prod.ext hc1 rfl,
    ?_, ?_, hb.2.2.1, hb.2.2.2, hc.2.2.1, hc.2.2.2, hprod, h2⟩
  · intro hz
    apply hb.1
    rw [hb1, hz]
    simp
  · intro hz
    apply hc.1
    rw [hc1, hz]
    simp

private lemma mkC_ne_id {c m : ℕ} (hc : c ≠ 1) : mkC c m ≠ beId := by
  intro h
  have h1 := congrArg (fun x : AddMonoidAlgebra ℕ ℝ × ℕ => x.1.coeff 0) h
  change (AddMonoidAlgebra.single (0 : ℝ) c).coeff 0 = (1 : AddMonoidAlgebra ℕ ℝ).coeff 0 at h1
  rw [AddMonoidAlgebra.one_def] at h1
  simp at h1
  exact hc h1

private lemma atom_2_2 : beAtom (mkC 2 2) := by
  refine ⟨mkC_valid (by decide) (by decide) (by decide), mkC_ne_id (by decide), ?_⟩
  intro b c hb hc hbc
  obtain ⟨c1, m1, c2, m2, rfl, rfl, hc1, hc2, hm1, hp1, hm2, hp2, hcm, hmm⟩ := factor_mkC hb hc hbc
  have hc1le : c1 ≤ 2 := Nat.le_of_dvd (by decide) ⟨c2, hcm.symm⟩
  have hc2le : c2 ≤ 2 := Nat.le_of_dvd (by decide) ⟨c1, by rw [mul_comm]; exact hcm.symm⟩
  interval_cases c1 <;> interval_cases c2 <;> try omega
  · left; have hm1e : m1 = 1 := by omega
    rw [hm1e]; exact mkC_one_eq_id
  · right; have hm2e : m2 = 1 := by omega
    rw [hm2e]; exact mkC_one_eq_id

private lemma atom_3_1 : beAtom (mkC 3 1) := by
  refine ⟨mkC_valid (by decide) (by decide) (by decide), mkC_ne_id (by decide), ?_⟩
  intro b c hb hc hbc
  obtain ⟨c1, m1, c2, m2, rfl, rfl, hc1, hc2, hm1, hp1, hm2, hp2, hcm, hmm⟩ := factor_mkC hb hc hbc
  have hc1le : c1 ≤ 3 := Nat.le_of_dvd (by decide) ⟨c2, hcm.symm⟩
  have hc2le : c2 ≤ 3 := Nat.le_of_dvd (by decide) ⟨c1, by rw [mul_comm]; exact hcm.symm⟩
  interval_cases c1 <;> interval_cases c2 <;> try omega
  · left; have hm1e : m1 = 1 := by omega
    rw [hm1e]; exact mkC_one_eq_id
  · right; have hm2e : m2 = 1 := by omega
    rw [hm2e]; exact mkC_one_eq_id

private lemma atom_4_2 : beAtom (mkC 4 2) := by
  refine ⟨mkC_valid (by decide) (by decide) (by decide), mkC_ne_id (by decide), ?_⟩
  intro b c hb hc hbc
  obtain ⟨c1, m1, c2, m2, rfl, rfl, hc1, hc2, hm1, hp1, hm2, hp2, hcm, hmm⟩ := factor_mkC hb hc hbc
  have hc1le : c1 ≤ 4 := Nat.le_of_dvd (by decide) ⟨c2, hcm.symm⟩
  have hc2le : c2 ≤ 4 := Nat.le_of_dvd (by decide) ⟨c1, by rw [mul_comm]; exact hcm.symm⟩
  interval_cases c1 <;> interval_cases c2 <;> try omega
  · left; have hm1e : m1 = 1 := by omega
    rw [hm1e]; exact mkC_one_eq_id
  · interval_cases m1 <;> interval_cases m2 <;> omega
  · right; have hm2e : m2 = 1 := by omega
    rw [hm2e]; exact mkC_one_eq_id

private lemma atom_6_4 : beAtom (mkC 6 4) := by
  refine ⟨mkC_valid (by decide) (by decide) (by decide), mkC_ne_id (by decide), ?_⟩
  intro b c hb hc hbc
  obtain ⟨c1, m1, c2, m2, rfl, rfl, hc1, hc2, hm1, hp1, hm2, hp2, hcm, hmm⟩ := factor_mkC hb hc hbc
  have hc1le : c1 ≤ 6 := Nat.le_of_dvd (by decide) ⟨c2, hcm.symm⟩
  have hc2le : c2 ≤ 6 := Nat.le_of_dvd (by decide) ⟨c1, by rw [mul_comm]; exact hcm.symm⟩
  interval_cases c1 <;> interval_cases c2 <;> try omega
  · left; have hm1e : m1 = 1 := by omega
    rw [hm1e]; exact mkC_one_eq_id
  · interval_cases m1 <;> interval_cases m2 <;> omega
  · interval_cases m1 <;> interval_cases m2 <;> omega
  · right; have hm2e : m2 = 1 := by omega
    rw [hm2e]; exact mkC_one_eq_id

private lemma not_atom_6_2 : ¬ beAtom (mkC 6 2) := by
  intro h
  have hdisj := h.2.2 (mkC 2 2) (mkC 3 1)
    (mkC_valid (by decide) (by decide) (by decide))
    (mkC_valid (by decide) (by decide) (by decide))
    (by rw [mkC_mul])
  rcases hdisj with h1 | h2
  · exact mkC_ne_id (by decide) h1
  · exact mkC_ne_id (by decide) h2

private lemma not_atom_4_4 : ¬ beAtom (mkC 4 4) := by
  intro h
  have hdisj := h.2.2 (mkC 2 2) (mkC 2 2)
    (mkC_valid (by decide) (by decide) (by decide))
    (mkC_valid (by decide) (by decide) (by decide))
    (by rw [mkC_mul])
  rcases hdisj with h1 | h2
  · exact mkC_ne_id (by decide) h1
  · exact mkC_ne_id (by decide) h2

private lemma valid_mul {a b : AddMonoidAlgebra ℕ ℝ × ℕ}
    (ha : beValid a) (hb : beValid b) :
    a.1 * b.1 ≠ 0 ∧ ∀ t : ℝ, (a.1 * b.1).coeff t = (a.1 * b.1).coeff (-t) := by
  refine ⟨?_, ?_⟩
  · intro h0
    have hpos := mul_coeff_max_pos ha.1 hb.1
    rw [h0] at hpos
    simp at hpos
  · intro t
    have hsum : ∀ x : ℝ, (a.1 * b.1).coeff x =
        ∑ p ∈ (a.1.coeff.support ×ˢ b.1.coeff.support),
          if p.1 + p.2 = x then a.1.coeff p.1 * b.1.coeff p.2 else 0 := by
      intro x
      rw [AddMonoidAlgebra.coeff_mul, Finset.sum_product]
      rfl
    rw [hsum t, hsum (-t)]
    refine Finset.sum_bij (fun p _ => (-p.1, -p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product] at hp ⊢
      refine ⟨?_, ?_⟩
      · rw [Finsupp.mem_support_iff, ← ha.2.1 p.1]
        exact Finsupp.mem_support_iff.mp hp.1
      · rw [Finsupp.mem_support_iff, ← hb.2.1 p.2]
        exact Finsupp.mem_support_iff.mp hp.2
    · intro p1 _ p2 _ heq
      have h1 : -p1.1 = -p2.1 := congrArg Prod.fst heq
      have h2 : -p1.2 = -p2.2 := congrArg Prod.snd heq
      exact Prod.ext (by linarith) (by linarith)
    · intro q hq
      rw [Finset.mem_product] at hq
      refine ⟨(-q.1, -q.2), ?_, by simp⟩
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · rw [Finsupp.mem_support_iff, ← ha.2.1 q.1]
        exact Finsupp.mem_support_iff.mp hq.1
      · rw [Finsupp.mem_support_iff, ← hb.2.1 q.2]
        exact Finsupp.mem_support_iff.mp hq.2
    · intro p _
      have hiff : p.1 + p.2 = t ↔ -p.1 + -p.2 = -t := by constructor <;> intro h <;> linarith
      rw [ha.2.1 p.1, hb.2.1 p.2]
      by_cases h : p.1 + p.2 = t
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]

private lemma not_hasLength_3 : ¬ beHasLength (mkC 24 8) 3 := by
  rintro ⟨factors, hatoms, hprod, hlen⟩
  rcases factors with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
  have hx : beAtom x := hatoms x (by simp)
  have hy : beAtom y := hatoms y (by simp)
  have hz : beAtom z := hatoms z (by simp)
  have hxyz : x * (y * z) = mkC 24 8 := by simpa [List.prod_cons, mul_assoc] using hprod
  have hyz_aux := valid_mul hy.1 hz.1
  have h1 : x.1 * (y.1 * z.1) = AddMonoidAlgebra.single 0 24 := congrArg Prod.fst hxyz
  obtain ⟨hx1, hyz1, hx_prod⟩ := mul_eq_single_zero hx.1.1 hyz_aux.1 hx.1.2.1 hyz_aux.2 h1
  obtain ⟨hy1, hz1, hyz_prod⟩ := mul_eq_single_zero hy.1.1 hz.1.1 hy.1.2.1 hz.1.2.1 hyz1
  set c1 := x.1.coeff 0
  set c2 := y.1.coeff 0
  set c3 := z.1.coeff 0
  set m1 := x.2
  set m2 := y.2
  set m3 := z.2
  have hx_eq : x = mkC c1 m1 := Prod.ext hx1 rfl
  have hy_eq : y = mkC c2 m2 := Prod.ext hy1 rfl
  have hz_eq : z = mkC c3 m3 := Prod.ext hz1 rfl
  have hc_prod : c1 * (c2 * c3) = 24 := by
    have hcoeff : (y.1 * z.1).coeff 0 = c2 * c3 := hyz_prod.symm
    rw [← hcoeff]; exact hx_prod
  have hm_prod : m1 * (m2 * m3) = 8 := by
    have := congrArg Prod.snd hxyz
    simpa [mkC, m1, m2, m3] using this
  have hc1_ge : 2 ≤ c1 := by
    by_contra hlt
    have hc1_ne0 : c1 ≠ 0 := by intro h0; rw [h0] at hc_prod; omega
    have hc1_1 : c1 = 1 := by omega
    have hm1_1 : m1 = 1 := by have := hx.1.2.2.1; have := hx.1.2.2.2; omega
    apply hx.2.1
    rw [hx_eq, hc1_1, hm1_1, mkC_one_eq_id]
  have hc2_ge : 2 ≤ c2 := by
    by_contra hlt
    have hc2_ne0 : c2 ≠ 0 := by intro h0; rw [h0] at hc_prod; omega
    have hc2_1 : c2 = 1 := by omega
    have hm2_1 : m2 = 1 := by have := hy.1.2.2.1; have := hy.1.2.2.2; omega
    apply hy.2.1
    rw [hy_eq, hc2_1, hm2_1, mkC_one_eq_id]
  have hc3_ge : 2 ≤ c3 := by
    by_contra hlt
    have hc3_ne0 : c3 ≠ 0 := by intro h0; rw [h0] at hc_prod; omega
    have hc3_1 : c3 = 1 := by omega
    have hm3_1 : m3 = 1 := by have := hz.1.2.2.1; have := hz.1.2.2.2; omega
    apply hz.2.1
    rw [hz_eq, hc3_1, hm3_1, mkC_one_eq_id]
  have hm1_le : m1 ≤ c1 := hx.1.2.2.1
  have hm2_le : m2 ≤ c2 := hy.1.2.2.1
  have hm3_le : m3 ≤ c3 := hz.1.2.2.1
  have hp1 : m1 % 2 = c1 % 2 := hx.1.2.2.2
  have hp2 : m2 % 2 = c2 % 2 := hy.1.2.2.2
  have hp3 : m3 % 2 = c3 % 2 := hz.1.2.2.2
  have hc1_le : c1 ≤ 6 := by nlinarith
  have hc2_le : c2 ≤ 6 := by nlinarith
  have hc3_le : c3 ≤ 6 := by nlinarith
  have hm1_ne0 : m1 ≠ 0 := by intro h0; rw [h0] at hm_prod; omega
  have hm2_ne0 : m2 ≠ 0 := by intro h0; rw [h0] at hm_prod; omega
  have hm3_ne0 : m3 ≠ 0 := by intro h0; rw [h0] at hm_prod; omega
  interval_cases c1 <;> interval_cases c2 <;> interval_cases c3 <;> try omega
  · interval_cases m1 <;> interval_cases m2 <;> interval_cases m3 <;> try omega
    rw [hz_eq] at hz; exact not_atom_6_2 hz
  · interval_cases m1 <;> interval_cases m2 <;> interval_cases m3 <;> try omega
    rw [hz_eq] at hz; exact not_atom_4_4 hz
  · interval_cases m1 <;> interval_cases m2 <;> interval_cases m3 <;> try omega
    rw [hy_eq] at hy; exact not_atom_4_4 hy
  · interval_cases m1 <;> interval_cases m2 <;> interval_cases m3 <;> try omega
    rw [hy_eq] at hy; exact not_atom_6_2 hy
  · interval_cases m1 <;> interval_cases m2 <;> interval_cases m3 <;> try omega
    rw [hz_eq] at hz; exact not_atom_4_4 hz
  · interval_cases m1 <;> interval_cases m2 <;> interval_cases m3 <;> try omega
    rw [hy_eq] at hy; exact not_atom_4_4 hy
  · interval_cases m1 <;> interval_cases m2 <;> interval_cases m3 <;> try omega
    rw [hx_eq] at hx; exact not_atom_4_4 hx
  · interval_cases m1 <;> interval_cases m2 <;> interval_cases m3 <;> try omega
    rw [hx_eq] at hx; exact not_atom_4_4 hx
  · interval_cases m1 <;> interval_cases m2 <;> interval_cases m3 <;> try omega
    rw [hx_eq] at hx; exact not_atom_6_2 hx

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hlen2 : beHasLength (mkC 24 8) 2 := by
    refine ⟨[mkC 6 4, mkC 4 2], ?_, ?_, rfl⟩
    · intro b hb
      simp at hb
      rcases hb with rfl | rfl
      · exact atom_6_4
      · exact atom_4_2
    · simp [mkC_mul]
  have hlen4 : beHasLength (mkC 24 8) 4 := by
    refine ⟨[mkC 2 2, mkC 2 2, mkC 2 2, mkC 3 1], ?_, ?_, rfl⟩
    · intro b hb
      simp at hb
      rcases hb with rfl | rfl
      · exact atom_2_2
      · exact atom_3_1
    · simp [mkC_mul]
  have hlen3 : beHasLength (mkC 24 8) 3 :=
    h (mkC 24 8) (mkC_valid (by decide) (by decide) (by decide)) (mkC_ne_id (by decide))
      2 3 4 hlen2 hlen4 (by decide) (by decide)
  exact not_hasLength_3 hlen3
