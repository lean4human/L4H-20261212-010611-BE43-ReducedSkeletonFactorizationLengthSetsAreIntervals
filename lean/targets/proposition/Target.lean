import Mathlib

def wishpool_target_prop : Prop :=
  let valid : (AddMonoidAlgebra ℕ ℝ × ℕ) → Prop := fun a =>
    a.1 ≠ 0 ∧
    (∀ t : ℝ, a.1.coeff t = a.1.coeff (-t)) ∧
    a.2 ≤ a.1.coeff 0 ∧
    a.2 % 2 = a.1.coeff 0 % 2
  let identity : AddMonoidAlgebra ℕ ℝ × ℕ := (1, 1)
  let atom : (AddMonoidAlgebra ℕ ℝ × ℕ) → Prop := fun a =>
    valid a ∧ a ≠ identity ∧
    (∀ b c : AddMonoidAlgebra ℕ ℝ × ℕ,
      valid b → valid c → b * c = a → b = identity ∨ c = identity)
  let hasLength : (AddMonoidAlgebra ℕ ℝ × ℕ) → ℕ → Prop := fun a n =>
    ∃ factors : List (AddMonoidAlgebra ℕ ℝ × ℕ),
      (∀ b ∈ factors, atom b) ∧ factors.prod = a ∧ factors.length = n
  ∀ a : AddMonoidAlgebra ℕ ℝ × ℕ, valid a → a ≠ identity →
    ∀ i j k : ℕ,
      hasLength a i → hasLength a k → i ≤ j → j ≤ k → hasLength a j
