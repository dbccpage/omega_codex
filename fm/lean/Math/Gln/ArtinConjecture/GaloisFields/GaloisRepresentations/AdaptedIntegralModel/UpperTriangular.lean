import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.Reduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.Triangularization
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.DiagonalScaling
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
open AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section adapt
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ]

theorem odd_pow_not_mem {H H' : Subgroup Γ} (hflip : ∀ a ∈ H, ∀ b ∈ H, a ∉ H' → b ∉ H' → a * b ∈ H')
    {g : Γ} (hg : g ∈ H) (hg' : g ∉ H') : ∀ k : ℕ, g ^ (2 * k + 1) ∉ H' := by
  intro k h
  have h2 : g * g ∈ H' := hflip g hg g hg hg' hg'
  have e1 : g ^ (2 * k) = (g * g) ^ k := by rw [← sq, ← pow_mul]
  have : g = g ^ (2 * k + 1) * (g ^ (2 * k))⁻¹ := by rw [pow_succ', mul_inv_cancel_right]
  rw [e1] at this
  exact hg' (this ▸ H'.mul_mem h (H'.inv_mem (H'.pow_mem h2 k)))

theorem finite_GL {n : ℕ} {k : Type} [Field k] (S : Set k) (hS : S.Finite) :
    {x : GL (Fin n) k | ∀ i j, x.val i j ∈ S}.Finite := by
  let T : Set (Fin n → Fin n → k) := Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => S
  have h1 : T.Finite := Set.Finite.pi fun _ => Set.Finite.pi fun _ => hS
  refine (h1.preimage (f := fun x : GL (Fin n) k => ((x.val : Matrix (Fin n) (Fin n) k) : Fin n → Fin n → k))
    (fun a _ b _ e => Units.ext e)).subset ?_
  intro x hx
  show (x.val : Fin n → Fin n → k) ∈ T
  exact fun i _ j _ => hx i j

theorem upperTriangular_mul₃ {n : ℕ} {k : Type} [Field k] {A B : Matrix (Fin n) (Fin n) k} (hA : ∀ i j, j < i → A i j = 0)
    (hB : ∀ i j, j < i → B i j = 0) : (∀ i j, j < i → (A * B) i j = 0) ∧ ∀ i, (A * B) i i = A i i * B i i := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_ge l i with h | h
    · rw [hA i l h, zero_mul]
    · rw [hB l j (lt_of_lt_of_le hij h), mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [hA i l h, zero_mul]
      · rw [hB l i h, mul_zero]
    · simp
end adapt
end ArtinGaloisProofs.SchurConjugationElimination
