import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.InducedCharacters.UnnormalizedMatrix

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix

section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G)
  [DecidablePred (· ∈ H)] {n : Type} [Fintype n] [DecidableEq n] (ρ : H →* Matrix n n ℂ)

noncomputable def NormalizedInducedMatrix (g : G) : Matrix (G × n) (G × n) ℂ :=
  (Nat.card H : ℂ)⁻¹ • UnnormalizedInducedMatrix H ρ g

omit [DecidableEq G] in
theorem normalizedInducedMatrix_mul (g g' : G) :
    NormalizedInducedMatrix H ρ g * NormalizedInducedMatrix H ρ g' = NormalizedInducedMatrix H ρ (g * g') := by
  have hH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  simp only [NormalizedInducedMatrix, Matrix.smul_mul, Matrix.mul_smul, unnormalizedInducedMatrix_mul, smul_smul]
  congr 1
  field_simp

noncomputable def CompletedInducedMatrixRep : G →* Matrix (G × n) (G × n) ℂ where
  toFun g := NormalizedInducedMatrix H ρ g + (1 - NormalizedInducedMatrix H ρ 1)
  map_one' := by simp
  map_mul' g g' := by
    have h1 : NormalizedInducedMatrix H ρ 1 * NormalizedInducedMatrix H ρ g' = NormalizedInducedMatrix H ρ g' := by
      rw [normalizedInducedMatrix_mul, one_mul]
    have h2 : NormalizedInducedMatrix H ρ g * NormalizedInducedMatrix H ρ 1 = NormalizedInducedMatrix H ρ g := by
      rw [normalizedInducedMatrix_mul, mul_one]
    have h3 : NormalizedInducedMatrix H ρ 1 * NormalizedInducedMatrix H ρ 1 = NormalizedInducedMatrix H ρ 1 := by
      rw [normalizedInducedMatrix_mul, mul_one]
    rw [← normalizedInducedMatrix_mul]
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, h1, h2, h3]
    abel

omit [DecidableEq G] in
theorem trace_unnormalizedInducedMatrix (g : G) :
    trace (UnnormalizedInducedMatrix H ρ g) =
      ∑ x : G, if h : x⁻¹ * g * x ∈ H then trace (ρ ⟨_, h⟩) else 0 := by
  simp only [trace, diag, UnnormalizedInducedMatrix, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold SubgroupRepExtendByZero
  split_ifs <;> simp

theorem trace_unnormalizedInducedMatrix_one :
    trace (UnnormalizedInducedMatrix H ρ 1) = (Fintype.card G * Fintype.card n : ℕ) := by
  rw [trace_unnormalizedInducedMatrix]
  have hx : ∀ x : G, (if h : x⁻¹ * 1 * x ∈ H then trace (ρ ⟨_, h⟩) else 0) =
      (Fintype.card n : ℂ) := by
    intro x
    have hm : x⁻¹ * 1 * x ∈ H := by simp [H.one_mem]
    rw [dif_pos hm]
    have e : (⟨x⁻¹ * 1 * x, hm⟩ : H) = 1 := Subtype.ext (by simp)
    rw [e, map_one, trace_one]
  simp only [hx]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast; ring

theorem completedInducedMatrixRep_trace (g : G) :
    trace (CompletedInducedMatrixRep H ρ g) =
      (Nat.card H : ℂ)⁻¹ * (∑ x : G, if h : x⁻¹ * g * x ∈ H then trace (ρ ⟨_, h⟩) else 0) +
        ((Fintype.card G * Fintype.card n : ℕ) -
          (Nat.card H : ℂ)⁻¹ * (Fintype.card G * Fintype.card n : ℕ)) := by
  show trace (NormalizedInducedMatrix H ρ g + (1 - NormalizedInducedMatrix H ρ 1)) = _
  rw [trace_add, trace_sub, trace_one, NormalizedInducedMatrix, NormalizedInducedMatrix, trace_smul, trace_smul,
    trace_unnormalizedInducedMatrix, trace_unnormalizedInducedMatrix_one, Fintype.card_prod, smul_eq_mul, smul_eq_mul]

end

end GreenBrauerCharacters
end G
end PadicSections
