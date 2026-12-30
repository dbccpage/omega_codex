import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.LatticeAbelianCharacters
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Reduction

namespace PadicSections
namespace G
namespace GreenBrauerCharacters
namespace BrauerInductionSpan

open scoped IsMulCommutative

theorem isIntegral_intCast_complex (z : ℤ) : IsIntegral ℤ (z : ℂ) := by
  have := (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := z)); simpa using this

theorem conj_count_mem_induced_span {G : Type} [Group G] [Finite G] [Fintype G] [DecidableEq G] (g : G) :
    InIntegralNilpotentInducedSpan G (fun y => ∑ s : G, if s⁻¹ * y * s = g then (1 : ℂ) else 0) := by
  classical
  have hN : Group.IsNilpotent (Subgroup.zpowers g) := CommGroup.isNilpotent
  let g' : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
  have hB : InIntegralNilpotentInducedSpan G (fun y => ∑ ψ : AddChar (Additive (Subgroup.zpowers g)) ℂ,
      ψ (-(Additive.ofMul g')) * inducedClassFunction₂ (Subgroup.zpowers g) (fun u => ψ (Additive.ofMul u)) y) :=
    inIntegralNilpotentInducedSpan_sum₂ Finset.univ _ (fun ψ _ => induced_span_smul_mem G _ _ (isIntegral_addChar_apply ψ _)
      (induced_nilpotent_mem_induced_span _ hN _ (virtualCharacter_addChar ψ)))
  convert hB using 1
  funext y
  symm
  have hC0 : (Nat.card (Subgroup.zpowers g) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Subgroup.zpowers g)).ne'
  simp only [inducedClassFunction₂, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (by ext; simp) (fun s _ => ?_)
  by_cases h : s⁻¹ * y * s ∈ Subgroup.zpowers g
  · simp only [dif_pos h]
    simp_rw [mul_left_comm _ (Nat.card (Subgroup.zpowers g) : ℂ)⁻¹]
    rw [← Finset.mul_sum, sum_addChar_neg_mul_eq_ite_card g' ⟨_, h⟩]
    by_cases hu : s⁻¹ * y * s = g
    · have : (⟨_, h⟩ : Subgroup.zpowers g) = g' := Subtype.ext hu
      rw [if_pos this, if_pos hu, inv_mul_cancel₀ hC0]
    · have : (⟨_, h⟩ : Subgroup.zpowers g) ≠ g' := fun e => hu (congrArg Subtype.val e)
      rw [if_neg this, if_neg hu, mul_zero]
  · have hu : s⁻¹ * y * s ≠ g := fun e => h (e ▸ Subgroup.mem_zpowers g)
    simp only [dif_neg h, mul_zero, Finset.sum_const_zero, if_neg hu]

theorem brLat_holds : InducedSpanContainsCardMultiples := by
  intro G _ _ f hcl hv
  classical
  let _ : Fintype G := Fintype.ofFinite G
  choose z hz using hv
  have hB : InIntegralNilpotentInducedSpan G (fun y => ∑ g : G, (z g : ℂ) * ∑ s : G, if s⁻¹ * y * s = g then (1 : ℂ) else 0) :=
    inIntegralNilpotentInducedSpan_sum₂ Finset.univ _ (fun g _ => induced_span_smul_mem G _ _ (isIntegral_intCast_complex (z g)) (conj_count_mem_induced_span g))
  convert hB using 1
  funext y
  have hG0 : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hzc : ∀ s : G, (z (s⁻¹ * y * s) : ℂ) = z y := by
    intro s
    have e1 : f (s⁻¹ * y * s) = f y := by
      have := hcl s⁻¹ y; rwa [inv_inv] at this
    rw [hz, hz] at e1
    exact mul_left_cancel₀ hG0 e1
  simp only [hzc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hz y, Nat.card_eq_fintype_card]

theorem inductionRestrictionComparison_of (hI : InductionPreservesVirtualCharacters) (hP : InducedSpanHasCoprimeValuedMember) (hD : InducedSpanIntegerDescent) : BrauerInductionNilpotent :=
  glue induced_span_add_mem induced_span_zero_mem induced_span_smul_mem (induced_span_mul_mem_of_induction hI) induced_span_class_function brLat_holds hP hD

end BrauerInductionSpan
end GreenBrauerCharacters
end G
end PadicSections
