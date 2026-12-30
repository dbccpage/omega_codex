import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.OrderOfNorm

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B IsDedekindDomain

section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [Algebra.IsSeparable F' F]
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

attribute [local instance] isDedekindDomain_integralClosure_place₂ isFractionRing_integralClosure_place₂ finite_integralClosure_place₃ isTorsionFree_integralClosure_place

noncomputable def IntegralClosureResidueMap (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    integralClosure P.1 F →+* IsLocalRing.ResidueField Q.1 :=
  (IsLocalRing.residue Q.1).comp
    (((integralClosure P.1 F).val : integralClosure P.1 F →+* F).codRestrict Q.1 (LNormD_le P Q hQ))

omit [IsDiscreteValuationRing P.1] in
theorem ker_residueMap_place_above (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    RingHom.ker (IntegralClosureResidueMap P Q hQ) = (HeightOnePrimeOfPlaceAbove₂ P Q hQ).asIdeal := by
  ext r
  rw [RingHom.mem_ker, IntegralClosureResidueMap, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
  rfl

theorem residueMap_place_above_surjective (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    Function.Surjective (IntegralClosureResidueMap P Q hQ) := by
  intro r
  obtain ⟨⟨y, hy⟩, rfl⟩ := IsLocalRing.residue_surjective r
  have hy' := hy
  rw [← integralClosure_sub_place_above P Q hQ, ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hy'
  obtain ⟨a, s, hs, rfl⟩ := hy'
  have hsv : s ∉ LNormD_m P Q hQ := hs
  have hmax := (HeightOnePrimeOfPlaceAbove₂ P Q hQ).isMaximal
  obtain ⟨s', i, hi, hsi⟩ := hmax.exists_inv hs
  have hi1 : Q.1.valuation (i : F) < 1 := (LNormD_mem_m P Q hQ i).1 hi
  have hs1 : (s : F) ≠ 0 := by
    intro h0
    apply hsv
    have : s = 0 := Subtype.ext h0
    rw [this]
    exact Ideal.zero_mem _
  have hsi' : (s' : F) * s + i = 1 := by
    have := congrArg (fun z : integralClosure P.1 F => (z : F)) hsi
    simpa using this
  refine ⟨a * s', ?_⟩
  rw [IntegralClosureResidueMap, RingHom.comp_apply]
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  apply (ValuationSubring.valuation_lt_one_iff _ _).2
  have key : ((a : F) * (s' : F) - (a : F) * (s : F)⁻¹) = -((a : F) * (s : F)⁻¹) * (i : F) := by
    field_simp
    linear_combination (a : F) * hsi'
  have hv : Q.1.valuation ((a : F) * (s : F)⁻¹) ≤ 1 := (Q.1.valuation_le_one_iff _).2 hy
  change Q.1.valuation ((a : F) * (s' : F) - (a : F) * (s : F)⁻¹) < 1
  rw [key, map_mul, Valuation.map_neg]
  exact (mul_le_of_le_one_left' hv).trans_lt hi1

theorem card_residueField_place_above (Q : HPlace K F) (hQ : LNormA_res (F' := F') Q = P) :
    Nat.card (integralClosure P.1 F ⧸ (HeightOnePrimeOfPlaceAbove₂ P Q hQ).asIdeal) =
      Nat.card (IsLocalRing.ResidueField Q.1) :=
  Nat.card_congr ((Ideal.quotEquivOfEq (ker_residueMap_place_above P Q hQ).symm).trans
    (RingHom.quotientKerEquivOfSurjective (residueMap_place_above_surjective P Q hQ))).toEquiv

theorem card_quotient_eq_card_pow_inertiaDeg (v : HeightOneSpectrum (integralClosure P.1 F)) :
    Nat.card (integralClosure P.1 F ⧸ v.asIdeal) =
      Nat.card (P.1 ⧸ IsLocalRing.maximalIdeal P.1) ^ v.asIdeal.inertiaDeg P.1 := by
  have := v.isMaximal
  have := LNormC_liesOver (O := P.1) v
  rw [Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal P.1) v.asIdeal]
  let _ : Field (P.1 ⧸ IsLocalRing.maximalIdeal P.1) := Ideal.Quotient.field _
  exact Module.natCard_eq_pow_finrank (K := P.1 ⧸ IsLocalRing.maximalIdeal P.1)
    (V := integralClosure P.1 F ⧸ v.asIdeal)

theorem finite_quotient_maximalIdeal_of_finite_quotient (v : HeightOneSpectrum (integralClosure P.1 F))
    (h : Finite (integralClosure P.1 F ⧸ v.asIdeal)) :
    Finite (P.1 ⧸ IsLocalRing.maximalIdeal P.1) := by
  have := v.isMaximal
  have := LNormC_liesOver (O := P.1) v
  letI : Field (P.1 ⧸ IsLocalRing.maximalIdeal P.1) := Ideal.Quotient.field _
  have : Nontrivial (integralClosure P.1 F ⧸ v.asIdeal) := Ideal.Quotient.nontrivial_iff.2 v.isMaximal.ne_top
  exact Finite.of_injective _
    (algebraMap (P.1 ⧸ IsLocalRing.maximalIdeal P.1) (integralClosure P.1 F ⧸ v.asIdeal)).injective

end

end G
end PadicSections
