import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.FinitenessAndEtale
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.FieldTheory.PrimitiveElement
set_option autoImplicit false
open Polynomial IntermediateField
noncomputable section
namespace ArtinGaloisProofs.f6_63et

variable {A : Type} [CommRing A] (𝔯 : Ideal A) [𝔯.IsPrime]

theorem algebraMap_eq (a : A) : algebraMap (A ⧸ 𝔯) 𝔯.ResidueField (Ideal.Quotient.mk 𝔯 a) =
    algebraMap A 𝔯.ResidueField a := rfl

theorem exists_frac (z : 𝔯.ResidueField) : ∃ d : A, algebraMap A 𝔯.ResidueField d ≠ 0 ∧
    ∃ u : A, algebraMap A 𝔯.ResidueField u = algebraMap A 𝔯.ResidueField d * z := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A ⧸ 𝔯) z
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hd : algebraMap A 𝔯.ResidueField d ≠ 0 := by
    rw [← algebraMap_eq]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  refine ⟨d, hd, u, ?_⟩
  rw [algebraMap_eq, algebraMap_eq, mul_div_cancel₀ _ hd]

theorem exists_clear (r : 𝔯.ResidueField[X]) : ∃ d : A, algebraMap A 𝔯.ResidueField d ≠ 0 ∧
    C (algebraMap A 𝔯.ResidueField d) * r ∈ lifts (algebraMap A 𝔯.ResidueField) := by
  induction r using Polynomial.induction_on with
  | C z =>
    obtain ⟨d, hd, u, hu⟩ := exists_frac 𝔯 z
    exact ⟨d, hd, by rw [← C_mul, ← hu]; exact C_mem_lifts _ u⟩
  | add p q hp hq =>
    obtain ⟨d, hd, hp⟩ := hp
    obtain ⟨e, he, hq⟩ := hq
    refine ⟨d * e, by rw [map_mul]; exact mul_ne_zero hd he, ?_⟩
    rw [map_mul, C_mul, mul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm (C _) (C _), mul_assoc]
      exact mul_mem (C_mem_lifts _ e) hp
    · rw [mul_assoc]
      exact mul_mem (C_mem_lifts _ d) hq
  | monomial n z h =>
    obtain ⟨d, hd, h⟩ := h
    refine ⟨d, hd, ?_⟩
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    exact mul_mem (by rwa [mul_assoc]) (X_mem_lifts _)

end ArtinGaloisProofs.f6_63et

open ArtinGaloisProofs.f6_63et in
theorem ArtinGalois.Fam.separableResidueExtEtaleLift_holds : ArtinGalois.Fam.SeparableResidueExtEtaleLift := by
  unfold ArtinGalois.Fam.SeparableResidueExtEtaleLift
  intro A _ 𝔯 _ L _ _ _ _
  let algAL : Algebra A L :=
    ((algebraMap 𝔯.ResidueField L).comp (algebraMap A 𝔯.ResidueField)).toAlgebra
  have : IsScalarTower A 𝔯.ResidueField L := IsScalarTower.of_algebraMap_eq' rfl
  let φ := algebraMap A 𝔯.ResidueField
  obtain ⟨α, hα⟩ := Field.exists_primitive_element 𝔯.ResidueField L
  have hint : IsIntegral 𝔯.ResidueField α := IsIntegral.of_finite _ α
  let q := minpoly 𝔯.ResidueField α
  obtain ⟨d, hd, hdq⟩ := exists_clear 𝔯 q
  let q' := q.scaleRoots (φ d)
  have hq' : q'.Monic := (monic_scaleRoots_iff _).mpr (minpoly.monic hint)
  have hlift : q' ∈ lifts φ := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    by_cases hi : i < q.natDegree
    · obtain ⟨m, hm⟩ : ∃ m, q.natDegree - i = m + 1 := ⟨q.natDegree - i - 1, by omega⟩
      obtain ⟨u, hu⟩ := (lifts_iff_coeff_lifts _).mp hdq i
      rw [coeff_C_mul] at hu
      refine ⟨u * d ^ m, ?_⟩
      rw [hm, map_mul, map_pow, hu]
      ring
    · rcases eq_or_lt_of_le (not_lt.mp hi) with rfl | hi'
      · exact ⟨1, by simp [q, (minpoly.monic hint).coeff_natDegree]⟩
      · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt hi']⟩
  obtain ⟨Q, hQ, hQdeg, hQm⟩ := lifts_and_natDegree_eq_and_monic hlift hq'
  let β : L := algebraMap 𝔯.ResidueField L (φ d) * α
  have hβroot : aeval β q' = 0 := scaleRoots_aeval_eq_zero (minpoly.aeval _ α)
  have hdL : algebraMap 𝔯.ResidueField L (φ d) ≠ 0 := (_root_.map_ne_zero _).mpr hd
  have hβ : 𝔯.ResidueField⟮β⟯ = ⊤ := by
    refine top_le_iff.mp (hα ▸ adjoin_simple_le_iff.mpr ?_)
    have : α = β / algebraMap 𝔯.ResidueField L (φ d) := (mul_div_cancel_left₀ α hdL).symm
    rw [this]
    exact div_mem (mem_adjoin_simple_self _ β) (IntermediateField.algebraMap_mem _ _)
  have hmin : q' = minpoly 𝔯.ResidueField β := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite _ β)) hq'
      (minpoly.dvd _ β hβroot) ?_
    rw [natDegree_scaleRoots, (Field.primitive_element_iff_minpoly_natDegree_eq _ β).mp hβ]
    exact ((Field.primitive_element_iff_minpoly_natDegree_eq _ α).mp hα).le
  have hsep : q'.Separable := hmin ▸ Algebra.IsSeparable.isSeparable 𝔯.ResidueField β
  let P : StandardEtalePair A :=
    { f := Q, monic_f := hQm, g := derivative Q, cond := ⟨1, 0, 1, by simp⟩ }
  have hmap : P.HasMap β := by
    constructor
    · change aeval β Q = 0
      rw [← aeval_map_algebraMap 𝔯.ResidueField, hQ, hβroot]
    · change IsUnit (aeval β (derivative Q))
      rw [← aeval_map_algebraMap 𝔯.ResidueField, ← derivative_map, hQ, isUnit_iff_ne_zero]
      exact hsep.aeval_derivative_ne_zero hβroot
  refine ⟨P.Ring, inferInstance, inferInstance, inferInstance, (P.lift β hmap).toRingHom, ?_, ?_⟩
  · intro z
    have hz : z ∈ Algebra.adjoin 𝔯.ResidueField {β} := by
      have : z ∈ 𝔯.ResidueField⟮β⟯.toSubalgebra := by rw [hβ]; trivial
      rwa [adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite _ β).isAlgebraic] at this
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨r, hr⟩ := hz
    obtain ⟨e, he, hre⟩ := exists_clear 𝔯 r
    obtain ⟨R', hR'⟩ := (mem_lifts _).mp hre
    refine ⟨aeval P.X R', algebraMap A P.Ring e, ?_, ?_⟩
    · change P.lift β hmap (algebraMap A P.Ring e) ≠ 0
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A 𝔯.ResidueField L]
      exact (_root_.map_ne_zero _).mpr he
    · change z = P.lift β hmap (aeval P.X R') / P.lift β hmap (algebraMap A P.Ring e)
      rw [← aeval_algHom_apply, StandardEtalePair.lift_X, AlgHom.commutes,
        ← aeval_map_algebraMap 𝔯.ResidueField, hR', IsScalarTower.algebraMap_apply A 𝔯.ResidueField L,
        map_mul, aeval_C, eq_div_iff ((_root_.map_ne_zero _).mpr he), ← hr]
      exact mul_comm _ _
  · exact (P.lift β hmap).comp_algebraMap
