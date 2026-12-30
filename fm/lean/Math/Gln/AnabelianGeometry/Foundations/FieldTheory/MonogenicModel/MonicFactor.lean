import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem exists_factor_natDegree_eq_finrank {k M : Type} [Field k] [Field M] [Algebra k M] (y th : M)
    (hy : Transcendental k y) (htop : IntermediateField.adjoin k {y, th} = ⊤)
    (F0 : Polynomial (Polynomial k)) (hF0 : F0.Monic)
    (h0 : (F0.map (Polynomial.aeval y).toRingHom).eval th = 0) :
    ∃ Fb G : Polynomial (Polynomial k), Fb.Monic ∧
      Fb.natDegree = Module.finrank (IntermediateField.adjoin k {y}) M ∧
      (Fb.map (Polynomial.aeval y).toRingHom).eval th = 0 ∧ F0 = Fb * G := by
  classical
  set L := IntermediateField.adjoin k {y} with hL
  have hyL : y ∈ L := IntermediateField.subset_adjoin k {y} (Set.mem_singleton y)
  let iL : Algebra (Polynomial k) L := (Polynomial.aeval (⟨y, hyL⟩ : L)).toRingHom.toAlgebra
  let iM : Algebra (Polynomial k) M := ((algebraMap L M).comp (algebraMap (Polynomial k) L)).toAlgebra
  have : IsScalarTower (Polynomial k) L M := IsScalarTower.of_algebraMap_eq' rfl
  have hev : ∀ q : Polynomial k, algebraMap (Polynomial k) M q = Polynomial.aeval y q := fun q =>
    (Polynomial.aeval_algHom_apply L.val (⟨y, hyL⟩ : L) q).symm
  have hAM : algebraMap (Polynomial k) M = (Polynomial.aeval y).toRingHom := RingHom.ext hev
  have hinjM : Function.Injective (algebraMap (Polynomial k) M) := by
    rw [hAM]; exact transcendental_iff_injective.mp hy
  have hinjL : Function.Injective (algebraMap (Polynomial k) L) := by
    intro a b h; apply hinjM
    rw [IsScalarTower.algebraMap_apply (Polynomial k) L M a,
      IsScalarTower.algebraMap_apply (Polynomial k) L M b, h]
  have : FaithfulSMul (Polynomial k) L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinjL
  have : IsFractionRing (Polynomial k) L := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := y) (z : M)).mp z.2
    refine ⟨r, s, ?_⟩
    apply Subtype.ext
    rw [IntermediateField.coe_div]
    change (z : M) = algebraMap L M (algebraMap (Polynomial k) L r) / algebraMap L M (algebraMap (Polynomial k) L s)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hev, hev]
    exact hrs
  have : Module.IsTorsionFree (Polynomial k) M := Module.isTorsionFree_iff_algebraMap_injective.mpr hinjM
  have hint : IsIntegral (Polynomial k) th := by
    refine ⟨F0, hF0, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hAM]; exact h0
  have hdvd : minpoly (Polynomial k) th ∣ F0 := by
    apply minpoly.isIntegrallyClosed_dvd hint
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hAM]; exact h0
  obtain ⟨G, hG⟩ := hdvd
  refine ⟨minpoly (Polynomial k) th, G, minpoly.monic hint, ?_, ?_, hG⟩
  · have hmp := minpoly.isIntegrallyClosed_eq_field_fractions' L hint
    have htopL : IntermediateField.adjoin L {th} = ⊤ := by
      rw [← IntermediateField.restrictScalars_eq_top_iff (K := k), IntermediateField.adjoin_adjoin_left,
        Set.singleton_union]
      exact htop
    have hintL : IsIntegral L th := hint.tower_top
    rw [← IntermediateField.finrank_top', ← htopL, IntermediateField.adjoin.finrank hintL, hmp,
      Polynomial.natDegree_map_eq_of_injective hinjL]
  · have := minpoly.aeval (Polynomial k) th
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hAM] at this
    exact this

end KummerReductionSourceData
end G
end PadicSections
