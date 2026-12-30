import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem eval_map_aeval_mem_subalgebra {k M : Type} [Field k] [Field M] [Algebra k M] (y z : M)
    (S : Subalgebra k M) (hy : y ∈ S) (hz : z ∈ S) (P : Polynomial (Polynomial k)) :
    (P.map (Polynomial.aeval y).toRingHom).eval z ∈ S := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ (fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hz _))
  have h1 := Polynomial.aeval_mem_adjoin_singleton k y (p := P.coeff i)
  have h2 : Algebra.adjoin k {y} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy)
  exact h2 h1

theorem exists_mul_eval_derivative_eq_aeval {k M : Type} [Field k] [Field M] [Algebra k M] (y : M)
    (hy : Transcendental k y) (hsep : Algebra.IsSeparable (IntermediateField.adjoin k {y}) M)
    (hfin : FiniteDimensional (IntermediateField.adjoin k {y}) M) :
    ∃ (th : M) (Fb : Polynomial (Polynomial k)), Fb.Monic ∧
      (Fb.map (Polynomial.aeval y).toRingHom).eval th = 0 ∧
      IntermediateField.adjoin k {y, th} = ⊤ ∧
      ∃ N : Polynomial k, N ≠ 0 ∧ ∃ w ∈ Algebra.adjoin k {y, th},
        w * (Fb.derivative.map (Polynomial.aeval y).toRingHom).eval th = Polynomial.aeval y N := by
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
  obtain ⟨al, hal⟩ := Field.exists_primitive_element L M
  have halint : IsIntegral L al := IsIntegral.of_finite L al
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors (Polynomial k)) (Rₘ := L) al halint
  set th : M := (m : Polynomial k) • al with hth
  have hd : algebraMap (Polynomial k) L (m : Polynomial k) ≠ 0 := by
    rw [map_ne_zero_iff _ hinjL]; exact nonZeroDivisors.coe_ne_zero m
  have hthL : th = algebraMap (Polynomial k) L (m : Polynomial k) • al := by
    rw [hth, algebraMap_smul]
  have htopL : IntermediateField.adjoin L {th} = ⊤ := by
    rw [eq_top_iff, ← hal, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have h1 : th ∈ IntermediateField.adjoin L {th} := IntermediateField.mem_adjoin_simple_self L th
    have h2 : al = (algebraMap (Polynomial k) L (m : Polynomial k))⁻¹ • th := by
      rw [hthL, inv_smul_smul₀ hd]
    rw [h2]
    exact IntermediateField.smul_mem _ h1
  have htop : IntermediateField.adjoin k {y, th} = ⊤ := by
    have := IntermediateField.adjoin_adjoin_left k {y} {th}
    rw [Set.singleton_union, htopL, IntermediateField.restrictScalars_top] at this
    exact this.symm
  have hint : IsIntegral (Polynomial k) th := hm
  set Fb := minpoly (Polynomial k) th with hFb
  have hmp : minpoly L th = Fb.map (algebraMap (Polynomial k) L) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' L hint
  refine ⟨th, Fb, minpoly.monic hint, ?_, htop, ?_⟩
  · have := minpoly.aeval (Polynomial k) th
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hAM] at this
    exact this
  set be : M := (Fb.derivative.map (Polynomial.aeval y).toRingHom).eval th with hbe
  have hbe' : be = Polynomial.aeval th Fb.derivative := by
    rw [hbe, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hAM]
  have hbe0 : be ≠ 0 := by
    rw [hbe']
    have hs : (minpoly L th).Separable := Algebra.IsSeparable.isSeparable L th
    have := hs.aeval_derivative_ne_zero (minpoly.aeval L th)
    rwa [hmp, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at this
  have hbeint : IsIntegral (Polynomial k) be := by
    rw [hbe']
    exact adjoin_le_integralClosure hint (Polynomial.aeval_mem_adjoin_singleton _ _)
  set mb := minpoly (Polynomial k) be with hmb
  have hmbL : minpoly L be = mb.map (algebraMap (Polynomial k) L) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' L hbeint
  have hc0 : mb.coeff 0 ≠ 0 := by
    intro h0
    have := minpoly.coeff_zero_ne_zero (A := L) hbeint.tower_top hbe0
    rw [hmbL, Polynomial.coeff_map, h0, map_zero] at this
    exact this rfl
  have hSy : y ∈ Algebra.adjoin k {y, th} := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hSth : th ∈ Algebra.adjoin k {y, th} :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hSbe : be ∈ Algebra.adjoin k {y, th} := eval_map_aeval_mem_subalgebra y th _ hSy hSth _
  refine ⟨mb.coeff 0, hc0, -((mb.divX.map (Polynomial.aeval y).toRingHom).eval be),
    Subalgebra.neg_mem _ (eval_map_aeval_mem_subalgebra y be _ hSy hSbe _), ?_⟩
  have hz := minpoly.aeval (Polynomial k) be
  rw [← hmb, ← Polynomial.divX_mul_X_add mb, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hAM]
    at hz
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C] at hz
  rw [neg_mul, neg_eq_iff_eq_neg, ← sub_eq_zero, sub_neg_eq_add]
  simpa using hz

end KummerReductionSourceData
end G
end PadicSections
