import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.PrimeFieldEmbedding

namespace PadicSections
namespace G

open Polynomial

theorem eval_map_eq_algebraMap_polynomial {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) :
    (f.map (algebraMap (ZMod p) (HE.RatFuncZModClosure p))).eval (HE.cX p) =
      algebraMap (Polynomial (ZMod p)) (HE.RatFuncZModClosure p) f := by
  rw [eval_map_algebraMap, HE.cX, aeval_algebraMap_apply,
    IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (HE.RatFuncZModClosure p)]
  congr 1
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem sum_support_monomial_coeff {B : Type} [Semiring B] (f : Polynomial B) :
    (∑ n ∈ f.support, monomial n (f.coeff n)) = f := (f.as_sum_support).symm

theorem eval_map_castHom_eq_algebraMap {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K) [CharP D.Om p]
    (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (f : Polynomial (ZMod p)) :
    (HE.cMapE1 p D e1 (f.map (ZMod.castHom (dvd_refl p) D.Om))).eval (HE.cX p) =
      algebraMap (Polynomial (ZMod p)) (HE.RatFuncZModClosure p) f := by
  rw [← eval_map_eq_algebraMap_polynomial]
  congr 1
  unfold HE.cMapE1
  rw [support_map_of_injective _ (RingHom.injective _)]
  conv_rhs => rw [← sum_support_monomial_coeff (f.map (algebraMap (ZMod p) (HE.RatFuncZModClosure p))),
    support_map_of_injective _ (RingHom.injective _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_map, coeff_map, constantEmbedding_castHom D e1 he1]

theorem exists_monic_bivariate_enc {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K) [CharP D.Om p]
    (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (Q : Polynomial (Polynomial (ZMod p)))
    (hQ : Q.Monic) :
    ∃ P₀ : Polynomial (Polynomial D.Om), P₀.Monic ∧ (∀ n i, (P₀.coeff n).coeff i ∈ HE.CkP p D) ∧
      bivariateTransport e1 P₀ = Q.map (algebraMap (Polynomial (ZMod p)) (HE.RatFuncZModClosure p)) := by
  have hinj : Function.Injective (mapRingHom (ZMod.castHom (dvd_refl p) D.Om)) :=
    map_injective _ (RingHom.injective _)
  refine ⟨Q.map (mapRingHom (ZMod.castHom (dvd_refl p) D.Om)), hQ.map _, ?_, ?_⟩
  · intro n i
    rw [coeff_map, coe_mapRingHom, coeff_map]
    show _ ^ p = _
    rw [← map_pow, ZMod.pow_card]
  · unfold bivariateTransport
    rw [support_map_of_injective _ hinj]
    have hinjA : Function.Injective (algebraMap (Polynomial (ZMod p)) (HE.RatFuncZModClosure p)) := by
      rw [IsScalarTower.algebraMap_eq (Polynomial (ZMod p)) (RatFunc (ZMod p)) (HE.RatFuncZModClosure p),
        RingHom.coe_comp]
      exact (RingHom.injective _).comp (IsFractionRing.injective _ _)
    conv_rhs => rw [← sum_support_monomial_coeff (Q.map (algebraMap (Polynomial (ZMod p)) (HE.RatFuncZModClosure p))),
      support_map_of_injective _ hinjA]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [coeff_map, coeff_map, coe_mapRingHom, eval_map_castHom_eq_algebraMap D e1 he1]

end G
end PadicSections
