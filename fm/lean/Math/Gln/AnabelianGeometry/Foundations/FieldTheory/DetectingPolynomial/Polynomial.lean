import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.DetectingPolynomial.FractionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.IntegralPolynomial
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.BivariatePolynomial

open Polynomial

namespace PadicSections
namespace G

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K) [CharP D.Om p] (l : ℕ)
  (e1 : D.Om → HE.RatFuncZModClosure p) (he1 : HE.IsConstantFieldEmbedding p D e1) (m b : ℕ)

theorem eval_map_eq_levelPolynomialEval (f : Polynomial (levelConstantField D l m b)) :
    (HE.cMapE1 p D e1 (f.map (levelConstantField D l m b).subtype)).eval (HE.cX p) =
      levelPolynomialEval D l e1 he1 m b f := by
  rw [levelPolynomialEval_apply, ← eval_map]
  congr 1
  unfold HE.cMapE1
  rw [support_map_of_injective _ Subtype.val_injective]
  conv_rhs => rw [← sum_support_monomial_coeff (f.map (levelConstantEmbedding D l e1 he1 m b)),
    support_map_of_injective _ (levelConstantEmbedding_inj D l e1 he1 m b)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_map, coeff_map]
  rfl

theorem exists_monic_bivariate_lift (Q : Polynomial (Polynomial (levelConstantField D l m b))) (hQ : Q.Monic) :
    ∃ P₀ : Polynomial (Polynomial D.Om), P₀.Monic ∧
      (∀ n i, (P₀.coeff n).coeff i ∈ HE.LevelConstants p l D m b) ∧
      bivariateTransport e1 P₀ = Q.map (levelPolynomialEval D l e1 he1 m b) := by
  have hinj : Function.Injective (mapRingHom (levelConstantField D l m b).subtype) :=
    map_injective _ Subtype.val_injective
  refine ⟨Q.map (mapRingHom (levelConstantField D l m b).subtype), hQ.map _, ?_, ?_⟩
  · intro n i
    rw [coeff_map, coe_mapRingHom, coeff_map]
    exact ((Q.coeff n).coeff i).2
  · unfold bivariateTransport
    rw [support_map_of_injective _ hinj]
    conv_rhs => rw [← sum_support_monomial_coeff (Q.map (levelPolynomialEval D l e1 he1 m b)),
      support_map_of_injective _ (levelPolynomialEval_injective D l e1 he1 m b)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [coeff_map, coeff_map, coe_mapRingHom, eval_map_eq_levelPolynomialEval D l e1 he1 m b]

include he1 in
theorem exists_detecting_polynomial (β : HE.RatFuncZModClosure p) (hβ : IsSeparable (levelRationalField D l e1 m b) β) :
    ∃ P₀ : Polynomial (Polynomial D.Om), P₀.Monic ∧
      (∀ n i, (P₀.coeff n).coeff i ∈ HE.LevelConstants p l D m b) ∧ (bivariateTransport e1 P₀).Separable ∧
      ∃ β' : HE.RatFuncZModClosure p, (bivariateTransport e1 P₀).eval β' = 0 ∧
      (∀ σ : HE.RatFuncZModClosure p ≃ₐ[levelRationalField D l e1 m b] HE.RatFuncZModClosure p, σ β' = β' ↔ σ β = β) ∧
      ∀ α, (bivariateTransport e1 P₀).eval α = 0 →
        ∃ σ : HE.RatFuncZModClosure p ≃ₐ[levelRationalField D l e1 m b] HE.RatFuncZModClosure p, σ β' = α := by
  letI := levelRationalFieldAlgebra D l e1 he1 m b
  letI : Algebra (Polynomial (levelConstantField D l m b)) (HE.RatFuncZModClosure p) :=
    (levelPolynomialEval D l e1 he1 m b).toAlgebra
  haveI : IsScalarTower (Polynomial (levelConstantField D l m b)) (levelRationalField D l e1 m b) (HE.RatFuncZModClosure p) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := levelPolynomial_frac D l e1 he1 m b
  haveI : Algebra.IsAlgebraic (levelRationalField D l e1 m b) (HE.RatFuncZModClosure p) :=
    Algebra.IsAlgebraic.tower_top (K := RatFunc (ZMod p)) _
  obtain ⟨Q, β', hQm, hQs, hQβ, hQst, hQr⟩ :=
    exists_integral_polynomial_same_stabilizer (R := Polynomial (levelConstantField D l m b)) (F := levelRationalField D l e1 m b)
      (A := HE.RatFuncZModClosure p) β hβ
  obtain ⟨P₀, hP₀m, hP₀c, hcb⟩ := exists_monic_bivariate_lift D l e1 he1 m b Q hQm
  have hcb' : bivariateTransport e1 P₀ = Q.map (algebraMap (Polynomial (levelConstantField D l m b)) (HE.RatFuncZModClosure p)) := hcb
  refine ⟨P₀, hP₀m, hP₀c, by rw [hcb']; exact hQs, β', by rw [hcb']; exact hQβ, hQst, ?_⟩
  intro α hα
  rw [hcb'] at hα
  exact hQr α hα

end G
end PadicSections
