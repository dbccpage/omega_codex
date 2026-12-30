import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Extensions.RelativeTrace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticExtensionData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k']

theorem ext_iota_einf_eq_einf_iotaE (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (e : EE k) : X.ι (infiniteInclusion e) = infiniteInclusion (X.ιE e) := by
  refine hb'.ext _ _ ?_ fun w => ?_
  · rw [X.inf, (hb.infiniteEmbeddingComponents e).1, (hb'.infiniteEmbeddingComponents _).1]
  · rw [X.fin w _ rfl, (hb.infiniteEmbeddingComponents e).2, map_zero, (hb'.infiniteEmbeddingComponents _).2]

omit [AdeleTopologyProperties k] in
theorem algebraMap_mul_infiniteAdele (hb : AdeleComponentProperties k) (a : k) (e : EE k) :
    algebraMap k (Ad k) a * infiniteInclusion e = infiniteInclusion (mixedEmbedding k a * e) := by
  refine hb.ext _ _ ?_ fun w => ?_
  · rw [map_mul, (hb.infiniteEmbeddingComponents e).1, (hb.infiniteEmbeddingComponents _).1, (hb.alg a).1]
  · rw [map_mul, (hb.infiniteEmbeddingComponents e).2, (hb.infiniteEmbeddingComponents _).2, mul_zero]

omit [AdeleTopologyProperties k] in
theorem additiveCharacter_infiniteAdele (hb : AdeleComponentProperties k) (hp : ∀ x : Ad k, IsIntegralAdele₂ x → psi x = ee (pinf x)) (e : EE k) : psi (infiniteInclusion e : Ad k) = ee e := by
  rw [hp _ fun v => by rw [(hb.infiniteEmbeddingComponents e).2]; simp, (hb.infiniteEmbeddingComponents e).1]

theorem psi_rel (hB : St_bas) (hS : St_sa) (hP : St_psi) (X : Ext k k') (a : k') (x : Ad k) :
    psi (algebraMap k' _ a * X.ι x) = psi (algebraMap k _ (Algebra.trace k k' a) * x) := by
  obtain ⟨ad, -, ct, rt, it⟩ := hP k
  obtain ⟨ad', -, ct', rt', it'⟩ := hP k'
  have hd := (hS k).2.2.2.2.1
  have c1 : Continuous fun x : Ad k => psi (algebraMap k' _ a * X.ι x) := ct'.comp (continuous_const.mul X.cont)
  have c2 : Continuous fun x : Ad k => psi (algebraMap k _ (Algebra.trace k k' a) * x) :=
    ct.comp (continuous_const.mul continuous_id)
  refine congrFun (hd.equalizer c1 c2 ?_) x
  funext ⟨ξ, e⟩
  simp only [Function.comp]
  rw [map_add, mul_add, ad', X.alg, ← map_mul, rt', ext_iota_einf_eq_einf_iotaE (hB k) (hB k'), algebraMap_mul_infiniteAdele (hB k'), additiveCharacter_infiniteAdele (hB k') it',
    mul_add, ad, ← map_mul, rt, algebraMap_mul_infiniteAdele (hB k), additiveCharacter_infiniteAdele (hB k) it]
  unfold ee
  rw [tr_rel (hB k) (hB k')]

theorem E_surj (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (θ : k')
    (hθ : ∀ z : k', ∃ a b : k, z = algebraMap k k' a + θ * algebraMap k k' b) (e' : EE k') :
    ∃ e f : EE k, e' = X.ιE e + mixedEmbedding k' θ * X.ιE f := by
  let L : EE k × EE k →ₗ[ℝ] EE k' :=
    X.ιE.toLinearMap.coprod ((LinearMap.mulLeft ℝ (mixedEmbedding k' θ)).comp X.ιE.toLinearMap)
  have : LinearMap.range L = ⊤ := by
    rw [eq_top_iff, ← (mixedEmbedding.latticeBasis k').span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, b, h⟩ := hθ (integralBasis k' i)
    refine ⟨(mixedEmbedding k a, mixedEmbedding k b), ?_⟩
    simp only [L, LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    rw [ext_iotaE_mixedEmbedding hb hb', ext_iotaE_mixedEmbedding hb hb', ← map_mul, ← map_add, ← h, mixedEmbedding.latticeBasis_apply]
  obtain ⟨⟨e, f⟩, h⟩ := (LinearMap.range_eq_top.1 this) e'
  exact ⟨e, f, h.symm⟩

theorem dense1 (hB : St_bas) (hS : St_sa) (X : Ext k k') (θ : k')
    (hθ : ∀ z : k', ∃ a b : k, z = algebraMap k k' a + θ * algebraMap k k' b) :
    Dense {z : Ad k' | ∃ (ξ : k') (x y : Ad k), z = algebraMap k' _ ξ + (X.ι x + algebraMap k' _ θ * X.ι y)} := by
  refine Dense.mono ?_ (hS k').2.2.2.2.1
  rintro _ ⟨⟨ξ, e'⟩, rfl⟩
  obtain ⟨e, f, h⟩ := E_surj (hB k) (hB k') X θ hθ e'
  refine ⟨ξ, infiniteInclusion e, infiniteInclusion f, ?_⟩
  simp only
  rw [ext_iota_einf_eq_einf_iotaE (hB k) (hB k'), ext_iota_einf_eq_einf_iotaE (hB k) (hB k'), algebraMap_mul_infiniteAdele (hB k'), ← map_add, ← h]

end GeneralLinearForms.Proofs₂.QuadraticExtensionData
