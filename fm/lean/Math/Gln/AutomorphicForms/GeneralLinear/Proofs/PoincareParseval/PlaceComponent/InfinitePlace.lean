import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.CayleyRelation.CharacterShiftLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.DeterminantOperators.Continuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.DeterminantOperators.Part05

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_pcI
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.DeterminantOperators GeneralLinearForms.Proofs₂.CayleyCharacterShift InfinitePlace InfinitePlace.Completion

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜]

def infinitePlaceInclusion (w : InfinitePlace k) (e : w.Completion ≃+* 𝕜) : 𝕜 →ₙ+* Ad k where
  toFun := fun x => (Pi.single (M := fun w : InfinitePlace k => w.Completion) w (e.symm x), 0)
  map_zero' := Prod.ext (by simp; rfl) rfl
  map_add' := fun x y => Prod.ext (by rw [map_add]; exact Pi.single_add ..) (add_zero _).symm
  map_mul' := fun x y => Prod.ext (by rw [map_mul]; exact Pi.single_mul ..) (mul_zero _).symm
def pw (w : InfinitePlace k) (e : w.Completion ≃+* 𝕜) : Ad k →+* 𝕜 :=
  e.toRingHom.comp ((Pi.evalRingHom (fun w : InfinitePlace k => w.Completion) w).comp (RingHom.fst (InfiniteAdeleRing k) _))

theorem key (hψ : AdelicAnalysis.St_psi) (hS : EmbeddingRingMapSection) (hT : ArchimedeanTraceOfSection) (σ : k →+* ℂ) (e : (InfinitePlace.mk σ).Completion ≃+* 𝕜) (he : Continuous e) (c : 𝕜 → ℂ) (hc : Continuous c)
    (h : ∀ t : 𝕜, pinf (infinitePlaceInclusion _ e t) = uS σ (c t)) (h1 : ∀ t, (dgS σ : ℝ) * (c t).re = ArchimedeanWhittaker.dd 𝕜 * RCLike.re t)
    (h2 : ∀ t : 𝕜, (if (InfinitePlace.mk σ).IsReal then |1 + (c (t - 1)).re| else ‖1 + c (t - 1)‖ ^ 2) = ArchimedeanWhittaker.md t) :
    ∃ P : AdelicFactorPlace k 𝕜, P.Inf ∧ ∀ n, (P.j : GL (Fin n) 𝕜 →* _) = infinitePlaceEmbedding _ e := by
  have cs : Continuous (infinitePlaceInclusion _ e) := by
    have h2 : (infinitePlaceInclusion _ e : 𝕜 → Ad k) = fun t => infiniteInclusion (uS σ (c t)) := by
      funext t
      rw [← h t]
      exact Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace k).symm_apply_apply _).symm rfl
    rw [h2]
    exact GeneralLinearForms.Proofs₂.AdeleNormBasics.continuous_einf.comp ((GeneralLinearForms.Proofs₂.DeterminantOperatorContinuity.continuous_embeddingComponentMap σ).comp hc)
  refine ⟨⟨infinitePlaceInclusion _ e, pw _ e, cs, he.comp ((continuous_apply _).comp continuous_fst), fun x => ?_, fun x y => ?_⟩, ⟨fun u x => rfl, fun x => ?_, fun t => ?_⟩, fun n => rfl⟩
  · show e (Pi.single (M := fun w : InfinitePlace k => w.Completion) _ (e.symm x) _) = x
    rw [Pi.single_eq_same, e.apply_symm_apply]
  · refine Prod.ext ?_ (zero_mul _)
    show Pi.single (M := fun w : InfinitePlace k => w.Completion) _ (e.symm x) * (fun w => y.1 w) = Pi.single (M := fun w : InfinitePlace k => w.Completion) _ (e.symm (x * e (y.1 _)))
    rw [map_mul, e.symm_apply_apply]
    exact (Pi.single_mul_left ..).symm
  · show psi (infinitePlaceInclusion _ e x) = _
    rw [(hψ k).2.2.2.2 _ fun v => by rw [show pv v (infinitePlaceInclusion _ e x) = 0 from rfl, norm_zero]; exact zero_le_one, h, ee, ← mul_one (uS σ _), hT, (hS k σ).1, mul_one, h1, ArchimedeanWhittaker.ek]
    push_cast; rw [mul_assoc _ (ArchimedeanWhittaker.dd 𝕜 : ℂ)]
  · have hd := det_j (n := 1) _ e (blockScalarDiagonal 1 t)
    have h3 : (blockScalarDiagonal 1 t : GL (Fin 1) 𝕜).val.det = t := by simp [blockScalarDiagonal]
    rw [h3] at hd
    show ln (GeneralLinearGroup.det (infinitePlaceEmbedding _ e (blockScalarDiagonal 1 t : GL (Fin 1) 𝕜))) = _
    rw [logNorm_eq_log_norm_of_infinite _ ⟨_, hd⟩, hd, map_add, map_one, show pinf (pt _ (e.symm (t.val - 1))) = _ from h _, norm_one_add_placeInclusion, h2]

theorem main : AdelicAnalysis.St_psi → DeterminantOperators.ArchimedeanPlaceCoordinates → DeterminantOperators.EmbeddingRingMapSection → DeterminantOperators.ArchimedeanTraceOfSection → PoincareParseval.InfinitePlaceFactorExists := by
  intro hψ hu hS hT k _ _ w τ hw
  subst hw
  refine ⟨fun e => ?_, fun e he hτ => ?_⟩
  · have hr := isR _ e
    have un : ∀ e' : (InfinitePlace.mk τ).Completion ≃+* ℝ, ∀ z, e' z = extensionEmbeddingOfIsReal hr z := fun e' z => by
      have : ((extensionEmbeddingOfIsReal hr).comp e'.symm.toRingHom) = RingHom.id ℝ := Subsingleton.elim _ _
      have h2 := congrArg (fun f : ℝ →+* ℝ => f (e' z)) this
      exact h2.symm.trans (congrArg (extensionEmbeddingOfIsReal hr) (e'.symm_apply_apply z))
    have d1 : ArchimedeanWhittaker.dd ℝ = 1 := Module.finrank_self ℝ
    obtain ⟨P, h1, h2⟩ := key hψ hS hT τ e (by rw [show (e : _ → ℝ) = _ from funext (un e)]; exact (isometry_extensionEmbeddingOfIsReal hr).continuous) _ continuous_ofReal
      ((hu k τ).1 e) (fun t => by simp [dgS, hr, d1]) (fun t => by simp [hr, ArchimedeanWhittaker.md, d1])
    refine ⟨P, h1, fun n φ l => ?_, h2⟩
    rw [h2]
    refine ⟨fun h => h.1 e, fun h => ⟨fun e' => ?_, fun e' => (not_isReal_of_completion_equiv_complex _ e' hr).elim⟩⟩
    rwa [show e' = e from RingEquiv.ext fun z => (un e' z).trans (un e z).symm]
  · have hr := not_isReal_of_completion_equiv_complex _ e
    have d2 : ArchimedeanWhittaker.dd ℂ = 2 := Complex.finrank_real_complex
    obtain ⟨P, h1, h2⟩ := key hψ hS hT τ e he _ continuous_id
      ((hu k τ).2 e he hτ) (fun t => by simp [dgS, hr, d2]) (fun t => by simp [hr, ArchimedeanWhittaker.md, d2])
    refine ⟨P, h1, fun n φ l => ?_, h2⟩
    rw [h2]
    refine ⟨fun h => h.2 e he hτ, fun h => ⟨fun e' => (hr (isR _ e')).elim, fun e' he' hτ' => ?_⟩⟩
    rwa [show e' = e from RingEquiv.ext (congrFun (GeneralLinearForms.Proofs₂.InfinitePartSingle.agree _ _ _ he' he fun x => (hτ' x).trans (hτ x).symm))]

end GeneralLinearForms.Proofs₂.PoincareParseval_pcI
