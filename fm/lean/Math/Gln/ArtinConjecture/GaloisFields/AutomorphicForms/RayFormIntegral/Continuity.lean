import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.EdgeVectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.RayForm
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def DotProductContinuousLinearMap (v' : X.δ → ℂ) : (X.δ → ℂ) →L[ℂ] ℂ := ∑ d, v' d • ContinuousLinearMap.proj d

lemma Ld_apply_eq_dotProduct (v' w : X.δ → ℂ) : DotProductContinuousLinearMap X v' w = w ⬝ᵥ v' := by
  simp [DotProductContinuousLinearMap, dotProduct, mul_comm]

lemma jc (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q}
    (hη : X.Closed false η) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ContinuousOn (fun p : X.H × X.H => omI X φ η p.1 a v (p.2, q)) (X.cone ×ˢ X.cone) := by
  refine ContinuousOn.congr (f := fun p : X.H × X.H => fun d => ∑ τ, ∑ s, ∑ t,
      ArtinGaloisProofs.OmegaIntegrability.cf X η v τ d s t (p.2, q) *
      ArtinGaloisProofs.OmegaIntegrability.Θf X (ArtinGaloisProofs.OmegaIntegrability.αf X P φ a q.out s t) (ArtinGaloisProofs.OmegaIntegrability.wτ X v τ) p.2 p.1) ?_ fun p hp => ?_
  · refine continuousOn_pi.2 fun d => continuousOn_finsetSum _ fun τ _ => continuousOn_finsetSum _ fun s _ =>
      continuousOn_finsetSum _ fun t _ => ContinuousOn.mul ?_ ?_
    · simp only [ArtinGaloisProofs.OmegaIntegrability.cf, ArtinGaloisProofs.OmegaIntegrability.ηv]
      exact continuousOn_const.mul ((continuous_apply t).comp_continuousOn ((continuous_eval_const _).comp_continuousOn
        ((hη.smooth q.out).continuousOn.comp continuousOn_snd fun p hp => hp.2)))
    · have hα := ArtinGaloisProofs.OmegaIntegrability.good_of X hP hPol hφ a q.out s t
      have hT : ContinuousOn (ArtinGaloisProofs.OmegaIntegrability.T X (ArtinGaloisProofs.OmegaIntegrability.αf X P φ a q.out s t)) (Dom X.ι ×ˢ Set.univ) :=
        (hD X.ι _ hα).1.continuousOn
      have hin : ContinuousOn (fun p : X.H × X.H => ((fun i j => X.form p.1 p.2 i j : X.ι → X.ι → ℂ),
          fun i => X.formDerivative p.1 p.2 (ArtinGaloisProofs.OmegaIntegrability.wτ X v τ i))) (X.cone ×ˢ X.cone) := by
        intro p hp
        exact ((ArtinGaloisProofs.OmegaIntegrability.contDiffAt_form X hp.1).continuousAt.prodMk
          (contDiffAt_pi.2 fun i => ArtinGaloisProofs.OmegaIntegrability.contDiffAt_dform X _ hp.1).continuousAt).continuousWithinAt
      exact (hT.comp hin fun p hp => ⟨ArtinGaloisProofs.OmegaIntegrability.dom_of X hP hPol hφ a p.1 hp.1 p.2 hp.2, Set.mem_univ _⟩).congr
        fun p _ => rfl
  · funext d
    exact ArtinGaloisProofs.OmegaIntegrability.rep X hP hPol hφ η a v hp.1 (p.2, q) hp.2 d

lemma pt_cont (c : Fin (X.q + 1) → X.H) : Continuous fun t : Fin X.q → ℝ => X.pt c t :=
  continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)

end ArtinGaloisProofs.RayFormEdgeVectors
