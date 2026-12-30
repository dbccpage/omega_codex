import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.IntegralOverCycle
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
  (h1a : T1a) (h1b : ThetaDecayAtZero) (hP : PullbackHasSum)
  {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
  {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ)

lemma contDiffOn_Om_apply (hH : ArtinGalois.QuotientStokesForms.HolomorphicImpliesSmooth) (h2 : T2) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ)
    (V : Fin (X.q + X.q') → HermitianPairSpace X) :
    ContDiffOn ℝ ∞ (fun p => PulledBackRayForm X b h1a h1b hP hPol hφ a a' v' v p V) (O2 X) :=
  (ContinuousAlternatingMap.apply ℝ (HermitianPairSpace X) ℂ V).contDiff.comp_contDiffOn (contDiffOn_pulledBackRayForm X b h1a h1b hP hPol hφ hH h2 a a' v' v)

lemma term_int (hH : ArtinGalois.QuotientStokesForms.HolomorphicImpliesSmooth) (h2 : T2) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (V : Fin (X.q + X.q') → HermitianPairSpace X)
    {m : ℕ} (y : Fin (m + 1) → X.H) (hy : ∀ i, y i ∈ X.cone) {x : X.H} (hx : x ∈ X.cone) (w : HermitianPairSpace X) :
    IntegrableOn (fun t => fderiv ℝ (fun p => PulledBackRayForm X b h1a h1b hP hPol hφ a a' v' v p V) (X.pt y t, x) w)
      (Setup.simp m) := by
  have hR := contDiffOn_Om_apply X b h1a h1b hP hPol hφ hH h2 a a' v' v V
  have hO := isOpen_pairDomain X
  have hfd : ContinuousOn (fderiv ℝ (fun p => PulledBackRayForm X b h1a h1b hP hPol hφ a a' v' v p V)) (O2 X) :=
    hR.continuousOn_fderiv_of_isOpen hO (by simp)
  have hpt : Continuous fun t : Fin m → ℝ => X.pt y t :=
    continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
  refine ContinuousOn.integrableOn_compact (simp_compact m) ?_
  exact (ContinuousLinearMap.apply ℝ ℂ w).continuous.comp_continuousOn
    (hfd.comp (hpt.continuousOn.prodMk continuousOn_const)
      fun t ht => (show (X.pt y t, x) ∈ O2 X from ⟨pt_mem X y hy t ht, hx⟩))

end ArtinGaloisProofs.RayFormClosedness
