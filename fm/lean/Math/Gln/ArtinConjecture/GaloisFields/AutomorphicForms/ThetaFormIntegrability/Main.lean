import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.Domination
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric Filter
open scoped Classical ComplexOrder ContDiff ENNReal Topology
noncomputable section
namespace ArtinGaloisProofs.OmegaIntegrability
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy

theorem hyps (hTD : ArtinGalois.OmegaClosedThetaDecay.ThD) (hP : PullbackHasSum) (hL : QuotientUnfoldingLintegral) (K : Type) [Field K] [NumberField K] (N : ℕ)
    (X : Setup K N) (D : Set X.Z) (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (hDD : X.IsStrictFundamentalDomain D)
    (hη : X.Closed false η) (hφ : X.IsTest φ) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) :
    (∀ᵐ z ∂(X.μ.restrict D), ContDiffOn ℝ ∞ (fun x => omI X φ η x a v z) X.cone) ∧
    (∀ x ∈ X.cone, AEStronglyMeasurable (fun z => omI X φ η x a v z) (X.μ.restrict D)) ∧
    ∀ x₀ ∈ X.cone, ∀ k : ℕ, ∃ b : X.Z → ℝ, Integrable b (X.μ.restrict D) ∧ ∀ᶠ x in 𝓝 x₀,
      ∀ᵐ z ∂(X.μ.restrict D), ‖iteratedFDeriv ℝ k (fun x => omI X φ η x a v z) x‖ ≤ b z := by
  obtain ⟨P, hPol⟩ := (hP K N X).1
  refine ⟨?_, fun x hx => omI_meas X hTD hP hPol hφ hη a v hx hDD,
    fun x₀ hx₀ k => dom X hTD hP hL hPol hφ hη a v hDD hx₀ k⟩
  filter_upwards [ae_restrict_mem hDD.1] with z hz
  exact contDiffOn_omI X hTD hP hPol hφ η a v z (hDD.2.1 z hz)

theorem intOn (hTD : ArtinGalois.OmegaClosedThetaDecay.ThD) (hP : PullbackHasSum) (hL : QuotientUnfoldingLintegral) (K : Type) [Field K] [NumberField K] (N : ℕ)
    (X : Setup K N) (D : Set X.Z) (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (hDD : X.IsStrictFundamentalDomain D)
    (hη : X.Closed false η) (hφ : X.IsTest φ) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) :
    ∀ x ∈ X.cone, IntegrableOn (omI X φ η x a v) D X.μ := by
  intro x hx
  obtain ⟨-, h2, h3⟩ := hyps hTD hP hL K N X D φ η hDD hη hφ a v
  obtain ⟨b, hb, hev⟩ := h3 x hx 0
  refine hb.mono' (h2 x hx) ((hev.self_of_nhds).mono fun z hz => ?_)
  simpa [norm_iteratedFDeriv_zero] using hz

end ArtinGaloisProofs.OmegaIntegrability

theorem ArtinGalois.OmegaClosedThetaDecay.omegaIntegrableOfThetaDecay_holds : ArtinGalois.OmegaClosedThetaDecay.OmegaIntegrableOfThetaDecay := by
  intro hTD hH K _ _ N X D φ η hDD hη hφ a v
  obtain ⟨hyp308, _, _, _, hP, _, hL, _, _⟩ := hH
  obtain ⟨h1, h2, h3⟩ := ArtinGaloisProofs.OmegaIntegrability.hyps hTD hP hL K N X D φ η hDD hη hφ a v
  exact ⟨ArtinGaloisProofs.OmegaIntegrability.intOn hTD hP hL K N X D φ η hDD hη hφ a v,
    (hyp308.2.2.2.1 X.H X.cone (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (X.δ → ℂ) X.Z (X.μ.restrict D)
      (fun x z => ArtinGalois.QuotientStokesForms.omI X φ η x a v z) h1 h2 h3).1⟩

theorem ArtinGalois.OmegaClosedThetaDecay.omegaDerivOfThetaDecay_holds : ArtinGalois.OmegaClosedThetaDecay.OmegaDerivOfThetaDecay := by
  intro hTD hH _ K _ _ N X D φ η hDD hη hφ a v x hx w
  obtain ⟨hyp308, _, _, _, hP, _, hL, _, _⟩ := hH
  obtain ⟨h1, h2, h3⟩ := ArtinGaloisProofs.OmegaIntegrability.hyps hTD hP hL K N X D φ η hDD hη hφ a v
  obtain ⟨hi, hd⟩ := (hyp308.2.2.2.1 X.H X.cone (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (X.δ → ℂ) X.Z (X.μ.restrict D)
      (fun x z => ArtinGalois.QuotientStokesForms.omI X φ η x a v z) h1 h2 h3).2 x hx
  refine ⟨hi.apply_continuousLinearMap w, ?_⟩
  rw [hd]
  exact ContinuousLinearMap.integral_apply hi w
