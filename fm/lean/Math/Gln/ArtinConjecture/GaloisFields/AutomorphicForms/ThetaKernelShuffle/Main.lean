import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaKernelShuffle.SummedIdentity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeAction
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.OmegaSignIdentity
open ArtinGalois.Z ArtinGaloisProofs.KernelOperatorEquivariance

theorem setupShuffleSign_eq_of_fix {K : Type} [Field K] [NumberField K] {N : ℕ} {X X₀ : Setup K N} (h : Fix X X₀) :
    setupShuffleSign X = setupShuffleSign X₀ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold setupShuffleSign
  have key : ∀ (Φ Φ' : Finset (K →+* ℂ)) (q q₁ q' q'₁ : ℕ) (b₀ : Unit ⊕ Fin q' ⊕ Fin q ≃ ↥Φ × Fin N × Fin N)
      (b₀' : Unit ⊕ Fin q'₁ ⊕ Fin q₁ ≃ ↥Φ' × Fin N × Fin N)
      (b₂ : Unit ⊕ Fin q' ⊕ (↥Φ × Fin N × Fin N) ⊕ Fin q ≃ (↥Φ × Fin N × Fin N) ⊕ (↥Φ × Fin N × Fin N))
      (b₂' : Unit ⊕ Fin q'₁ ⊕ (↥Φ' × Fin N × Fin N) ⊕ Fin q₁ ≃ (↥Φ' × Fin N × Fin N) ⊕ (↥Φ' × Fin N × Fin N)),
      Φ = Φ' → q = q₁ → q' = q'₁ → HEq b₀ b₀' → HEq b₂ b₂' → shuffleSign b₀ b₂ = shuffleSign b₀' b₂' := by
    intro Φ Φ' q q₁ q' q'₁ b₀ b₀' b₂ b₂' e1 e2 e3 e4 e5
    subst e1 e2 e3
    rw [eq_of_heq e4, eq_of_heq e5]
  exact key _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5

end ArtinGaloisProofs.OmegaSignIdentity

open ArtinGalois.Z ArtinGaloisProofs.KernelOperatorEquivariance ArtinGaloisProofs.OmegaSignIdentity

theorem ArtinGalois.QuotientStokesForms.omegaIdentityOfIntegrable_holds : ArtinGalois.QuotientStokesForms.OmegaIdentityOfIntegrable := by
  unfold ArtinGalois.QuotientStokesForms.OmegaIdentityOfIntegrable ArtinGalois.QuotientStokesForms.OmegaFubiniIdentity
  intro hOI hyp K _ _ N X₀
  refine ⟨setupShuffleSign X₀, fun X hFix D η' η φ om hD hη' hη hφ hom => ?_⟩
  rw [← setupShuffleSign_eq_of_fix hFix]
  have hSourceGaloisDataForLargePrimes : PullbackHasSum := hyp.2.2.2.2.1
  have hS1 : S1 := hyp.2.2.2.2.2.2.2.2
  have hint := (hS1 K N X D η' η hD hη' hη φ hφ).1 0
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  have : SigmaFinite X.μ := by
    show SigmaFinite ((volume : Measure X.H).prod Measure.count)
    infer_instance
  unfold Setup.ZetaIntegral Setup.pair
  rw [setIntegral_prod _ hint, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_slab X D hD.1) fun z hz => ?_
  have hx : z.1 ∈ X.cone := hD.2.1 z hz.1
  rw [top_eq, topPairingFun_congr X z.1 _ _ (fun v => ∫ z' in D, ArtinGalois.QuotientStokesForms.omI X φ η z.1 z.2.out v z' ∂X.μ)
      (fun v => hom z.1 hx z.2.out v),
    ← topPairingFun_integral X _ z.1 _ _ (fun v => (hOI hyp K N X D φ η hD hη hφ z.2.out v).1 z.1 hx),
    ← integral_const_mul]
  refine setIntegral_congr_fun hD.1 fun z' hz' => ?_
  have hx' : z'.1 ∈ X.cone := hD.2.1 z' hz'
  simp only [Setup.itg, cpow_zero, one_mul]
  exact lsum X hSourceGaloisDataForLargePrimes hx hx' z.2.out z'.2.out φ hφ _ _
