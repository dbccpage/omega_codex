import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.ConductorStatements
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.stepCond2
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)
open ArtinGalois.StepConductorPieces (pv)

theorem join (hD : PrimeDegreePlaceDichotomy) (hSp : SplitB) (hG : ArtinGalois.StepConductorPieces.TwistedIsobaricSumNear → ArtinGalois.StepConductorPieces.InductionSumFamilyLocalMatch → InducedBaseChangeMatchesTwistSum) : ArtinGalois.StepConductorPieces.StepCondC2 := by
  unfold ArtinGalois.StepConductorPieces.StepCondC2
  intro hS hT hI hE _ hNT hEA
  unfold ArtinGalois.TopFieldLocalInputs.StepCondC
  intro hCT hM
  unfold ArtinGalois.BoundedStepLemmas.StepCond
  intro a ε r hL F K _ _ _ _ _ hTC hGal hP n w
  rcases hD F K hGal hP w with ⟨hal, hef⟩ | ⟨he, hf⟩
  · obtain ⟨χ, e, heO, hG'⟩ := hG hNT hEA hM a ε r hL F K hTC hGal hP w hal
    choose cT hcT using fun j => hT hCT a ε r hL (lf (pv (F := F) w)) n (χ j)
    obtain ⟨cI, hcI⟩ := hI a ε r hL F K w e heO n (Module.finrank F K * n)
    obtain ⟨cE, hcE⟩ := hE a ε r hL (lf (pv (F := F) w)) (Module.finrank F K * n)
    refine ⟨cE + cI + ∑ j, cT j, ?_⟩
    intro A A' φ X hA hA' hAE hφ hX hn
    subst hn
    obtain ⟨hXn, N, hN, Θ, Θ', Ψ, Ψ', d, hd, U, D, Φ, hInd, hTen, hSum, hd1, hd2, hΦ, hDψ, hid⟩ :=
      hG' A A' φ X hA hA' hAE hφ hX
    subst hN
    have h1 := (nab _ _).1 (hcE D Φ Θ Θ' Ψ Ψ' hΦ hDψ hd1 hd2 hid)
    have h2 := (nab _ _).1 (hcI _ Θ hInd)
    rw [conductorExponent_cast₂] at h2
    have h3 := hS a ε r hL _ _ d U _ Ψ hSum
    have h4 : ∀ j, |(ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (U j) : ℤ) - ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (pv (F := F) w))| ≤ (cT j : ℤ) := by
      intro j
      have := (nab _ _).1 (hcT j _ _ (isTen_cast (hd j) _ _ _ (hTen j)))
      rwa [conductorExponent_cast₂] at this
    have h5 : |(ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε Ψ : ℤ) - (Module.finrank F K : ℤ) * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (pv (F := F) w))| ≤
        ((∑ j, cT j : ℕ) : ℤ) := by
      rw [h3]
      push_cast
      have : (Module.finrank F K : ℤ) * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (pv (F := F) w)) =
          ∑ _j : Fin (Module.finrank F K), (ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (pv (F := F) w)) : ℤ) := by
        simp
      rw [this, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h4 j)
    rw [nab]
    set f := w.asIdeal.inertiaDeg (𝓞 F)
    set ee := w.asIdeal.ramificationIdx (𝓞 F)
    have hf1 : 1 ≤ f := Ideal.inertiaDeg_pos _ _
    apply div_bound f hf1
    have hl : (Module.finrank F K : ℤ) = (ee : ℤ) * f := by rw [← hef]; push_cast; ring
    rw [hl] at h5
    have : (f : ℤ) * ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin w) : ℤ) - (ee : ℤ) * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (pv (F := F) w))) =
        ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε Θ : ℤ) - ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε Ψ) - ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε Θ : ℤ) - f * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin w)) +
        ((ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε Ψ : ℤ) - ee * f * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (pv (F := F) w))) := by ring
    rw [this]
    push_cast
    calc _ ≤ |(ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε Θ : ℤ) - ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε Ψ| + |(ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε Θ : ℤ) - f * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (X.fin w)| +
          |(ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε Ψ : ℤ) - ee * f * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin (pv (F := F) w))| := by
            refine (abs_add_le _ _).trans ?_
            gcongr
            exact abs_sub _ _
      _ ≤ _ := by push_cast at h5; linarith
  · obtain ⟨C, hC⟩ := hSp hM hI a ε r hL F K hTC hGal hP n w he hf
    refine ⟨C, fun A A' φ X hA hA' hAE hφ hX hn => ?_⟩
    have := hC A A' φ X hA hA' hAE hφ hX hn
    rw [he]
    simpa using this

end ArtinGaloisProofs.stepCond2
