import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.StandardAdditiveCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.Entireness.ConductorProduct
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.entLocB
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par

theorem _root_.ArtinGalois.FamilyConductorBounds.localEntirenessOfBaseChangeCond_holds : ArtinGalois.FamilyConductorBounds.LocalEntirenessOfBaseChangeCond := by
  unfold ArtinGalois.FamilyConductorBounds.LocalEntirenessOfBaseChangeCond
  intro hStd hBC
  unfold ArtinGalois.FamilyConductorBounds.EntLocB
  intro htemperedMember hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 k k' L K _ _ _ _ hS T Tw hBase hd a ε r hL Bv hBv hn hAE
  classical
  obtain ⟨D, cD, hD, hcond, hnn, hfin⟩ := hStd K
  obtain ⟨κ, M₀, e₁, H⟩ := hBC htemperedMember hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 k k' L K hS T Tw hBase hd a ε r hL Bv hBv hn hAE
  set Tf := hfin.toFinset with hTf
  have hT : ∀ v, cD v ≠ 0 → v ∈ Tf := fun v h => by simp [Tf, h]
  have hq : ∀ v : RamanujanSelberg.Pl K, (1 : ℝ) ≤ ((LocalCorrespondence.lf v).q : ℝ) := fun v => by
    have := q_pos v
    have h1 : (0 : ℕ) < (LocalCorrespondence.lf v).q := by exact_mod_cast this
    exact_mod_cast h1
  refine ⟨κ * (∏ v ∈ Tf, ((LocalCorrespondence.lf v).q : ℝ) ^ cD v) ^ M₀, e₁, ?_⟩
  intro e he t ht SK m c η SKp hc hIs hR hSKp Φ hΦ hLs
  obtain ⟨hsum, hbd⟩ := H e he t ht SK m c η SKp hc hIs hR hSKp Φ hΦ hLs
  refine ⟨D, cD, hD, hcond, fun S => ⟨?_, ?_⟩⟩
  · exact one_le_two (fun v : RamanujanSelberg.Pl K => ((LocalCorrespondence.lf v).q : ℝ)) hq S _
      fun i v => add_nonneg (Int.natCast_nonneg _) (mul_nonneg (Int.natCast_nonneg _) (hnn v))
  · rw [split (fun v : RamanujanSelberg.Pl K => ((LocalCorrespondence.lf v).q : ℝ)) hq S (fun i v => ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η i).fin v))
      (fun i => (η i).n) cD]
    have hA := hbd S
    have hB := diff_le (fun v : RamanujanSelberg.Pl K => ((LocalCorrespondence.lf v).q : ℝ)) hq S Tf (fun i => (η i).n) cD hnn hT M₀ hsum
    have hA1 : 1 ≤ ∏ i, ∏ v ∈ S, ((LocalCorrespondence.lf v).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η i).fin v) := by
      have := one_le_two (fun v : RamanujanSelberg.Pl K => ((LocalCorrespondence.lf v).q : ℝ)) hq S
        (fun i v => (ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((η i).fin v) : ℤ)) fun i v => Int.natCast_nonneg _
      simpa [zpow_natCast] using this
    have hB0 : 0 ≤ ∏ i, ∏ v ∈ S, ((LocalCorrespondence.lf v).q : ℝ) ^ (((η i).n : ℤ) * cD v) :=
      Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun v _ =>
        zpow_nonneg (le_trans zero_le_one (hq v)) _
    calc _ ≤ (κ * Tw.X e ^ (T.d * Module.finrank ℚ k)) *
          ∏ i, ∏ v ∈ S, ((LocalCorrespondence.lf v).q : ℝ) ^ (((η i).n : ℤ) * cD v) := mul_le_mul_of_nonneg_right hA hB0
      _ ≤ (κ * Tw.X e ^ (T.d * Module.finrank ℚ k)) * (∏ v ∈ Tf, ((LocalCorrespondence.lf v).q : ℝ) ^ cD v) ^ M₀ :=
          mul_le_mul_of_nonneg_left hB (by linarith)
      _ = _ := by ring

end ArtinGaloisProofs.entLocB
