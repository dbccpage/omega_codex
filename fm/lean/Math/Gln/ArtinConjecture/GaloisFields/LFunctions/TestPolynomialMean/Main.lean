import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomialMean.LineIdentity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTestStrip
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGalois.AutomorphicHeckeAnalysis.Pt
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem mt3 (h1 : MeanCut) (h3 : Tail) (hc : ArtinGalois.SliceCentralCharacter.Coef) : CommonTestPolynomialMean := by
  intro A R r hr hp k _ _ k' L K _ _ hS T gc hb η hη C
  obtain ⟨n1, H1⟩ := h1 A hc R r hr k k' L K hS T gc hb
  obtain ⟨n2, H2⟩ := lineFull A hc R r hr k k' L K hS T gc hb
  obtain ⟨n3, H3⟩ := h3 A hc R r hr k k' L K hS T gc hb
  refine ⟨max n1 (max n2 n3), fun n hn O => ⟨0, fun M₀ _ => ⟨0, fun Tw hN _ _ G _ _ => ?_⟩⟩⟩
  obtain ⟨O₁, H3'⟩ := H3 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) Tw hN
  refine ⟨O₁, fun c x σ θ κ B h0 hθ hσ hκ hB => ?_⟩
  obtain ⟨K₀, HK⟩ := H3' c x σ θ B h0 hθ hσ (by linarith)
  refine ⟨K₀, fun i Y hY m' π' hπ s hs => ?_⟩
  rw [H1 n (le_trans (le_max_left _ _) hn) Tw hN c x B (by linarith) i Y hY m' π' hπ σ θ h0 hθ hσ s hs,
    H2 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) Tw hN c x σ θ κ B h0 hθ hσ hκ hB i m' π' hπ s hs]
  exact HK i Y hY m' π' hπ s hs

end ArtinGaloisProofs.MeanTestStrip

namespace ArtinGalois.AutomorphicHeckeAnalysis.Pt
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem j_holds : ArtinGalois.AutomorphicHeckeAnalysis.Pt.J := by
  intro h1 h3
  have key : ArtinGalois.SliceCentralCharacter.Coef → MeanTest2 := by
    intro hc A R r hr hp k _ _ k' L K _ _ hS T gc hb η hη C
    obtain ⟨n₀, H⟩ := ArtinGaloisProofs.MeanTestStrip.mt3 h1 h3 hc A R r hr hp k k' L K hS T gc hb η hη C
    refine ⟨n₀, fun n hn O => ?_⟩
    obtain ⟨M₁, H⟩ := H n hn O
    refine ⟨M₁, fun M₀ hM => ?_⟩
    obtain ⟨g₀, H⟩ := H M₀ hM
    refine ⟨g₀, fun Tw hN hg he G hS' hL => ?_⟩
    obtain ⟨O₁, H⟩ := H Tw hN hg he G hS' hL
    exact ⟨O₁, fun c x σ θ κ B hθ hθ' hσ hκ hB => H c x σ θ κ B hθ.le hθ' hσ hκ hB⟩
  have key2 : ArtinGalois.SliceCentralCharacter.Coef → MeanTest := by
    intro hc A R r hr hp k _ _ k' L K _ _ hS T gc hb η hη C
    obtain ⟨n₀, H⟩ := ArtinGaloisProofs.MeanTestStrip.mt3 h1 h3 hc A R r hr hp k k' L K hS T gc hb η hη C
    refine ⟨n₀, fun n hn O => ?_⟩
    obtain ⟨M₁, H⟩ := H n hn O
    refine ⟨M₁, fun M₀ hM => ?_⟩
    obtain ⟨g₀, H⟩ := H M₀ hM
    refine ⟨g₀, fun Tw hN hg he G hS' hL => ?_⟩
    obtain ⟨O₁, H⟩ := H Tw hN hg he G hS' hL
    refine ⟨O₁, fun c x σ κ B hσ hκ hB => ?_⟩
    obtain ⟨K₀, H⟩ := H c x σ 0 κ B le_rfl (by unfold th; positivity) hσ (by linarith) hB
    refine ⟨K₀, fun i Y hY m' π' hπ t' => ?_⟩
    have := H i Y hY m' π' hπ (line σ t') (fun j => by simp [line])
    rw [add_zero] at this
    exact this
  exact ⟨fun hc => ⟨key hc, key2 hc⟩, key⟩

end ArtinGalois.AutomorphicHeckeAnalysis.Pt
