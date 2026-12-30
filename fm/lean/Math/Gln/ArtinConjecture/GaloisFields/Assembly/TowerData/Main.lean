import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Statements
import Gln.ArtinConjecture.GaloisFields.Assembly.InducedRepresentations.InducedFromBorel
import Gln.ArtinConjecture.GaloisFields.Assembly.TowerData.Construction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW

theorem ArtinGalois.PAN.towerEstimatesOfParts_holds : ArtinGalois.PAN.TowerEstimatesOfParts := by
  unfold ArtinGalois.PAN.TowerEstimatesOfParts
  intro hPl hA3 hA4 hK51 hG1 hOft
  unfold ArtinGalois.PW.PrimeRankTowerEstimates
  intro k k' L K _ _ _ _ hS hb' hH T A₀
  have hb : BaseField k := ArtinGaloisProofs.CMBaseFieldCondition.base_of_base' k hb'
  obtain ⟨A4₀, hA4'⟩ := hA4 k k' L K hS T hb
  obtain ⟨A, hA0, hA4, hAd, hA1⟩ : ∃ A : ℕ, A₀ ≤ A ∧ A4₀ ≤ A ∧ T.d ≤ A ∧ 1 ≤ A :=
    ⟨max (max A₀ A4₀) (max T.d 1), by omega, by omega, by omega, by omega⟩
  obtain ⟨C₁, hC₁, C₀, hC₀, hK⟩ := hK51 k k' L K hS T hb A hA1
  obtain ⟨C, hC1, hA4C⟩ := hA4' A hA4
  obtain ⟨N₃, hN₃⟩ := hA3 k k' L K hS T (⟨A, C₁, max C C₀⟩ : Consts)
  obtain ⟨N₅, hN₅⟩ := hK (max C C₀) (le_max_right _ _)
  refine ⟨⟨A, C₁, max C C₀⟩, hA0, fun N₀ => ?_⟩
  obtain ⟨n, hn, hg⟩ := hOft k k' L K hS hb' hH T (max N₀ (max N₃ N₅))
  obtain ⟨g₀, hg₀⟩ := hN₅ n (by omega)
  obtain ⟨Tw, gc, hTwN, hgap, hgc0, hgcd, hOften⟩ := hg g₀
  obtain ⟨D, hD⟩ := hg₀ Tw gc hTwN hgap
  obtain ⟨hD5, hDm⟩ := hD
  refine ⟨n, Tw, gc, by omega, hTwN, hgc0, hgcd, D.ω, D.mass, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₃ Tw n gc D hb hTwN (by rw [hTwN]; omega)
  refine ⟨⟨hPl k, ⟨hA1, hC₁, le_max_of_le_left hC1, ?_⟩, fun i => ArtinGaloisProofs.export.T_two Tw i,
    ArtinGaloisProofs.export.a3_mk _ h1 h2 h3 h4 h5,
    ArtinGaloisProofs.export.a4_mono _ A C₁ C (max C C₀) (le_max_left _ _) (hA4C C₁ Tw n gc D), hD5,
    hG1 k k' L K hS T Tw n gc D hb hTwN hgc0, ArtinGaloisProofs.export.w_pt⟩, hOften D hDm⟩
  show T.d ≤ 2 * A + 1
  omega
