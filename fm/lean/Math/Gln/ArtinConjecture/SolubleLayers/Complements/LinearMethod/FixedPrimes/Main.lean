import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.MainTheorem
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Laws
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.Preliminaries
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.InitialFormExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FixedPrimes
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.HeckeModel
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Model
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.GaloisRepresentations.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.GaloisRepresentations.EulerBranch
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fix
open Fam (Forms Values)
open ArtinGalois.ReciprocityTheoremAssembly (FamilySystem IsPadicFamilySystem Cyc toReciprocityData)

section
variable {p : ℕ} [Fact p.Prime] {D D' : ArtinSoluble.R.Setting p} {n : ℕ} (C : Cyc D.F (p ^ n))

end

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {B : Base J.p} (hF : Main.FamilyTheorems)
include hF

variable (h2 : Main.PartB2 Δ) (hL : Linear Δ.d8) (hB : B.IsOf Δ) (rho : ∀ c (G : Main.Ground Δ c) (M : Model G B), R.HasRho M.Y)
include h2 hL hB rho

theorem at_setting (𝔰 : Fam.Source B) {c} {G : Main.Ground Δ c} {S} (hS : G.Fits S) {k m} {s : ArtinGalois.ReciprocityTheoremAssembly.WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c}
    {X : ArtinGalois.ReciprocityTheoremAssembly.Fam S k m} (l : ArtinGalois.ReciprocityTheoremAssembly.IsFam G.fam s X) (lev : X.lev = ∅) {ρ} (hρ : ArtinGalois.ReciprocityTheoremAssembly.IsRho X ρ) [B.Over S.K.toSubgroup] :
    (∀ γ ∈ S.F, γ ∉ S.E.E → ∀ g g' : S.GK, g'.1 = γ * g * γ⁻¹ → ρ.poly g' = ρ.poly g⁻¹) ∧
      ∃ Y, IsOn G.fam l.eW Y ∧ IsSeed (𝔰.values _) X ρ Y := by
  obtain ⟨M, rfl⟩ := model_at hF hB.fits hS
  obtain ⟨M, rfl⟩ := exists_model h2 hL hB M (Main.Joint.F_R_hecke hF M)
  refine ⟨fun γ h n g g' e => ?_, exists_seed M l lev hρ hF (input 𝔰 M) fun _ h =>
    ⟨(M.whole hF (input 𝔰 M).laws true false).sys, rfl, rfl, fun _ => rfl, M.isDet h, M.whole_system_tie_map_algebraMap hF h2 𝔰 _ h true false⟩⟩
  obtain rfl : g' = M.S.conjGaloisGroupK γ h g := Subtype.ext e
  exact Polynomial.map_injective (l.eT.trans M.e.symm).toRingHom (RingEquiv.injective _) (((rho c G M).a _ (isRho M l lev hρ)).conj_dual γ h n g)

theorem five [Fam.IsIso B] (𝔰 : Fam.Source B) : ArtinGalois.ReciprocityTheoremAssembly.Five (toReciprocityData Δ) := fun D₀ 𝓦 R laws => by
  rcases isEmpty_or_nonempty 𝓦.Kf with e | ⟨⟨k₀⟩⟩
  · exact ⟨by unfold FamilySystem.Cong; intros; exact e.elim ‹_›, fun 𝔰 => e.elim 𝔰.k⟩
  let G (i k) : Main.Ground Δ (R.c k) := ⟨R.D i, (R.gr i).1, R.A i, (R.gr i).2.1, (R.gr i).2.2, R.𝔊 i k, R.φ i, R.seed i _ (R.big k), R.𝓕 i k, R.a i k⟩
  have fits (i k) : (G i k).Fits (𝓦.D i) := have h := R.fits i; ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩
  have (i : 𝓦.I) : B.Over (𝓦.D i).K.toSubgroup := by
    obtain ⟨M, e⟩ := model_at hF hB.fits (fits i k₀)
    exact e ▸ (hB.preModel h2 M).setting.isOver M.S.K_le_kF
  have a (i k) := at_setting hF h2 hL hB rho 𝔰 (fits i k) (R.l₀ i k) (laws.lev i k) (R.rho i k)
  have more : MoreLaws 𝓦 := ⟨fun i => exists_refl h2 (fits i k₀), fun i k => (a i k).1,
    fun h _ _ _ bc _ hw mv _ => real_pow hF fIn hB.fits R laws h bc hw mv⟩
  obtain ⟨I⟩ := imports_of hF hB.fits R laws (𝔰.laws (W := ⟨J.b, J.κ⟩) (Δ.base.2.1 ▸ Δ.d4.pos : 0 < J.κ)) fun i k => (a i k).2
  exact ⟨cong family_alg_holds gw_holds family_rep_holds pullback_holds laws more I, down_holds family_alg_holds.2.1 family_alg_holds.2.2.1 laws more I⟩

theorem fixedPrimes {c} (hc : Δ.Large c) {G : Main.Ground Δ c} (low : G.D.F = Δ.d9.F) (M : Model G B) : R.FixedPrimes M.Y := by
  have : Fam.IsIso B := M.isIso
  refine topFive J Δ B.toZ ⟨fun c G => ((given hF h2 hL hB).model G).map (·.toMain), fun c G M => ?_⟩
    (five hF h2 hL hB rho (Fam.nonempty_source B).some) c hc G low M.toMain
  obtain ⟨M, rfl⟩ := exists_model h2 hL hB M (Main.Joint.F_R_hecke hF M)
  exact rho c G M

end ArtinSoluble.L.Fix
