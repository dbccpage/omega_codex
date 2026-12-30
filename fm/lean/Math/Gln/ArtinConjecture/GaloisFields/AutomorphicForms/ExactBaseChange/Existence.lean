import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.SatakeAtPlace
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.ExactBaseChange
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalParameters.SumParameterComparison
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.ExtensionComposition
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BaseChangeExactness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem main (htemperedMember : ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces) (hSubgroupTreeOfCharts : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hMain : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hA12 : ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma)
    (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) {k k' L K : DworkFamily.St.Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
    (hS : ArtinGalois.FieldTowers.Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) (t : Tw.toTower.Dat)
    (ht : ArtinGalois.InducedOftenGood.IsMemberWithWeakBaseChange hS Tw e t) :
    ∃ SK : RamanujanSelberg.RealIsobaricSum K, SK.Unitary ∧ ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK ∧
      letI := ArtinGalois.alg (hS.le1.trans hS.le2)
      ∀ (w : RamanujanSelberg.Pl K) (v : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}), w.under (𝓞 k) = v.1 → v.1 ∉ T.Sig →
        SK.HasIsobaricSatakeParameters w ((t v).map fun a => a ^ w.asIdeal.inertiaDeg (𝓞 k)) := by
  obtain ⟨htF, hWK, hWL⟩ := ht
  obtain ⟨f, hf⟩ := htF
  have hsatf : ∀ v : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}, RamanujanSelberg.Sat v.1 f.φ (t v) := hf.2.2.1
  have ht1 : ∀ v, ∀ z ∈ t v, ‖z‖ = 1 := fun v z hz => htemperedMember k Tw e t ⟨f, hf⟩ v z hz
  obtain ⟨a, ε, r, hL⟩ := hMain.llc.2.2.1
  haveI : NumberField k' := nf_of_le (hS.le2.trans hS.le3)
  obtain ⟨τ, hτU, hτsat⟩ := tau_ex hS.le1 hS.gal1 hS.ab f
  have hτ' : letI := ArtinGalois.alg hS.le1; ∀ (u : RamanujanSelberg.Pl k') (v : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}), u.under (𝓞 k) = v.1 →
      τ.HasIsobaricSatakeParameters u ((t v).map (· ^ u.asIdeal.inertiaDeg (𝓞 k))) := by
    letI := ArtinGalois.alg hS.le1
    intro u v huv
    exact hτsat u (t v) (huv ▸ hsatf v)
  have hτS : IsSum τ := isSum_of_dat hS.le1 t ht1 τ (Filter.Eventually.of_forall hτ')
  obtain ⟨B0, hB0⟩ := hWK
  have hB0S : IsSum B0 := isSum_of_dat (hS.le1.trans hS.le2) t ht1 B0 hB0
  obtain ⟨⟨ψ, hψ0⟩, -⟩ := hMain.comp a ε r hL K B0 hB0S.2
  obtain ⟨⟨φτ, hφτ⟩, -⟩ := hMain.comp a ε r hL k' τ hτS.2
  obtain ⟨SK, θ, hSK, hψ, hθ, hsum, hgood, hmono⟩ := replace hL hNP B0 hB0S ψ hψ0
  have hBC : ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK := by
    unfold ArtinGalois.EntirenessBoundedConductor.IsBC
    letI := ArtinGalois.alg (hS.le1.trans hS.le2)
    filter_upwards [hB0] with w hw v hv using hmono w _ (hw v hv)
  have hAE : letI := ArtinGalois.alg hS.le2; EqAtAlmostAllPlaces (isobaricSumDatum SK) (res K (isobaricSumDatum τ)) :=
    ae_res hS.le1 hS.le2 t τ hτU hτ' SK hSK.1 hBC
  have hLay : ∀ (M : DworkFamily.St.Fld) [NumberField M] (hM : k' ≤ M), ArtinGalois.FieldTowers.ALayer k' L M →
      ∃ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM ∧ letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum τ)) := by
    intro M _ hM hlay
    obtain ⟨BM, hBM⟩ := hWL M (hS.le1.trans hM) hlay
    have hBMS := isSum_of_dat (hS.le1.trans hM) t ht1 BM hBM
    exact ⟨BM, hBMS, ae_res hS.le1 hM t τ hτU hτ' BM hBMS.1 hBM⟩
  have hD := ArtinGalois.BrauerParameterFamilies.sumParameterComponentOfInputs_holds hSubgroupTreeOfCharts
  refine ⟨SK, hSK.1, hBC, ?_⟩
  letI := ArtinGalois.alg hS.le1; letI := ArtinGalois.alg hS.le2; letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  intro w v hwv hvSig
  have huv : (w.under (𝓞 k')).under (𝓞 k) = v.1 := (under_under hS.le1 hS.le2 w).trans hwv
  have hτu := hτ' (w.under (𝓞 k')) v huv
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob (lf (w.under (𝓞 k')))
  obtain ⟨hVu, hroots⟩ := roots_of_sat hL hNP τ hτU φτ hφτ _ _ hτu Φ hΦ
  have hunrk : ArtinGalois.BrauerParameterFamilies.UnrIn k L (hS.le1.trans (hS.le2.trans hS.le3)) v.1 := by
    intro P hP
    by_contra hne
    exact hvSig (T.ramL P hne v.1 hP)
  have hunr : ArtinGalois.BrauerParameterFamilies.UnrIn k' L (hS.le2.trans hS.le3) (w.under (𝓞 k')) :=
    ArtinGaloisProofs.a12.unrIn_top hS.le1 (hS.le2.trans hS.le3) (congrArg HeightOneSpectrum.asIdeal huv) hunrk
  have hx := exact_at hL hMain.llc hNP hA12 hD hS.le2 hS.le3 hS.fin hS.gal2 τ hτS φτ hφτ SK hSK ψ hψ θ hθ hsum
    hgood hAE hLay _ hunr hVu w rfl Φ hΦ
  rw [hroots, Multiset.map_map] at hx
  convert hx using 2
  simp only [Function.comp_apply, ← pow_mul]
  rw [deg_mul hS.le1 hS.le2 w]

end ArtinGaloisProofs.BaseChangeExactness
