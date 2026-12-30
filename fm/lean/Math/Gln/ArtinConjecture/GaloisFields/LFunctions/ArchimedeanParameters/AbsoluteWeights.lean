import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanParameters.MultisetOccurrence
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.GammaFactorLayers
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.ExtensionComposition
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.ComplexCentralCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanParameters.MaximalWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Ramanujan.TemperedCMFields
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.infGamS
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

theorem ground (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {Tw : ArtinGalois.FieldTowers.Tower2 k} {e : ℕ}
    {t : Tw.Dat} {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) (hs : Sph f.φ) (φ : Fam k)
    (hφ : OfSum r (single f) φ) (w : InfinitePlace k) (hw : w.IsComplex) :
    ∀ x ∈ G (φ.co w hw), ∃ τ, ∃ l ∈ Tw.l τ, x = (l.natAbs : ℂ) := by
  intro x hx
  obtain ⟨⟨m, ν⟩, hc, rfl⟩ := Multiset.mem_map.1 hx
  have hof : OfForm r f φ := (((env hM).2.2.1.1 a ε r hL k k).2.2.2.2.2 f φ).1 hφ
  have hinf := ((hT.conductorInfCharCompat₂ k f hs).2.2 a ε r hL φ hof w hw).1
  rw [ArtinGaloisProofs.FamilyCount.infinitesimalChar_of_member hT hm] at hinf
  have hmem : ν + (m : ℂ) / 2 ∈ (Tw.l w.embedding).map fun l : ℤ => (l : ℂ) :=
    hinf.symm ▸ Multiset.mem_map.2 ⟨(m, ν), hc, rfl⟩
  obtain ⟨l, hl, hν⟩ := Multiset.mem_map.1 hmem
  have hr : |ν.re| < 1 / 2 :=
    ((hM.small a ε r hL k (single f) φ ⟨fun _ => rfl, fun _ => hs⟩ hφ).2.2 w hw).1 _ hc
  refine ⟨w.embedding, l, hl, ?_⟩
  have h1 : (l : ℝ) = ν.re + (m : ℝ) / 2 := by
    have := congrArg Complex.re hν
    simpa using this
  have h2 : ((2 * l - m : ℤ) : ℝ) = 2 * ν.re := by push_cast; linarith
  have h3 : |2 * l - m| < 1 := by
    have : ((|2 * l - m| : ℤ) : ℝ) < 1 := by
      rw [Int.cast_abs, h2, abs_mul, abs_two]; linarith
    exact_mod_cast this
  have h4 : 2 * l = m := by
    rw [abs_lt] at h3; omega
  subst h4
  have hν0 : ν = 0 := by
    push_cast at hν
    linear_combination -hν
  rw [hν0, Int.natAbs_mul]
  simp

end ArtinGaloisProofs.infGamS

open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par in
theorem ArtinGalois.FamilyConductorBounds.infGamS_holds : ArtinGalois.FamilyConductorBounds.InfGamS := by
  unfold ArtinGalois.FamilyConductorBounds.InfGamS
  intro hT hM _ hE
  unfold ArtinGalois.FamilyConductorBounds.InfGam
  intro a ε r hL k k' L K _ _ _ _ hS Tw _
  refine ⟨0, fun e _ t ht SK hSK j hj φj hφj w hw c hc => ?_⟩
  obtain ⟨htF, -, hWL⟩ := ht
  obtain ⟨f, hf⟩ := htF
  have hs : Sph f.φ := hf.1.2.2.1
  have hsatf : ∀ v : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}, RamanujanSelberg.Sat v.1 f.φ (t v) := hf.2.2.1
  have ht1 : ∀ v, ∀ z ∈ t v, ‖z‖ = 1 := fun v z hz => ArtinGaloisProofs.TemperedAlgebraicFormsCM.temp k Tw e t ⟨f, hf⟩ v z hz
  haveI : NumberField k' := ArtinGaloisProofs.BaseChangeExactness.nf_of_le (hS.le2.trans hS.le3)
  haveI := IsCMField.to_isTotallyComplex (K := k)
  letI := ArtinGalois.alg hS.le1
  haveI := hS.gal1
  obtain ⟨τ, hτU, hτsat⟩ := ArtinGaloisProofs.BaseChangeExactness.tau_ex hS.le1 hS.gal1 hS.ab f
  have hτ' : ∀ (u : RamanujanSelberg.Pl k') (v : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}), u.under (𝓞 k) = v.1 →
      τ.HasIsobaricSatakeParameters u ((t v).map (· ^ u.asIdeal.inertiaDeg (𝓞 k))) :=
    fun u v huv => hτsat u (t v) (huv ▸ hsatf v)
  have hτev : ArtinGalois.EntirenessBoundedConductor.IsBC hS.le1 t τ := Filter.Eventually.of_forall hτ'
  have hτS : IsSum τ := ArtinGaloisProofs.BaseChangeExactness.isSum_of_dat hS.le1 t ht1 τ hτev
  have hN : ∀ v, (t v).card = f.n := fun v => (hsatf v).1
  have hLay : ∀ (M : DworkFamily.St.Fld) [NumberField M] (hM' : k' ≤ M), ArtinGalois.FieldTowers.ALayer k' L M →
      ∃ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM ∧ SM.rank = τ.rank ∧ letI := ArtinGalois.alg hM'; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum τ)) := by
    intro M _ hM' hlay
    obtain ⟨BM, hBM⟩ := hWL M (hS.le1.trans hM') hlay
    have hBMS := ArtinGaloisProofs.BaseChangeExactness.isSum_of_dat (hS.le1.trans hM') t ht1 BM hBM
    exact ⟨BM, hBMS, (ArtinGaloisProofs.entLocC.rank_eq (hS.le1.trans hM') t BM hBM _ hN).trans
      (ArtinGaloisProofs.entLocC.rank_eq hS.le1 t τ hτev _ hN).symm, ArtinGaloisProofs.BaseChangeExactness.ae_res hS.le1 hM' t τ hτU hτ' BM hBMS.1 hBM⟩
  have hLayers : ArtinGalois.BrauerParameterFamilies.Layers k' L τ := fun M _ hM' hl =>
    (hLay M hM' hl).imp fun _ h => ⟨h.1, h.2.2⟩
  have h2L : k' ≤ L := hS.le2.trans hS.le3
  have hLL : ArtinGalois.FieldTowers.ALayer k' L L := ⟨h2L, le_rfl, 0, by simp⟩
  obtain ⟨SL, hSL, -, hLAE⟩ := hLay L h2L hLL
  obtain ⟨ψL, hψL⟩ := (hM.comp a ε r hL L SL hSL.2).1
  haveI : IsTotallyComplex k' := ArtinGaloisProofs.infGamS.isTotallyComplex_of_le₂ hS.le1 inferInstance
  haveI : IsTotallyComplex K := ArtinGaloisProofs.infGamS.isTotallyComplex_of_le₂ hS.le2 inferInstance
  letI := ArtinGalois.alg hS.le2
  let v := w.comap (algebraMap k' K)
  have hv : v.IsComplex := IsTotallyComplex.isComplex _
  obtain ⟨Y, -, hY⟩ := ArtinGaloisProofs.infGamS.fibre hM hT.smo hL h2L hS.fin hS.gal2 τ hLayers SL hSL hLAE ψL hψL v
  have hSKS : IsSum SK := ArtinGaloisProofs.BaseChangeExactness.isSum_of_dat (hS.le1.trans hS.le2) t ht1 SK hSK
  have hAE : EqAtAlmostAllPlaces (isobaricSumDatum SK) (res K (isobaricSumDatum τ)) := ArtinGaloisProofs.BaseChangeExactness.ae_res hS.le1 hS.le2 t τ hτU hτ' SK hSKS.1 hSK
  obtain ⟨φτ, hφτ⟩ := (hM.comp a ε r hL k' τ hτS.2).1
  obtain ⟨φ0, hφ0⟩ := (hM.comp a ε r hL k (single f) (fun _ => hs)).1
  have hAE0 : EqAtAlmostAllPlaces (isobaricSumDatum τ) (res k' (isobaricSumDatum (single f))) := by
    rw [ArtinGaloisProofs.infGamS.datS_single]
    have hu := ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := k') Tw.S.finite_toSet.eventually_cofinite_notMem
    filter_upwards [hu] with u hu
    intro m _
    rw [ArtinGaloisProofs.WeakTransferDataEquality.sumDatum_eq_powerSum_total hτU, ← ((ArtinGaloisProofs.WeakTransferDataEquality.isobaric_satake_iff hτU _ _).1 (hτ' u ⟨_, hu⟩ rfl)).2]
    simp [res, cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f (hsatf ⟨_, hu⟩), ps, Multiset.map_map, ← pow_mul]
  have hstep := ArtinGaloisProofs.infGamS.same_sol hM hT.smo hL hS.le1 hS.gal1
    (by first | exact isSolvable_of_comm hS.ab | exact Group.isSolvable_of_comm hS.ab)
    (single f) τ ⟨fun _ => rfl, fun _ => hs⟩ hτS hAE0 φ0 φτ hφ0 hφτ v hv (IsTotallyComplex.isComplex _)
  have hPA : ∀ x ∈ ArtinGaloisProofs.infGamS.G (φτ.co v hv), ∃ τ, ∃ l ∈ Tw.l τ, x = (l.natAbs : ℂ) := by
    rw [hstep]
    exact ArtinGaloisProofs.infGamS.ground hT hM hL hf hs φ0 hφ0 _ _
  have hP0 : ArtinGaloisProofs.infGamS.G (φτ.co v hv) ≠ 0 := by
    intro h0
    have h1 := congrArg Multiset.card (hstep.symm.trans h0)
    rw [ArtinGaloisProofs.infGamS.G, Multiset.card_map, φ0.dimC, Multiset.card_zero] at h1
    have h2 := ((hM.comp a ε r hL k (single f) (fun _ => hs)).2 φ0 hφ0).1
    have h3 := f.pos
    have : φ0.n = f.n := ((((ArtinGaloisProofs.infGamS.env hM).2.2.1.1 a ε r hL k k).2.2.2.2.2 f φ0).1 hφ0).1.symm
    omega
  obtain ⟨p, q, hpq⟩ := ArtinGaloisProofs.infGamS.brauer hM hT.smo hE hL h2L hS.gal2 τ hτS φτ hφτ v hv Y (by
    intro M _ hM' hl
    obtain ⟨SM, hSM, hrk, hae⟩ := hLay M hM' hl
    obtain ⟨ψ, hψ⟩ := (hM.comp a ε r hL M SM hSM.2).1
    exact ⟨SM, ψ, hSM, hae, hrk, hψ, hY M hM' hl SM hSM hae ψ hψ⟩)
  obtain ⟨X, hX⟩ := (hM.comp a ε r hL K SK hSKS.2).1
  obtain ⟨p', q', hpq'⟩ := ArtinGaloisProofs.infGamS.brauer hM hT.smo hE hL hS.le3 (ArtinGaloisProofs.a12.galois_top hS.le2 hS.le3 hS.gal2)
    SK hSKS X hX w hw Y (by
    intro M _ hM' hl
    have hl' : ArtinGalois.FieldTowers.ALayer k' L M := ⟨hS.le2.trans hM', hl.2.1, hl.2.2⟩
    obtain ⟨SM, hSM, hrk0, hae⟩ := hLay M (hS.le2.trans hM') hl'
    obtain ⟨ψ, hψ⟩ := (hM.comp a ε r hL M SM hSM.2).1
    letI := ArtinGalois.alg hM'; letI := ArtinGalois.alg (hS.le2.trans hM')
    have hrk : SM.rank = SK.rank := hrk0.trans ((ArtinGaloisProofs.entLocC.rank_eq hS.le1 t τ hτev _ hN).trans
      (ArtinGaloisProofs.entLocC.rank_eq (hS.le1.trans hS.le2) t SK hSK _ hN).symm)
    refine ⟨SM, ψ, hSM, ArtinGaloisProofs.infGamS.ae_top hS.le2 hM' hAE hae, hrk, hψ, fun u hu huw => ?_⟩
    refine hY M (hS.le2.trans hM') hl' SM hSM hae ψ hψ u hu ?_
    show _ = w.comap (algebraMap k' K)
    rw [← huw, ← InfinitePlace.comap_comp]
    congr 1)
  obtain ⟨θ, hθ, -, -, hθc⟩ := hX
  have hsingle := ((ArtinGaloisProofs.infGamS.env hM).2.2.1.1 a ε r hL K K).2.2.2.2.2 (SK.f j)
  have hco : (θ j).co = φj.co :=
    (((hM.comp a ε r hL K (single (SK.f j)) fun _ => hj).2 _ ((hsingle _).2 (hθ j))).2.2.2 _
      ((hsingle _).2 hφj)).1.2
  have hcX : c ∈ X.co w hw := by
    rw [hθc w hw, Multiset.mem_sum]
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hco]
    exact Multiset.mem_map.2 ⟨c, hc, by simp [hSKS.1 j]⟩
  have hxY := (ArtinGaloisProofs.infGamS.mem_rel hpq').1 _ (Multiset.mem_map_of_mem _ hcX)
  exact hPA _ ((ArtinGaloisProofs.infGamS.mem_rel hpq).2 hP0 _ hxY)
