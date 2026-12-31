import Gln.ArtinConjecture.GaloisFields.LFunctions.ConductorTower.BoundAtPlaces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.UnitaryBaseChange
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGaloisProofs.condJ

theorem ArtinGalois.TemperedBaseChangeBounds.conductorBoundOfTemperedSteps_holds : ArtinGalois.TemperedBaseChangeBounds.ConductorBoundOfTemperedSteps := by
  unfold ArtinGalois.TemperedBaseChangeBounds.ConductorBoundOfTemperedSteps ArtinGalois.RamifiedPlaceBounds.RamifiedConductorPartBound
  intro htemperedMember hC hE hTop hI k k' L K _ _ _ _ hS T Tw hB hd
  have hT : ArtinGalois.AutomorphicAnalyticInputs.Tree := hI.1
  have hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main := hI.2.1
  have hLLC : LocalCorrespondence.LLC := hM.llc
  obtain ⟨a₀, ε₀, r₀, hL₀⟩ := hLLC.2.2.1
  obtain ⟨e₁, C, hR⟩ := boundK htemperedMember hC hE hTop hI hS T Tw hB hd hL₀
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  have hQ : {v : RamanujanSelberg.Pl K | HeightOneSpectrum.under (𝓞 k) v ∈ Tw.S ∪ T.Sig}.Finite :=
    over_fin (F' := K) ((Tw.S ∪ T.Sig : Finset (RamanujanSelberg.Pl k)) : Set (RamanujanSelberg.Pl k)) (Finset.finite_toSet _)
  refine ⟨∏ u ∈ hQ.toFinset, RamanujanSelberg.q u ^ C, e₁, fun e he t hmem SK hsph hbc a ε r hL S hSQ m V hV => ?_⟩
  obtain ⟨Xr, hXr⟩ := (hM.comp a ε r hL K SK hsph).1
  have hX0 : OfSum r₀ SK Xr := by
    obtain ⟨θ, h1, h2, h3, h4⟩ := hXr
    exact ⟨θ, fun i => ArtinGaloisProofs.EpsilonGammaBounds.ofForm_r hLLC hL hL₀ (h1 i), h2, h3, h4⟩
  have hbd : ∀ u ∈ S, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (V u) ≤ βf (hS.le1.trans hS.le2) Tw.Sd Tw.N e u + C := by
    intro u hu
    obtain ⟨hn, hiso⟩ := (ArtinGalois.BrauerParameterFamilies.sumParameterComponentOfInputs_holds hT a ε r hL K SK Xr hsph hXr u).2 (m u) (V u) (hV u hu)
    rw [← ArtinGaloisProofs.EpsilonGammaBounds.aW_eq_of_iso (ε := ε) hiso, ArtinGaloisProofs.EpsilonGammaBounds.aW_cast_eq, ArtinGaloisProofs.EpsilonGammaBounds.aW_eq_of_isL hLLC hL hL₀]
    exact hR e he t hmem SK hsph hbc Xr hX0 u (Finset.mem_union.2 (hSQ u hu))
  have hq : ∀ u : RamanujanSelberg.Pl K, (0 : ℝ) ≤ RamanujanSelberg.q u := fun u => by linarith [one_le_q u]
  have h1 : ∏ u ∈ S, RamanujanSelberg.q u ^ C ≤ ∏ u ∈ hQ.toFinset, RamanujanSelberg.q u ^ C :=
    Finset.prod_le_prod_of_subset_of_one_le₀
      (fun u hu => hQ.mem_toFinset.2 (Finset.mem_union.2 (hSQ u hu)))
      (fun u _ => pow_nonneg (hq u) _) (fun u _ _ => one_le_pow₀ (one_le_q u))
  have h2 : ∏ u ∈ S, RamanujanSelberg.q u ^ βf (hS.le1.trans hS.le2) Tw.Sd Tw.N e u ≤ Tw.X e ^ Module.finrank k K := by
    have hb := prod_bound (k := k) (K := K) Tw.Sd S (Tw.N * e)
    have e1 : ∀ u ∈ S, RamanujanSelberg.q u ^ βf (hS.le1.trans hS.le2) Tw.Sd Tw.N e u =
        RamanujanSelberg.q u ^ (if HeightOneSpectrum.under (𝓞 k) u ∈ Tw.Sd then
          u.asIdeal.ramificationIdx (𝓞 k) * (Tw.N * e) else 0) := by
      intro u _
      simp only [βf, mul_assoc]
    rw [Finset.prod_congr rfl e1]
    refine hb.trans (le_of_eq ?_)
    unfold ArtinGalois.FieldTowers.Tower.X ArtinGalois.FieldTowers.Tower.T
    rw [Finset.prod_pow, ← pow_mul, ← pow_mul]
    ring_nf
  calc ∏ u ∈ S, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (V u)
      ≤ ∏ u ∈ S, RamanujanSelberg.q u ^ (βf (hS.le1.trans hS.le2) Tw.Sd Tw.N e u + C) :=
        Finset.prod_le_prod₀ (fun u _ => pow_nonneg (hq u) _)
          (fun u hu => pow_le_pow_right₀ (one_le_q u) (hbd u hu))
    _ = (∏ u ∈ S, RamanujanSelberg.q u ^ C) * ∏ u ∈ S, RamanujanSelberg.q u ^ βf (hS.le1.trans hS.le2) Tw.Sd Tw.N e u := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun u _ => by rw [pow_add, mul_comm]
    _ ≤ (∏ u ∈ hQ.toFinset, RamanujanSelberg.q u ^ C) * Tw.X e ^ Module.finrank k K :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun u _ => pow_nonneg (hq u) _)
          (Finset.prod_nonneg fun u _ => pow_nonneg (hq u) _)
