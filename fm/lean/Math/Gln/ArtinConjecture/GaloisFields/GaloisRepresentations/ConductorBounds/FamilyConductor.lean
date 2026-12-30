import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorBounds.SphericalPlaces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalParameters.SumParameterComparison
set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped Classical
open NumberField
noncomputable section
open LocalCorrespondence (WD lf)

theorem ArtinGalois.FamilyConductorBounds.familyConductorBoundOfTempered_holds : ArtinGalois.FamilyConductorBounds.FamilyConductorBoundOfTempered := by
  unfold ArtinGalois.FamilyConductorBounds.FamilyConductorBoundOfTempered ArtinGalois.FamilyConductorBounds.CondWF
  intro htemperedMember hW hNP hSMO hT hIns k k' L K _ _ _ _ hS T Tw hBF hd a ε r hL
  obtain ⟨hSubgroupTreeOfCharts, hMain, hGW, hMS, hCT, hE2, hA12⟩ := hIns
  obtain ⟨κ, e₁, hκ⟩ := hW ⟨hSubgroupTreeOfCharts, hMain, hGW, hMS, hCT, hE2, hA12⟩ k k' L K hS T Tw hBF hd
  obtain ⟨e₂, hX⟩ :=
    ArtinGalois.InducedOftenGood.bCExact_holds htemperedMember hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 hNP k k' L K hS T Tw hBF hd
  refine ⟨κ, max e₁ e₂, fun e he t ht SK hbc m c φ hc hφ S => ?_⟩
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  have hsph := ArtinGaloisProofs.condWF.spherical_of_weakBaseChange (hS.le1.trans hS.le2) t SK hbc
  obtain ⟨SK', -, hbc', hex⟩ := hX e (le_of_max_le_right he) t ht
  have hsph' := ArtinGaloisProofs.condWF.spherical_of_weakBaseChange (hS.le1.trans hS.le2) t SK' hbc'
  have hAE := ArtinGaloisProofs.condWF.data_ae_eq_of_weakBaseChange (hS.le1.trans hS.le2) t SK SK' hbc hbc'
  obtain ⟨⟨ψ, hψ⟩, -⟩ := hT.comp a ε r hL K SK hsph
  have hD := ArtinGalois.BrauerParameterFamilies.sumParameterComponentOfInputs_holds hT a ε r hL K SK ψ hsph hψ
  obtain ⟨θ, hθ, hsum, -, -⟩ := hψ
  have hoff : ∀ u ∈ S, ¬ (u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig) →
      ∀ i, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((φ i).fin u) = 0 := by
    intro u _ hn i
    push_neg at hn
    exact ArtinGaloisProofs.condWF.aW_fin_eq_zero_of_spherical hL hT hNP hSMO SK SK' hsph hsph' hAE u _ (hex u ⟨_, hn.1⟩ rfl hn.2) (c i) (φ i) (hφ i)
  have hbd := hκ e (le_of_max_le_left he) t ht SK hsph hbc a ε r hL
    (S.filter fun u => u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig) (fun u hu => (Finset.mem_filter.1 hu).2)
    (fun _ => ψ.n) (fun u => ψ.fin u) (fun u _ => (hD u).1)
  have hq1 : ∀ u : RamanujanSelberg.Pl K, (1 : ℝ) ≤ ((LocalCorrespondence.lf u).q : ℝ) := fun u => by
    have := ArtinGaloisProofs.e_st.q_one_lt (LocalCorrespondence.lf u); exact_mod_cast this.le
  calc ∏ i, ∏ u ∈ S, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((φ i).fin u)
      = ∏ u ∈ S, ∏ i, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((φ i).fin u) := Finset.prod_comm
    _ = ∏ u ∈ S.filter (fun u => u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig),
          ∏ i, ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ((φ i).fin u) := by
        refine (Finset.prod_subset (Finset.filter_subset _ _) fun u hu hn => ?_).symm
        have hn' : ¬ (u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig) := fun h =>
          hn (Finset.mem_filter.2 ⟨hu, h⟩)
        simp [hoff u hu hn']
    _ ≤ ∏ u ∈ S.filter (fun u => u.under (𝓞 k) ∈ Tw.S ∨ u.under (𝓞 k) ∈ T.Sig),
          ((LocalCorrespondence.lf u).q : ℝ) ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (ψ.fin u) := by
        refine Finset.prod_le_prod₀ (fun u _ => Finset.prod_nonneg fun i _ => by positivity) fun u _ => ?_
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ (hq1 u) (ArtinGaloisProofs.condWF.sum_le hL hT SK θ hθ ψ hsum u c hc φ hφ)
    _ ≤ κ * Tw.X e ^ Module.finrank k K := hbd
