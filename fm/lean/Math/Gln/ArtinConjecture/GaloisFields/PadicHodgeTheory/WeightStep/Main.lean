import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightStep.WeightsUnderEmbeddings
set_option autoImplicit false
open scoped NumberField
open NumberField DworkFamily.St ArtinGalois.Data

theorem ArtinGalois.AutomorphyLiftingGlobalData.stepHodgeTateOfReciprocity_holds : ArtinGalois.AutomorphyLiftingGlobalData.StepHodgeTateOfReciprocity := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.StepHodgeTateOfReciprocity ArtinGalois.AutomorphyLiftingGlobalData.StepHodgeTateWeights
  intro _hAD hSI hBA hRC p b κ _ F _ _ ι f ρ hn polarization_condition hstep hbel
  have hb := hbel
  unfold ArtinGalois.Aut.Belongs at hb
  obtain ⟨hsph, hrep, hss, -⟩ := hb
  have hatt : RegularReciprocity.St.AttachedAlmostEverywhere ι f.φ ((f.n : ℤ) - 1) ρ := by
    obtain ⟨B, hB⟩ := ArtinGaloisProofs.b1_b91.ev_off (K := F) hsph
    refine ⟨insert p B, fun P v hP hoff hv => ?_⟩
    have hpP : (p : Zb) ∉ P := hoff p (Finset.mem_insert_self _ _) (Fact.out)
    have hoffB : Off B P := fun l hl hlp => hoff l (Finset.mem_insert_of_mem hl) hlp
    have hv' : v = ArtinGaloisProofs.b1_b91.pl F P hP :=
      IsDedekindDomain.HeightOneSpectrum.ext (hv.trans (ArtinGaloisProofs.b1_b91.asIdeal_pl_eq_under F P hP).symm)
    obtain ⟨a, ha⟩ := hB P hP hoffB
    rw [← hv'] at ha
    refine ⟨a, ha, ?_⟩
    have hsat : ArtinGalois.AutomorphyLiftingGlobalData.SatOf v f.φ a :=
      ⟨f.φ, Submodule.subset_span ⟨hsph, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, ha⟩
    exact ((hBA p F ι f ρ P v a hbel hP hv hsat).1 hpP).2
  have hra : UnitaryTraceFormula.RegAlgTw f ((f.n : ℤ) - 1) := by
    intro τ
    obtain ⟨l, hl, hnd, hz⟩ := polarization_condition.2.1 τ
    refine ⟨l, hl, hnd, fun z hz' => ?_⟩
    obtain ⟨m, rfl⟩ := hz z hz'
    refine ⟨m + b, ?_⟩
    rw [hn]
    push_cast
    ring
  have hgeo : RegularReciprocity.St.GaloisRepresentationGeometric .dR := hRC.1.1.2.1.2.2.2.2.2.1
  obtain ⟨μ, hRG, hWt⟩ := hgeo p F ι f ((f.n : ℤ) - 1) (Or.inr inferInstance) hra hsph ρ hrep hss hatt
  have hμ : ∀ j : Qb →+* Ql p, μ j = stepWeights b κ := by
    intro j
    have h2 := (hSI F f b κ hn hsph).2 hstep _ _ (hWt j)
    apply ArtinGaloisProofs.StepHodgeTateTransfer.wt_eq
    rw [← h2]
    apply Multiset.map_congr rfl
    intro m _
    push_cast
    ring
  intro P hP j hj
  have hloc : ∀ j : Qb →+* Ql p, Ind j P →
      IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) 1 (stepWeights b κ) := fun j hj => by
    rw [← hμ j]
    exact (hRG.loc P hP.1 hP.2).2 j hj
  exact ⟨(hloc j hj).1, fun γ => ArtinGaloisProofs.StepHodgeTateTransfer.ht_all hloc hj γ⟩
