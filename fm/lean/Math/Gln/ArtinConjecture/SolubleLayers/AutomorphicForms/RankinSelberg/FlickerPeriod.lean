import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.PeriodOnMemberSpace
namespace ArtinSoluble.X.A12.Per

theorem Per2Y_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mz.Per2Y := by
  intro H k _ _ k' L K _ _ hS T gc hk g n O hn κ Tw hN S ⟨_, ex⟩ d hd
  rw [ArtinGalois.AutomorphicHeckeAnalysis.L12.E0, dif_pos ex]
  obtain ⟨c, hc⟩ := period_eq_asai_mul_prod_localPeriod H hk T gc hn hN (exists_emb_chi H g) ex.choose_spec.1 (Norm.unr_above (ex.choose_spec.2.2.2.2.2.1 _)) d hd
  exact ⟨c, fun i τ π φ Wi Wf M a _ => hc i τ π φ Wi Wf M a⟩

theorem XPerY_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mz.XPerY := fun _ _ _ _ => Per2Y_holds

theorem Per2_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mz.MassChainPeriod := by
  intro H k _ _ k' L K _ _ hS T gc hk g n O hn κ Tw hN S ⟨_, ex⟩ d hd
  rw [ArtinGalois.AutomorphicHeckeAnalysis.L9.E0, dif_pos ex]
  obtain ⟨c, hc⟩ := period_eq_asai_mul_prod_localPeriod H hk T gc hn hN (exists_emb_chi H g) ex.choose_spec.1 (Norm.unr_above (ex.choose_spec.2.2.2.2.2.1 _)) d hd
  exact ⟨c, fun i τ π φ Wi Wf M a _ => hc i τ π φ Wi Wf M a⟩

theorem XPer_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mz.MassChainPeriodOfWeilFormula := fun _ _ _ _ => Per2_holds

end ArtinSoluble.X.A12.Per
