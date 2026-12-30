import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
open NumberField Set Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL.Loc (Kf mem_Kf cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst gl_ext continuous_localComponent₂ eventually_localComponent_mem_integral₂ Kf_compact)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem exists_finset_trivial_at_mem_open_subgroup {J : Subgroup (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))} (Jo : IsOpen (J : Set (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)))) :
    ∃ S : Finset (Pl K), ∀ g ∈ Kf K (Fin n), (∀ v ∈ S, cp v g = 1) → g ∈ J := by
  obtain ⟨S, hS⟩ := (Kf_compact.diff Jo).elim_finite_subfamily_closed (fun v : Pl K => cp v ⁻¹' {1})
    (fun v => isClosed_singleton.preimage (continuous_localComponent₂ v)) (Set.disjoint_iff_inter_eq_empty.2 <| Set.eq_empty_of_forall_notMem fun g ⟨a, b⟩ => a.2 (by
      rw [show g = 1 from gl_ext fun v => (mem_iInter.1 b v).trans (map_one _).symm]; exact J.one_mem))
  refine ⟨S, fun g hg h1 => by_contra fun c => ?_⟩
  exact Set.eq_empty_iff_forall_notMem.1 hS.inter_eq g ⟨⟨hg, c⟩, mem_iInter₂.2 fun w hw => h1 w hw⟩
end InducedModule.TypeSpaceFiniteDim
