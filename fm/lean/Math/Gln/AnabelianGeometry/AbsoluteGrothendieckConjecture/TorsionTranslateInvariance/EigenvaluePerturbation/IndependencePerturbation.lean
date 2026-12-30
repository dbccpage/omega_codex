import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.BoundedSeries

namespace AbsoluteGrothendieck.W72.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [CompleteSpace CC] {R : ℕ}

theorem exists_basis_linearIndependent_perturb (s : Set (Fin R → CC)) (hs : s.Finite) : ∃ ε : ℝ, 0 < ε ∧ ∃ b ⊆ s, ∃ _ : Fintype b,
    Module.finrank CC (Submodule.span CC s) = Fintype.card b ∧
    ∀ g : b → (Fin R → CC), (∀ v, ‖g v - v‖ < ε) → LinearIndependent CC g := by
  obtain ⟨b, hbs, hsp, hli⟩ := exists_linearIndependent CC s
  letI : Fintype b := (hs.subset hbs).fintype
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hli.eventually
  refine ⟨ε, hε, b, hbs, inferInstance, ?_, fun g hg => hball ?_⟩
  · rw [← hsp, ← finrank_span_eq_card hli, Subtype.range_coe_subtype]; rfl
  · rw [dist_pi_lt_iff hε]
    intro v
    rw [dist_eq_norm]
    exact hg v

theorem exists_uniform_linearIndependent_perturb {ι : Type} [Fintype ι] (Y : Matrix (Fin R) ι CC) : ∃ ε : ℝ, 0 < ε ∧
    ∀ S0 : Finset ι, ∃ b ⊆ {v : Fin R → CC | ∃ i ∈ S0, v = fun r => Y r i}, ∃ _ : Fintype b,
      Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ i ∈ S0, v = fun r => Y r i}) = Fintype.card b ∧
      ∀ g : b → (Fin R → CC), (∀ v, ‖g v - v‖ < ε) → LinearIndependent CC g := by
  have hfin : ∀ S0 : Finset ι, ({v : Fin R → CC | ∃ i ∈ S0, v = fun r => Y r i}).Finite := fun S0 => by
    refine ((S0.finite_toSet).image fun i => fun r => Y r i).subset ?_
    rintro v ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  choose εf hεf using fun S0 : Finset ι => exists_basis_linearIndependent_perturb _ (hfin S0)
  classical
  refine ⟨Finset.univ.inf' ⟨∅, Finset.mem_univ _⟩ εf,
    (Finset.lt_inf'_iff _).mpr fun S0 _ => (hεf S0).1, fun S0 => ?_⟩
  obtain ⟨-, b, hbs, hfb, hr, hli⟩ := hεf S0
  exact ⟨b, hbs, hfb, hr, fun g hg => hli g fun v =>
    (hg v).trans_le (Finset.inf'_le _ (Finset.mem_univ S0))⟩

end
end AbsoluteGrothendieck.W72.Core
