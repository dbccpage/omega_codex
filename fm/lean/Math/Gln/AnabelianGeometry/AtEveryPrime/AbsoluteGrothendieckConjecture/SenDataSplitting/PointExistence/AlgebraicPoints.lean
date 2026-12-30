import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.AlgebraicPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.OpenSubgroupSpan

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem algebraic_points_holds_atEveryPrime : Alg_Cut_atEveryPrime p := by
  intro hD hG X M A hF
  obtain ⟨c, hc1, hc2, -, -⟩ := hD X M
  have hsp : Submodule.span ℂ_[p] (Set.range c) ≤ Submodule.span ℂ_[p] (weightOneFormSetAtEveryPrime A M) :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact mem_span_weightOneFormSet₂_atEveryPrime A M hF (c j) (hc1 j))
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℂ_[p] (weightOneFormSetAtEveryPrime A M)
  have : Finite b := hbli.finite_of_isNoetherian
  letI : Fintype b := Fintype.ofFinite b
  have hcard : M.d + 1 ≤ Fintype.card b := by
    have h1 := Submodule.finrank_mono hsp
    rw [finrank_span_eq_card hc2, Fintype.card_fin, ← hbspan, finrank_span_set_eq_card hbli,
      Set.toFinset_card] at h1
    exact h1
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (M.d + 1)) (β := b)
    (by rwa [Fintype.card_fin])
  have hS : ∀ j, (f j : Fin M.h → ℂ_[p]) ∈ weightOneFormSetAtEveryPrime A M := fun j => hbS (f j).2
  choose hw U hUo hU using hS
  refine ⟨⟨fun j => (f j : Fin M.h → ℂ_[p]), hw, hbli.comp f f.injective, (hG _).some⟩, ?_⟩
  refine ⟨⨅ j, U j, isOpen_subgroup_iInf_fin U hUo, fun u hu v hv => ⟨?_, fun j => ?_⟩⟩
  · exact (hU 0 u (Subgroup.mem_iInf.1 hu 0) v hv).1
  · exact (hU j u (Subgroup.mem_iInf.1 hu j) v hv).2

end

end AbsoluteGrothendieck.W71.Ex
