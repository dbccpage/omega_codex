import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.FiniteQuotients

noncomputable section

namespace PadicSections
namespace G
namespace SequenceProjectionKernel

open B FrattiniFrame LabelledGroupData CurveSequenceStatements OpenFrattiniSequence SequenceProjection

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

theorem iInf_ker_frattiniProjection (hU : TowerExhaustedByLevels (p := p) (l := l) (m := m) (b := b) (n := n) (s := s) (Q := Q))
    (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (hz : NewSeq c z) (hc : Covers c z) :
    ⨅ N, (prZ c z N).ker = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_iInf] at hg
  rw [Subgroup.mem_bot]
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  obtain ⟨N, hN⟩ := hU c z hz hc y
  obtain ⟨y', hyA, hyM⟩ := hN N le_rfl
  have hgN := hg N
  rw [ker_frattiniProjection, Subgroup.mem_comap] at hgN
  have hgN' := FrattiniSeriesMap.frattiniSeries_antitone l (le_max_left N m) hgN
  have hfix := (IntermediateField.mem_fixedField_iff _ _).1 hyM _ hgN'
  have hres := RestrictionFrattini.res_isRes RestrictionExistence₂.resEx_holds l (curve_towerRestrictionHypotheses c) (Set.subset_univ _) g y' y hyA.symm
  rw [AlgEquiv.one_apply, ← hres, hfix, hyA]

end SequenceProjectionKernel
end G
end PadicSections
