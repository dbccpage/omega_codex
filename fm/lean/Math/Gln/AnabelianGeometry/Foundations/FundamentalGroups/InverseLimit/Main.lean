import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.ProjectionCompatibility
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.KernelIntersection
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.KoenigStatement

noncomputable section

namespace PadicSections
namespace G
namespace LimitIsomorphism

open B FrattiniFrame LabelledGroupData CurveSequenceStatements OpenFrattiniSequence SequenceDescentStep SequenceProjection SequenceProjectionComp SequenceProjectionKernel

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

theorem l_of (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (hK : KoenigIsomorphisms.KoenigLemmaForIsomorphisms) (hV3 : InverseLimitStatements.LimitIsomorphismStatement)
    (hU : TowerExhaustedByLevels (p := p) (l := l) (m := m) (b := b) (n := n) (s := s) (Q := Q)) :
    LimitIsomorphismExists (p := p) (l := l) (m := m) (b := b) (n := n) (s := s) (Q := Q) := by
  intro c c' z z' hz hcz hz' hcz' hS
  obtain ⟨e, heI, hec⟩ := hK Q (fun N => addedPointsDatum c z N N) (fun N => addedPointsDatum c' z' N N)
    (finite_addedPointsDatum_group hOp c z) (finite_addedPointsDatum_group hOp c' z') (piZ c z) (piZ c' z')
    (fun N => descend_step hOp c c' z z' hz hz' N) hS
  have := (compact_totallyDisconnected_towerGroup c.k c.L c.A l Set.univ).1
  have := isGalois_proLTower c.k c.L c.A l Set.univ
  have : T2Space (fullTowerGaloisGroup c.k c.L c.A l) := krullTopology_t2
  have := (compact_totallyDisconnected_towerGroup c'.k c'.L c'.A l Set.univ).1
  have := isGalois_proLTower c'.k c'.L c'.A l Set.univ
  have : T2Space (fullTowerGaloisGroup c'.k c'.L c'.A l) := krullTopology_t2
  obtain ⟨al, hal⟩ := hV3 (fullTowerGaloisGroup c.k c.L c.A l) (fullTowerGaloisGroup c'.k c'.L c'.A l)
    (fun N => (addedPointsDatum c z N N).Gp) (fun N => (addedPointsDatum c' z' N N).Gp) (prZ c z) (prZ c' z')
    (piZ c z) (piZ c' z') e (frattiniProjection_surjective c z) (frattiniProjection_surjective c' z') (isOpen_ker_frattiniProjection hOp c z)
    (isOpen_ker_frattiniProjection hOp c' z') (frattiniProjection_eq_comp_succ c z) (frattiniProjection_eq_comp_succ c' z') (iInf_ker_frattiniProjection hU c z hz hcz)
    (iInf_ker_frattiniProjection hU c' z' hz' hcz') hec
  exact ⟨al, fun N => ⟨e N, heI N, fun g => (hal N g).symm⟩⟩

end LimitIsomorphism
end G
end PadicSections
