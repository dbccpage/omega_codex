import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.LayerStabilizer.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.OpenSubgroupIndex

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2StabFCnt_of (h : UnramifiedKernelOpenIndex) : LayerQuotientCardinality := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N hN gN hgen
  rw [sup_eq_left.2 (grdOne2StabFDer_h0_le N)]
  exact (h hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN gN hgen).2

end G
end PadicSections
