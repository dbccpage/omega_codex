import «05_proposal_weighted_composition»
import WitnessedDifference.LggrIKernelComposition
namespace LggrProposalRecovery
open PaperAE004 WitnessedDifference.PathSum

theorem sum_transport {X : Type} (xs : List X) (f : X → Int) :
    (xs.map f).sum = sum intAmps xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + (xs.map f).sum = f x + sum intAmps xs f
    exact congrArg (fun z => f x + z) ih

theorem flatten_map_transport {X Y : Type} (xs : List X) (f : X → List Y) :
    flatten (xs.map f) = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x ++ flatten (xs.map f) = f x ++ xs.flatMap f
    exact congrArg (fun z => f x ++ z) ih

theorem cartesian_transport {B L R : Type} (b : B) (ls : List L) (rs : List R) :
    cartesianPairs b ls rs = rs.flatMap (fun r => ls.map (fun l => (⟨b,l,r⟩ : SegmentPair B L R))) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change _ ++ cartesianPairs b ls rs = _ ++ rs.flatMap _
    exact congrArg (fun z => (ls.map (fun l => (⟨b,l,r⟩ : SegmentPair B L R))) ++ z) ih

theorem row_factor_from_omega {B L R : Type} (row : BoundaryRow B L R) (wl : L → Int) (wr : R → Int) :
    sum intAmps row.pairs (pairProductContribution wl wr) = rowMatrixProduct wl wr row := by
  unfold BoundaryRow.pairs
  rw [cartesian_transport,sum_flatMap]
  calc
    _ = sum intAmps row.rights (fun r => wr r * sum intAmps row.lefts wl) := by
      apply sum_congr
      intro r
      rw [sum_map]
      exact (mul_sum intAmps row.lefts (wr r) wl).symm
    _ = sum intAmps row.rights wr * sum intAmps row.lefts wl :=
      (sum_mul intAmps row.rights (sum intAmps row.lefts wl) wr).symm
    _ = rowMatrixProduct wl wr row := by
      unfold rowMatrixProduct segmentSum
      rw [sum_transport,sum_transport]

theorem matrix_factor_from_omega {B L R : Type} (rows : List (BoundaryRow B L R)) (wl : L → Int) (wr : R → Int) :
    flatKernel (rows.map BoundaryRow.pairs) (pairProductContribution wl wr) = matrixKernel rows wl wr := by
  unfold flatKernel matrixKernel
  rw [sum_transport,flatten_map_transport,sum_flatMap,sum_transport]
  exact sum_congr intAmps rows _ _ (fun row => row_factor_from_omega row wl wr)

theorem recover_P5_source
    {Boundary Left Right : Type}
    (rows : List (BoundaryRow Boundary Left Right))
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (proposalLeft actionLeft : Left → Int)
    (proposalRight actionRight : Right → Int)
    (globalEval globalProposal globalAction :
      SegmentPair Boundary Left Right → Int)
    (hEval :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalEval p = evalRight p.right * evalLeft p.left)
    (hProposal :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalProposal p = proposalRight p.right * proposalLeft p.left)
    (hAction :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalAction p = actionRight p.right * actionLeft p.left) :
    flatKernel (rows.map BoundaryRow.pairs)
        (proposalWeightedContribution globalEval globalProposal globalAction) =
      matrixKernel rows
        (fun left => evalLeft left *
          proposalActionWeight proposalLeft actionLeft left)
        (fun right => evalRight right *
          proposalActionWeight proposalRight actionRight right) := by
  calc
    _ = flatKernel (rows.map BoundaryRow.pairs)
        (pairProductContribution
          (fun left => evalLeft left * proposalActionWeight proposalLeft actionLeft left)
          (fun right => evalRight right * proposalActionWeight proposalRight actionRight right)) := by
      apply PaperAE004.list_sum_map_congr_mem
      intro p hp
      unfold proposalWeightedContribution proposalActionWeight pairProductContribution
      rw [hEval p hp,hProposal p hp,hAction p hp]
      simp only [Int.mul_left_comm,Int.mul_comm]
    _ = _ := matrix_factor_from_omega rows _ _

open WitnessedDifference.LggrIKernelComposition
variable {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}

theorem recover_P5_independent_corpus [DecidableEq (Path a c)]
    (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path)
    (global : Corpus (Path a c)) (bs : Corpus Boundary)
    (rights : (b : Boundary) → Corpus (Path (toState b) c))
    (lefts : (b : Boundary) → Corpus (Path a (toState b)))
    (qg ag : Path a c → Int)
    (qr ar : (b : Boundary) → Path (toState b) c → Int)
    (ql al : (b : Boundary) → Path a (toState b) → Int)
    (eg : Path a c → Bool)
    (er : (b : Boundary) → Path (toState b) c → Bool)
    (el : (b : Boundary) → Path a (toState b) → Bool)
    (g2 : ∀ b r l, ag (g1.concat (b := b) r l) = ar b r * al b l)
    (g3 : ∀ b r l, eg (g1.concat (b := b) r l) = (er b r && el b l))
    (g4 : ∀ b r l, qg (g1.concat (b := b) r l) = qr b r * ql b l) :
    sum intAmps global.items (fun p => evaluated intAmps (eg p) (qg p * ag p)) =
      sum intAmps bs.items (fun b =>
        (sum intAmps (rights b).items (fun r => evaluated intAmps (er b r) (qr b r * ar b r))) *
        (sum intAmps (lefts b).items (fun l => evaluated intAmps (el b l) (ql b l * al b l)))) := by
  apply C1_evaluated_kernel_composition intAmps g1 global bs rights lefts
    (fun p => qg p * ag p) (fun b r => qr b r * ar b r) (fun b l => ql b l * al b l) eg er el
  · intro b r l
    change qg (g1.concat r l) * ag (g1.concat r l) = (qr b r * ar b r) * (ql b l * al b l)
    rw [g2,g4]
    simp only [Int.mul_left_comm,Int.mul_comm]
  · exact g3

#print axioms sum_transport
#print axioms flatten_map_transport
#print axioms cartesian_transport
#print axioms row_factor_from_omega
#print axioms matrix_factor_from_omega
#print axioms recover_P5_source
#print axioms recover_P5_independent_corpus
#print recover_P5_source
#print recover_P5_independent_corpus
end LggrProposalRecovery
