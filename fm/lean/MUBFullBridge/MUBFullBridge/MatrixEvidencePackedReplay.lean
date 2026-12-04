import MUBFullBridge.PackedRows

/-! A proof-producing command for the cubic residual of one addressed cell.
The proposer computes signed base-2¹²⁰ row words and a product table. Separate
kernel reductions verify their entries and rule out carries before substitution
in the original deposited residual comparison. -/
namespace MUBFullBridge.MatrixEvidence

open Lean Elab Command
open CompactCover PackedRows

private def packedResidualSq (t candidate : Dense) : Nat :=
  let lq := Dense.table 12 78 candidate.get
  symPairs.foldl (fun acc (i,j) => ((List.range 12).filter (j ≤ ·)).foldl
    (fun s k => s + Gauss.sq (residualCoeff t lq i j k)) acc) 0

private theorem finish_packed_residual (p : Payload) (r : Row) (candidate : Dense)
    (h : Dense.table 12 78 candidate.get = p.l.product p.q)
    (ok : sqrtCeilAt (packedResidualSq p.t candidate) (scale^2) r.remE = true) :
    p.residualCheck r = true := by
  unfold Payload.residualCheck
  rw [← h]
  exact ok

elab "certifyPackedResidual " p:ident r:ident file:str arc:num first:num count:num
    index:num " as " result:ident : command => do
  let aux := fun (suffix : String) => mkIdent (result.getId.appendAfter suffix)
  let ev := aux "_evidence"
  let words := aux "_words"
  let left := aux "_left"
  let right := aux "_right"
  let capOut := aux "_output"
  let pass := aux "_row"
  let prod := aux "_product"
  elabCommand (← `(private def $ev : Evidence := packedRows% $file $arc $first $count $index 120))
  elabCommand (← `(private theorem $words : ∀ k : Fin 70,
    ($ev).words.getD k (0,0) = packG (2^120) 78 (($p).q.get k) := by decide +kernel))
  elabCommand (← `(private theorem $left : ∀ i : Fin 12, ∀ k : Fin 70,
    small (2^52) (($p).l.get i k) := by unfold small; decide +kernel))
  elabCommand (← `(private theorem $right : ∀ k : Fin 70, ∀ j : Fin 78,
    small (2^52) (($p).q.get k j) := by unfold small; decide +kernel))
  elabCommand (← `(private theorem $capOut : ∀ i : Fin 12, ∀ j : Fin 78,
    small (70*(2*((2^52)*(2^52)))) (($ev).product.get i j) := by unfold small; decide +kernel))
  elabCommand (← `(private theorem $pass : ∀ i : Fin 12,
    packG (2^120) 78 (($ev).product.get i) = Gauss.sum 70
      (fun k => Gauss.mul (($p).l.get i k) (($ev).words.getD k (0,0))) := by decide +kernel))
  elabCommand (← `(private theorem $prod :
    Dense.table 12 78 ($ev).product.get = ($p).l.product ($p).q :=
    verified_product (2^120) (2^52) (2^52) ($p).l ($p).q ($ev).product
      (fun k => ($ev).words.getD k (0,0)) (fun i hi k hk => $left ⟨i,hi⟩ ⟨k,hk⟩)
      (fun k hk j hj => $right ⟨k,hk⟩ ⟨j,hj⟩)
      (fun i hi j hj => $capOut ⟨i,hi⟩ ⟨j,hj⟩)
      (fun k hk => $words ⟨k,hk⟩) (fun i hi => $pass ⟨i,hi⟩) (by decide +kernel)))
  elabCommand (← `(private theorem $result : ($p).residualCheck $r = true :=
    finish_packed_residual $p $r ($ev).product $prod (by decide +kernel)))

end MUBFullBridge.MatrixEvidence
