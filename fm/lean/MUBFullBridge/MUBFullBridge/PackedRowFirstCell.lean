import MUBFullBridge.MatrixEvidenceCell
import MUBFullBridge.PackedRows

/-! A closed replay of the cubic residual on the first East cell of component
`(0,+1)`. All 70 input words, 12 product-row equalities and component bounds
are checked before substituting the table into the deposited residual formula. -/
namespace MUBFullBridge.PackedRowFirstCell
open MatrixEvidence PackedRows
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

private def evidence : Evidence := packedRows% "arc-00/000000.mubws.zst" 0 0 64 0 120
private abbrev candidate := evidence.product
private abbrev words := evidence.words
private def base : Nat := 2^120
private def cap : Nat := 2^52
private def outCap : Nat := 70*(2*(cap*cap))

private theorem words_match : ∀ k : Fin 70,
    words.getD k (0,0) = packG base 78 (firstPayload.q.get k) := by decide +kernel
private theorem inputsL : ∀ i : Fin 12, ∀ k : Fin 70, small cap (firstPayload.l.get i k) := by
  unfold small
  decide +kernel
private theorem inputsQ : ∀ k : Fin 70, ∀ j : Fin 78, small cap (firstPayload.q.get k j) := by
  unfold small
  decide +kernel
private theorem boundC : ∀ i : Fin 12, ∀ j : Fin 78, small outCap (candidate.get i j) := by
  unfold small
  decide +kernel
private theorem row_pass : ∀ i : Fin 12,
    packG base 78 (candidate.get i) = Gauss.sum 70
      (fun k => Gauss.mul (firstPayload.l.get i k) (words.getD k (0,0))) := by decide +kernel

/-- The proposed 12 by 78 table agrees with the original integer product. -/
theorem deposited_product_eq : Dense.table 12 78 candidate.get = firstPayload.l.product firstPayload.q :=
  verified_product base cap cap firstPayload.l firstPayload.q candidate (fun k => words.getD k (0,0))
    (fun i hi k hk => inputsL ⟨i,hi⟩ ⟨k,hk⟩)
    (fun k hk j hj => inputsQ ⟨k,hk⟩ ⟨j,hj⟩)
    (fun i hi j hj => boundC ⟨i,hi⟩ ⟨j,hj⟩)
    (fun k hk => words_match ⟨k,hk⟩) (fun i hi => row_pass ⟨i,hi⟩) (by decide +kernel)

private noncomputable def rsq : Nat :=
  let p := Dense.table 12 78 candidate.get
  symPairs.foldl (fun acc (i,j) => ((List.range 12).filter (j ≤ ·)).foldl
    (fun s k => s + Gauss.sq (residualCoeff firstPayload.t p i j k)) acc) 0

theorem deposited_cubic_residual : firstPayload.residualCheck firstRow = true := by
  unfold Payload.residualCheck
  rw [← deposited_product_eq]
  change sqrtCeilAt rsq (CompactCover.scale^2) firstRow.remE = true
  decide +kernel

#print axioms deposited_product_eq
#print axioms deposited_cubic_residual

end MUBFullBridge.PackedRowFirstCell
