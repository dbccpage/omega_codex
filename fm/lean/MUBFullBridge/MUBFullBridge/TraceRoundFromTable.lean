import MUBFullBridge.NearestGridRounding
import MUBFullBridge.CellIndexTransport

/-! Contracting the six diagonal symplectic minors with the proposed matrix V
is the pre-round trace computation used by the row decoder. -/

namespace MUBFullBridge.SingleRoundWitness
open MatrixEvidence CompactCover ExteriorPerturbation CellIndexTransport

theorem gauss_sum_fin (n : Nat) (f : Nat → Gauss) : Gauss.sum n f = ∑ i : Fin n, f i.val := by
  have acc (k : Nat) (a : Gauss) :
      (List.range k).foldl (fun z i => z + f i) a = a + ∑ i : Fin k, f i.val := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ,List.foldl_append,ih,Fin.sum_univ_castSucc,add_assoc]
  change (List.range n).foldl (fun z i => z + f i) 0 = _
  simpa only [zero_add] using acc n 0

def diagonalPair (k : Fin 6) : Pair 12 :=
  ⟨(⟨k.val,by omega⟩,⟨k.val+6,by omega⟩),by change k.val < k.val+6; omega⟩

private theorem mask_count : ∀ p : Pair 12,
    (if p.val.1.val < 6 ∧ p.val.2.val = p.val.1.val + 6 then 1 else 0 : Nat) =
      ∑ k : Fin 6, if p = diagonalPair k then 1 else 0 := by decide +kernel

private theorem factor_mask (i : Fin 1) (p : Pair 12) (a : Gauss) :
    Gauss.mul (traceMask i p) a = ∑ k : Fin 6, if p = diagonalPair k then a else 0 := by
  let count : Nat := if p.val.1.val<6 ∧ p.val.2.val=p.val.1.val+6 then 1 else 0
  have hc : Gauss.mul (traceMask i p) a = count • a := by
    by_cases h : p.val.1.val<6 ∧ p.val.2.val=p.val.1.val+6 <;>
      simp [count,traceMask,h,Gauss.mul]
  rw [hc,show count = _ from mask_count p, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp

private theorem sum_mask (f : Pair 12 → Gauss) (i : Fin 1) :
    (∑ p, Gauss.mul (traceMask i p) (f p)) = ∑ k : Fin 6, f (diagonalPair k) := by
  simp_rw [factor_mask]
  rw [Finset.sum_comm]
  simp

private theorem wedge_lookup : ∀ p : Pair 8,
    wedgePairs[pairIndex p]? = some (p.val.1.val,p.val.2.val) := by decide +kernel

private theorem trace_num_grid (w v : Dense) (i : Fin 1) (c : Fin 12) :
    traceNumerator w v c.val = traceRaw w v i c := by
  let f (ij : Nat × Nat) : Gauss := Gauss.sum 6 fun k =>
    Gauss.sub (Gauss.mul (w.get k ij.1) (w.get (k+6) ij.2))
      (Gauss.mul (w.get k ij.2) (w.get (k+6) ij.1))
  change Gauss.sum 28 (fun j => Gauss.mul ((wedgePairs.map f).getD j (0,0)) (v.get j c.val)) = _
  rw [gauss_sum_fin, ← pairEquiv.sum_comp]
  change (∑ j : Pair 8, Gauss.mul ((wedgePairs.map f).getD (pairIndex j) (0,0))
    (gridV v j c)) = ∑ j : Pair 8, Gauss.mul (matmul traceMask (wedgeW w) i j) (gridV v j c)
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,wedge_lookup]
  change f _ = _
  rw [matmul,sum_mask]
  exact gauss_sum_fin 6 _

/-- Equality of the stored covector with the rounded Rust trace table supplies
the Frobenius rounding comparison for the twelve physical trace coefficients. -/
theorem traceRoundCheck_of_table (p : Payload) (h : p.traceCheck = true)
    (nr : p.t.rows = 1) (nc : p.t.cols = 12) : traceRoundCheck p = true := by
  apply checked_of_rounded _ _ (by decide) (by decide) _ _
  intro i j
  have he := Payload.trace_entry h j.isLt (by omega) (by simpa only [nc] using j.isLt)
  exact he.trans (congrArg (fun z => Gauss.rounded z (scale^2)) (trace_num_grid p.w p.v i j))

end MUBFullBridge.SingleRoundWitness
