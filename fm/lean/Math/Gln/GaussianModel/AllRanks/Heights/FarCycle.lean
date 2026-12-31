import Gln.GaussianModel.AllRanks.Heights.FarCycle.Ample
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Preliminaries

namespace Grand.FarCycle
open GaussianFoundations Maass Lower

theorem nonempty_farData (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n] {m : ℕ} [NeZero m] (e : frank n = m + 1) :
    Nonempty (FarData L n m) := by
  have := Fact.mk e
  have C : Base (matrices L) (embeddingInAlgebraicClosure₂ n) (Fin m) := Classical.arbitrary _
  have one : (1 : ℝ) ≤ m := mod_cast NeZero.pos m
  exact ⟨{
    C := C.cycle
    H := C.line
    c := (5 * m)⁻¹
    pos := by positivity
    near l A := C.tendsto_val_act A (one_pos.trans_le l)
    heights d := C.hasHeights d
    excess d i := (C.intPoint d i).tendsto_excess
    size d i φ := (C.size_line d i φ).mono (mul_le_mul_of_nonneg_right (by rw [inv_inv]; linarith) (apply_nonneg mass φ)) le_rfl
    ample d _ h := C.ample d h (by gcongr; linarith) }⟩

end Grand.FarCycle
