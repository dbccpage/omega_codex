import Mathlib
import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Statement

open Matrix

noncomputable section
namespace GeneralLinearForms.RamanujanBridge

instance ofRing (R : Type) [CommRing R] : Ops R := {}

variable {R : Type} [CommRing R] {n : ℕ}
@[simp] theorem nat_eq (m : ℕ) : (nat m : R) = m := by
  induction m with
  | zero => exact Nat.cast_zero.symm
  | succ m h => exact (congrArg (· + 1) h).trans (Nat.cast_succ m).symm
@[simp] theorem int_eq (m : ℤ) : (int m : R) = m := by
  cases m with
  | ofNat m => exact (nat_eq m).trans (Int.cast_natCast m).symm
  | negSucc m => exact (congrArg (fun x : R => -(x + 1)) (nat_eq m)).trans (by simp)
@[simp] theorem pow_eq (x : R) (m : ℕ) : pow x m = x ^ m := by
  induction m with
  | zero => exact (pow_zero x).symm
  | succ m h => exact (congrArg (· * x) h).trans (pow_succ x m).symm
theorem sum_eq (l : List R) : sum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l h => exact congrArg (x + ·) h
@[simp] theorem sum_ofFn (f : Fin n → R) : sum (List.ofFn f) = ∑ i, f i := (sum_eq _).trans List.sum_ofFn
theorem comb_eq (b : Fin n → R) (m : Fin n → ℤ) : comb b m = ∑ i, (m i : R) * b i := by simp [comb]
theorem mul_eq (g h : Matrix (Fin n) (Fin n) R) : mul g h = g * h := by
  funext a c; exact (sum_ofFn _).trans mul_apply.symm
theorem diagonalMatrix_eq_diagonal (t : Fin n → R) : diagonalMatrix t = diagonal t := rfl
theorem diagonalMatrix_one : (diagonalMatrix fun _ => 1 : Mat n R) = (1 : Matrix (Fin n) (Fin n) R) := rfl
theorem inv_iff (g : Matrix (Fin n) (Fin n) R) : Inv g ↔ IsUnit g :=
  ⟨fun ⟨h, e⟩ => .of_mul_eq_one (h : Matrix _ _ R) ((mul_eq g h).symm.trans e), fun h => ⟨h.unit⁻¹.val, (mul_eq _ _).trans h.mul_val_inv⟩⟩
theorem esym_eq (l : List R) (j : ℕ) : esym l j = (l : Multiset R).esymm j := by
  induction l generalizing j with
  | nil => cases j with
    | zero => simp [esym, Multiset.esymm]
    | succ j => rfl
  | cons x l h => cases j with
    | zero => simp [esym, Multiset.esymm]
    | succ j =>
      show esym l (j + 1) + x * esym l j = _
      rw [h, h, ← Multiset.cons_coe]
      generalize (l : Multiset R) = s
      simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.sum_map_mul_left]
theorem esym_ofFn (α : Fin n → R) (j : ℕ) : esym (List.ofFn α) j = ∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α i := by
  rw [esym_eq, ← Fin.univ_val_map, Finset.esymm_map_val]
theorem small_iff [TopologicalSpace R] (x : R) : Small x ↔ Filter.Tendsto (fun m : ℕ => x ^ m) Filter.atTop (nhds 0) := by
  rw [Small, funext (pow_eq x)]
theorem IsTop.ring [TopologicalSpace R] (h : IsTop R) : IsTopologicalRing R :=
  have : ContinuousMul R := ⟨h.mul⟩
  { continuous_add := h.add, continuous_neg := by simpa using continuous_const_mul (-1 : R) }
abbrev IsRing.toCommRing {T : Type} [Ops T] (h : IsRing T) : CommRing T :=
  .ofMinimalAxioms h.add_assoc h.zero_add h.neg_add h.mul_assoc h.mul_comm h.one_mul h.distrib

end GeneralLinearForms.RamanujanBridge
