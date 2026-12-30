import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Imprimitivity
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.BlockCyclicCharpoly
open Matrix
variable {R : Type} [CommRing R]
theorem det_bd {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (M : ∀ i, Matrix (n i) (n i) R) :
    (blockDiagonal' M).det = ∏ i, (M i).det := by
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Equiv.injective _)
  have h : (blockDiagonal' M).BlockTriangular Sigma.fst := blockTriangular_blockDiagonal' M
  rw [h.det_fintype]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype a).symm]
  congr 1; ext x y
  simp [toSquareBlock_def, Equiv.sigmaSubtype]
theorem sim {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (P : Matrix m n R) (Q : Matrix n m R) (B : Matrix n n R) (h : Q * P = 1) :
    (P * B * Q).charpolyRev = B.charpolyRev := by
  unfold charpolyRev
  rw [Matrix.map_mul, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.mul_assoc, h, Matrix.one_mul]
def cyc {n : Type} (p : ℕ) (D E : Matrix n n R) : Matrix (ZMod p × n) (ZMod p × n) R :=
  of fun x y => if x.1.val = y.1.val + 1 then D x.2 y.2 else if x.1.val = 0 ∧ y.1.val + 1 = p then E x.2 y.2 else 0
theorem det_cyc {n : Type} [Fintype n] [DecidableEq n] (p : ℕ) [NeZero p] (D E : Matrix n n R) :
    (1 - cyc p D E).det = (1 - E * D ^ (p - 1)).det := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  let N : Matrix (Fin (L+1) × n) (Fin (L+1) × n) R := of fun x y => if x.1.val = y.1.val + 1 then D x.2 y.2 else 0
  let Y : Matrix (Fin (L+1) × n) n R := of fun x y => (D ^ x.1.val) x.2 y
  let Y0 : Matrix (Fin (L+1) × n) n R := of fun x y => if x.1 = 0 then (1 : Matrix n n R) x.2 y else 0
  let Z : Matrix n (Fin (L+1) × n) R := of fun x y => if y.1 = Fin.last L then E x y.2 else 0
  have h1 : (1 - N) * Y = Y0 := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    ext ⟨j, c⟩ a
    rw [Matrix.sub_apply, mul_apply, Fintype.sum_prod_type]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [N, Y, Y0]
    · rw [Finset.sum_eq_single j.castSucc]
      · simp [N, Y, Y0, pow_succ', mul_apply]
      · intro b _ hb
        have : j.val ≠ b.val := fun h => hb (Fin.ext h.symm)
        simp [N, this]
      · simp
  have h2 : Z * Y = E * D ^ L := by
    ext c a
    rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last L)]
    · simp [Z, Y, mul_apply]
    · intro b _ hb; simp [Z, hb]
    · simp
  have h3 : (1 - N).det = 1 := by
    have : (1 - N).BlockTriangular (fun x => OrderDual.toDual x.1) := by
      intro x y h
      have h' : x.1.val < y.1.val := h
      have : x ≠ y := fun e => by simp [e] at h'
      have h4 : x.1.val ≠ y.1.val + 1 := by omega
      simp [N, this, h4]
    rw [this.det_fintype]
    refine Finset.prod_eq_one fun a _ => ?_
    refine (congrArg det ?_).trans det_one
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have : x.1 = y.1 := OrderDual.toDual.injective (hx.trans hy.symm)
    simp [toSquareBlock_def, N, this, one_apply]
  have h4 : (1 - N) * (1 - Y * Z) = 1 - (of fun x y => if x.1.val = y.1.val + 1 then D x.2 y.2 else if x.1.val = 0 ∧ y.1.val + 1 = L + 1 then E x.2 y.2 else 0) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h1, Matrix.mul_one, sub_sub]
    congr 1
    ext ⟨j, c⟩ ⟨i, a⟩
    simp only [Matrix.add_apply, mul_apply, N, Y0, Z, of_apply, Fin.ext_iff, Fin.val_zero, Fin.val_last, Nat.add_right_cancel_iff]
    by_cases e1 : j.val = 0 <;> by_cases e2 : i.val = L <;> simp [e1, e2, one_apply]
  have h5 := congrArg det h4
  rw [det_mul, h3, one_mul, det_one_sub_mul_comm, h2] at h5
  exact h5.symm
theorem charpolyRev_cyc_kronecker {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (p : ℕ) [NeZero p] (M : Matrix n n R) (w : Matrix m m R) :
    (cyc p (1 ⊗ₖ w) (M ⊗ₖ w)).charpolyRev = expand R p (M ⊗ₖ (w ^ p)).charpolyRev := by
  have h0 : ∀ D E : Matrix (n × m) (n × m) R, (X : R[X]) • (cyc p D E).map C = cyc p ((X : R[X]) • D.map C) ((X : R[X]) • E.map C) := by
    intro D E; ext x y : 1
    simp only [cyc, Matrix.smul_apply, map_apply, of_apply]
    split_ifs <;> simp
  have h1 : ∀ j, (M ⊗ₖ w) * ((1 : Matrix n n R) ⊗ₖ w) ^ j = M ⊗ₖ (w ^ (j + 1)) := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, ih, ← mul_kronecker_mul, mul_one, ← pow_succ]
  have h2 : p - 1 + 1 = p := Nat.sub_add_cancel (NeZero.pos p)
  unfold charpolyRev
  rw [h0, det_cyc, _root_.smul_pow, smul_mul_smul_comm, ← pow_succ', ← Matrix.map_pow, ← Matrix.map_mul, h1, h2, AlgHom.map_det]
  congr 1
  ext x y : 1
  simp [one_apply]
theorem charpolyRev_blockDiagonal_cyclic_kronecker {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (p : ι → ℕ) [∀ i, NeZero (p i)] (M : ∀ i, Matrix (n i) (n i) R) (w : Matrix m m R) :
    (blockDiagonal' (fun i => cyc (p i) 1 (M i)) ⊗ₖ w).charpolyRev = ∏ i, expand R (p i) (M i ⊗ₖ (w ^ p i)).charpolyRev := by
  simp only [← charpolyRev_cyc_kronecker]
  unfold charpolyRev
  rw [← det_bd, ← det_submatrix_equiv_self ((Equiv.sigmaProdDistrib _ _).trans (Equiv.sigmaCongrRight fun i => Equiv.prodAssoc _ _ _)).symm]
  congr 1
  ext ⟨i, a, b, c⟩ ⟨j, a', b', c'⟩ : 1
  by_cases h : i = j
  · subst h
    simp [cyc, one_apply, Equiv.sigmaProdDistrib, Equiv.sigmaCongrRight, and_assoc]
  · simp [blockDiagonal'_apply_ne _ _ _ h, h, one_apply, Equiv.sigmaProdDistrib, Equiv.sigmaCongrRight]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.BlockCyclicCharpoly
