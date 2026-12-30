import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetLines.LinesAsModules
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetLines.NilpotentBlocks


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Vb
open Cu
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {n l : ℕ}
abbrev JetLineIndex (n l : ℕ) := Fin (n + 1) × Fin (l + 1)
section
variable (R : Type) [CommRing R]
def sf (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) R := fun i j => if (i : ℕ) = j + 1 then 1 else 0
def dg1 (l : ℕ) : Matrix (Fin (l + 1)) (Fin (l + 1)) R := diagonal fun i => ((i + 1 : ℕ) : R)
def vb (n l : ℕ) : Matrix (JetLineIndex n l) (JetLineIndex n l) R := (1 : Matrix (Fin (n + 1)) _ R) ⊗ₖ vandermonde fun i : Fin (l + 1) => ((i + 1 : ℕ) : R)
variable {R}
def ev (n : ℕ) (N : Matrix (Fin (l + 1)) (Fin (l + 1)) R) : Matrix (JetLineIndex n l) (JetLineIndex n l) R := fun x y => ((((x.1 : ℕ) : R) • 1 + N) ^ (y.1 : ℕ)) x.2 y.2
def mm (n : ℕ) (N : Matrix (Fin (l + 1)) (Fin (l + 1)) R) : Matrix (JetLineIndex n l) (JetLineIndex n l) R :=
  (diagonal fun x => ((x.1 : ℕ) : R)) + (1 : Matrix (Fin (n + 1)) _ R) ⊗ₖ N
theorem mul_shiftMatrix_castSucc {ι : Type} {m : ℕ} (A : Matrix ι (Fin (m + 1)) R) (x) (j : Fin m) : (A * sf R m) x j.castSucc = A x j.succ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.succ (fun i _ h => by rw [sf, if_neg (show ¬(i : ℕ) = j.castSucc + 1 from fun e => h (Fin.ext e)), mul_zero]) (by simp)]; simp [sf]
theorem lineShift_pow_ne_zero (m k : ℕ) (i j) : (sf R m ^ k) i j ≠ 0 → (i : ℕ) = j + k := by
  induction k generalizing j with
  | zero => intro h; rw [by_contra fun e : i ≠ j => h (one_apply_ne e)]; rfl
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; intro h
    obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have a := ih c (left_ne_zero_of_mul e)
    have b : (c : ℕ) = j + 1 := by_contra fun k => right_ne_zero_of_mul e (if_neg k)
    omega
end
theorem cast_ev (N : Matrix (Fin (l + 1)) (Fin (l + 1)) ℤ) : intCastMatrix₂ K (ev n N) = ev n (intCastMatrix₂ K N) := by
  ext x y
  have := congrFun (congrFun (map_pow (Int.castRingHom K).mapMatrix (((x.1 : ℕ) : ℤ) • 1 + N) y.1) x.2) y.2
  refine this.trans (congrArg (fun a : Matrix _ _ K => (a ^ (y.1 : ℕ)) x.2 y.2) ?_)
  ext i j; by_cases h : i = j <;> simp [intCastMatrix₂, Matrix.one_apply, Matrix.natCast_apply, h]
def tt (n l : ℕ) (e : Bool) : Matrix (JetLineIndex n l) (JetLineIndex n l) ℤ := if e then ev n (dg1 ℤ l) * vb ℤ n l else ev n (sf ℤ l)
theorem cast_lineMatrix_eq_eval : intCastMatrix₂ K (tt n l false) = ev n (sf K l) := (cast_ev _).trans (congrArg _ (by ext i j; simp [intCastMatrix₂, sf]))
theorem cast_tt : intCastMatrix₂ K (tt n l true) = ev n (dg1 K l) * vb K n l := by
  refine (map_mul (Int.castRingHom K).mapMatrix _ _).trans (congrArg₂ _ ((cast_ev _).trans (congrArg _ ?_)) ?_)
  · ext i j; simp [intCastMatrix₂, dg1, diagonal_apply]
  · ext i j; simp [vb, Matrix.one_apply]
theorem ent_mul {ι : Type} [Fintype ι] {A B : Matrix ι ι ℤ} {a b : ℤ} (h : ∀ x y, |A x y| ≤ a) (h' : ∀ x y, |B x y| ≤ b) (x y) :
    |(A * B) x y| ≤ card ι * (a * b) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_).trans_eq (nsmul_eq_mul _ _))
  rw [abs_mul]; exact mul_le_mul (h _ _) (h' _ _) (abs_nonneg _) ((abs_nonneg _).trans (h x c))
theorem ent_ev {N : Matrix (Fin (l + 1)) (Fin (l + 1)) ℤ} {m : ℤ} (h : ∀ x y, |N x y| ≤ l + 1) (hm : n + l + 1 ≤ m) (x y) : |ev n N x y| ≤ m ^ (2 * n) := by
  have m1 : 1 ≤ m := by omega
  have : ∀ k i j, |((((x.1 : ℕ) : ℤ) • 1 + N) ^ k) i j| ≤ m ^ (2 * k) := fun k => by
    induction k with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
    | succ k ih =>
      intro i j
      rw [pow_succ]
      refine (ent_mul ih (b := m) (fun i j => ?_) i j).trans ?_
      · have := h i j; have := x.1.2
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]; refine (abs_add_le _ _).trans ?_
        split_ifs <;> simp <;> omega
      · rw [mul_add, pow_add, Fintype.card_fin, mul_left_comm, mul_one, sq]; gcongr; push_cast; omega
  exact (this _ _ _).trans (pow_le_pow_right₀ m1 (by have := y.1.2; omega))
theorem ent_tt {m : ℤ} (hm : n + l + 1 ≤ m) (e x y) : |tt n l e x y| ≤ m ^ (2 * n + l + 2) := by
  have m1 : 1 ≤ m := by omega
  cases e
  · exact (ent_ev (fun i j => by rw [sf]; split_ifs <;> simp; omega) hm x y).trans (pow_le_pow_right₀ m1 (by omega))
  refine (ent_mul (ent_ev (fun i j => ?_) hm) (b := m ^ l) (fun i j => ?_) x y).trans ?_
  · have := i.2; rw [dg1, diagonal_apply]; split_ifs
    · rw [Nat.abs_cast]; omega
    · simp; omega
  · have := i.2.2; have := j.2.2
    rw [vb, kroneckerMap_apply, Matrix.one_apply, vandermonde_apply]; split_ifs
    · rw [one_mul, abs_pow, Nat.abs_cast]; exact (pow_le_pow_left₀ (by omega) (by omega) _).trans (pow_le_pow_right₀ m1 (by omega))
    · simp; positivity
  · rw [pow_add, pow_add, card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, sq]; push_cast; gcongr <;> omega
theorem rank_cols {ι κ B : Type} [Fintype ι] [Fintype κ] [Fintype B] (A : Matrix ι κ K) (f : B ↪ κ) (h : ∀ x, ∀ y ∉ Set.range f, A x y = 0) :
    A.rank ≤ card B := by
  have : A = A.submatrix id f * (1 : Matrix κ κ K).submatrix f id := by
    ext x y; rw [Matrix.mul_apply]
    by_cases k : y ∈ Set.range f
    · obtain ⟨b, rfl⟩ := k; simp [Matrix.one_apply]
    · rw [h x y k, Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _ (one_apply_ne fun e => k ⟨b, e⟩)]
  rw [this]; exact (rank_mul_le_left _ _).trans (rank_le_card_width _)
theorem rank_add_le {ι κ : Type} [Fintype ι] [Fintype κ] (A B : Matrix ι κ K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank; rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
theorem rk_ev (N : Matrix (Fin (l + 1)) (Fin (l + 1)) K) : (ev n N * sf K n ⊗ₖ (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) K) - mm n N * ev n N).rank ≤ l + 1 := by
  refine (rank_cols _ ⟨fun b => (Fin.last n, b), fun _ _ e => congrArg Prod.snd e⟩ fun x ⟨m, b⟩ k => sub_eq_zero.2 ?_).trans_eq (Fintype.card_fin _)
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (show m ≠ Fin.last n from fun e => k ⟨b, Prod.ext e.symm rfl⟩)
  refine Eq.trans ?_ ((mul_shiftMatrix_castSucc (.of fun x m => ev n N x (m, b)) x j).trans ?_)
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  · rw [of_apply, ev, Fin.val_succ, pow_succ', add_mul, mm, add_mul, Matrix.add_apply, Matrix.add_apply, diagonal_mul, smul_mul_assoc, one_mul]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ev]
theorem rank_intertwining_defect_le : (vb K n l * mm n (sf K l) - mm n (dg1 K l) * vb K n l).rank ≤ n + 1 := by
  refine (rank_cols _ ⟨fun a => (a, Fin.last l), fun _ _ e => congrArg Prod.fst e⟩ fun x ⟨m, b⟩ k => sub_eq_zero.2 ?_).trans_eq (Fintype.card_fin _)
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (show b ≠ Fin.last l from fun e => k ⟨m, Prod.ext rfl e.symm⟩)
  rw [mm, mm, mul_add, add_mul, vb, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.add_apply, Matrix.add_apply, mul_diagonal, diagonal_mul]
  simp only [kroneckerMap_apply, mul_shiftMatrix_castSucc, dg1, diagonal_mul, vandermonde_apply, Matrix.mul_one, Matrix.one_apply, Fin.val_succ, Fin.val_castSucc]
  split_ifs with e
  · rw [e]; ring
  · ring
theorem mulMatrix_diag_eq_diagonal : mm n (dg1 K l) = diagonal fun x => (((x.1 + (x.2 + 1) : ℕ) : ℤ) : K) := by
  rw [mm, dg1, ← diagonal_one, diagonal_kronecker_diagonal, diagonal_add]; simp
theorem nilpotentBlock_shiftMatrix : IsPointPlusNilpotent (l + 1) (fun x : JetLineIndex n l => (x.1 : ℕ)) (mm n (sf K l)) := by
  refine ⟨fun x y h => ?_, ?_⟩
  · beta_reduce; rw [by_contra fun e : x.1 ≠ y.1 => h (by rw [mm, Matrix.add_apply, diagonal_apply_ne _ fun k => e (congrArg _ k)]; simp [one_apply_ne e])]
  · have : ∀ k : ℕ, ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) ⊗ₖ sf K l : Matrix (JetLineIndex n l) (JetLineIndex n l) K) ^ k = 1 ⊗ₖ (sf K l ^ k) := fun k => by
      induction k with
      | zero => rw [pow_zero, pow_zero, one_kronecker_one]
      | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, Matrix.mul_one, pow_succ]
    simp only [mm, Int.cast_natCast, add_sub_cancel_left, this]
    rw [show sf K l ^ (l + 1) = 0 from Matrix.ext fun i j => by_contra fun h => by have := lineShift_pow_ne_zero _ _ _ _ h; omega, kronecker_zero]
def th (K : Type) [Field K] (n l : ℕ) := intCastMatrix₂ K (tt n l false) * (intCastMatrix₂ K (tt n l true))⁻¹
variable (hK : ∀ c : ℕ, 0 < c → c ≤ n + l → (c : K) ≠ 0)
include hK
theorem ev_unit (N : Matrix (Fin (l + 1)) (Fin (l + 1)) K) : IsUnit (ev n N) := by
  convert evN_unit (ν := n) (fun c a b => hK c a (by omega)) 0 N using 1
  ext x y; simp [ev, evN]
theorem isUnit_jetLineMatrix : IsUnit (vb K n l) := by
  rw [isUnit_iff_isUnit_det, vb, det_kronecker, det_one, one_pow, one_mul, det_vandermonde]
  refine (IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j h => ?_)).pow _
  simpa using sub_ne (ν := l) (fun c a b => hK c a (by omega)) (Finset.mem_Ioi.1 h)
theorem tt_unit (e) : IsUnit (intCastMatrix₂ K (tt n l e)) := by
  cases e
  · rw [cast_lineMatrix_eq_eval]; exact ev_unit hK _
  · rw [cast_tt]; exact (ev_unit hK _).mul (isUnit_jetLineMatrix hK)
theorem th_unit : IsUnit (th K n l) := (tt_unit hK _).mul (isUnit_nonsing_inv_iff.2 (tt_unit hK _))
theorem rk_th : (th K n l * mm n (dg1 K l) - mm n (sf K l) * th K n l).rank ≤ 2 * (l + 1) := by
  have u := (isUnit_iff_isUnit_det _).1 (tt_unit hK true)
  have a := mul_nonsing_inv _ u
  have b := nonsing_inv_mul _ u
  have c : vb K n l * sf K n ⊗ₖ (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) K) = sf K n ⊗ₖ (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) K) * vb K n l := by
    rw [vb, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  have r := rk_ev (n := n) (sf K l)
  have r' := rk_ev (n := n) (dg1 K l)
  rw [th, cast_lineMatrix_eq_eval]
  generalize (intCastMatrix₂ K (tt n l true))⁻¹ = Y at *
  rw [cast_tt] at a b
  generalize sf K n ⊗ₖ (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) K) = S, ev n (sf K l) = E, ev n (dg1 K l) = E', vb K n l = V, mm n (dg1 K l) = M',
    mm n (sf K l) = M at *
  have : E * Y * M' - M * (E * Y) = (E * S - M * E) * Y + -(E * Y) * (E' * S - M' * E') * (V * Y) := by
    have d : E * (Y * (E' * (S * (V * Y)))) = E * (S * Y) := by rw [← mul_assoc S, ← c, mul_assoc V, ← mul_assoc E', ← mul_assoc Y, b, one_mul]
    rw [mul_assoc] at a
    simp only [mul_sub, sub_mul, neg_mul, mul_assoc, d, a, mul_one]; abel
  rw [this]
  have k₁ := rank_mul_le_left (E * S - M * E) Y
  have k₂ := (rank_mul_le_left _ (V * Y)).trans (rank_mul_le_right (-(E * Y)) (E' * S - M' * E'))
  exact (rank_add_le _ _).trans (by omega)
variable {z : ℤ → W.M.F} {ν : ℕ} {ε R η : ℝ}
theorem jet₁ (h : Cv1 z ν (l + 1) ε R) (k : 2 * ν ≤ η * (n + 1)) :
    DD (th K n l) (fun x => z (x.1 + (x.2 + 1) : ℕ)) (fun x => z (x.1 : ℕ)) ≤ ε + R * √η := by
  refine h _ _ _ _ _ _ _ η (nilpotentBlock_diagonal l.succ_ne_zero _) nilpotentBlock_shiftMatrix (bij_unit (th_unit hK)) ?_
  rw [← mulMatrix_diag_eq_diagonal, card_prod, Fintype.card_fin, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (rk_th hK)) ν.cast_nonneg).trans ?_
  push_cast; nlinarith [l.cast_nonneg (α := ℝ)]
theorem jet₂ (h : Cv1 z ν 1 ε R) (ln : l ≤ n) (k : 3 * ν ≤ η * (l + 1)) :
    DD (vb K n l * th K n l) (fun x => z (x.1 + (x.2 + 1) : ℕ)) (fun x => z (x.1 + (x.2 + 1) : ℕ)) ≤ ε + R * √η := by
  refine h _ _ _ _ _ _ _ η (nilpotentBlock_diagonal one_ne_zero _) (nilpotentBlock_diagonal one_ne_zero _) (bij_unit ((isUnit_jetLineMatrix hK).mul (th_unit hK))) ?_
  rw [← mulMatrix_diag_eq_diagonal, card_prod, Fintype.card_fin, Fintype.card_fin, show vb K n l * th K n l * mm n (dg1 K l) - mm n (dg1 K l) * (vb K n l * th K n l) =
    vb K n l * (th K n l * mm n (dg1 K l) - mm n (sf K l) * th K n l) + (vb K n l * mm n (sf K l) - mm n (dg1 K l) * vb K n l) * th K n l by
    simp only [mul_sub, sub_mul, mul_assoc]; abel]
  have r := (rank_add_le _ _).trans (add_le_add ((rank_mul_le_right (vb K n l) _).trans (rk_th hK)) ((rank_mul_le_left _ (th K n l)).trans rank_intertwining_defect_le))
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (r.trans (show _ ≤ 3 * (n + 1) by omega))) ν.cast_nonneg).trans ?_
  push_cast; nlinarith [n.cast_nonneg (α := ℝ)]
end Vb

end JetModuleSystems.U
