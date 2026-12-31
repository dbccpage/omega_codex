import Gln.AutomorphicForms.GeneralLinear.SymmetricFunctions.Statement

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions

section
variable {R : Type} [CommRing R] {n : ℕ}
theorem tri_mul {A B : Matrix (Fin n) (Fin n) R} (h : A.BlockTriangular id) (h' : B.BlockTriangular id) (a) :
    (A * B) a a = A a a * B a a := Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun c _ e =>
  e.lt_or_gt.elim (fun d => mul_eq_zero_of_left (h d) _) fun d => mul_eq_zero_of_right _ (h' d)
theorem uni_iff {y : GL (Fin n) R} : Uni y ↔ y.val.BlockTriangular id ∧ ∀ a, y.val a a = 1 :=
  ⟨fun h => ⟨fun a b d => (h a b d.le).trans (if_neg d.ne'), fun a => (h a a le_rfl).trans (if_pos rfl)⟩, fun h a b d => by
    split_ifs with e
    exacts [e ▸ h.2 a, h.1 (d.lt_of_ne' e)]⟩
theorem uni_mul {y z : GL (Fin n) R} (h : Uni y) (h' : Uni z) : Uni (y * z) := by
  rw [uni_iff] at *
  exact ⟨h.1.mul h'.1, fun a => by rw [Units.val_mul, tri_mul h.1 h'.1, h.2, h'.2, one_mul]⟩
theorem uni_inv {y : GL (Fin n) R} (h : Uni y) : Uni y⁻¹ := by
  rw [uni_iff] at *
  have := y.invertible
  have t : (y⁻¹).val.BlockTriangular id := coe_units_inv y ▸ blockTriangular_inv_of_blockTriangular h.1
  exact ⟨t, fun a => by simpa [h.2, -coe_units_inv] using (tri_mul t h.1 a).symm⟩
def un (N : Matrix (Fin n) (Fin n) R) (h : N * N = 0) : GL (Fin n) R :=
  ⟨1 + N, 1 - N, by simp [add_mul, mul_sub, h], by simp [mul_add, sub_mul, h]⟩
theorem diagonalGL_map_mul (s t : Fin n → Rˣ) : dg (s * t) = dg s * dg t := Units.ext (by simp [dg])
theorem diagonal_inv_mul_mul_diagonal_apply (s t : Fin n → Rˣ) (y : GL (Fin n) R) (a b) : ((dg s)⁻¹ * y * dg t).val a b = ((s a)⁻¹ * t b : Rˣ) * y.val a b := by
  show (diagonal _ * y.val * diagonal _ : Matrix _ _ R) a b = _
  rw [mul_diagonal, diagonal_mul, Units.val_mul, mul_right_comm]
end
variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
theorem mem_integralGL_iff₅ {g : GL (Fin n) (v.adicCompletion k)} : g ∈ KO v n ↔ ∀ a b, Valued.v (g.val a b) ≤ 1 ∧ Valued.v (g.inv a b) ≤ 1 :=
  ⟨by rintro ⟨h, rfl⟩ a b; exact ⟨(h.val a b).2, (h.inv a b).2⟩, fun h =>
    have i := Matrix.map_injective (m := Fin n) (n := Fin n) (v.adicCompletionIntegers k).subtype_injective
    ⟨⟨of fun a b => ⟨_, (h a b).1⟩, of fun a b => ⟨_, (h a b).2⟩, i (Matrix.map_mul.trans (g.val_inv.trans (by simp))),
      i (Matrix.map_mul.trans (g.inv_val.trans (by simp)))⟩, rfl⟩⟩
theorem unipotent_mem_integralGL {N : Matrix (Fin n) (Fin n) (v.adicCompletion k)} (h) (i : ∀ a b, Valued.v (N a b) ≤ 1) : un N h ∈ KO v n :=
  mem_integralGL_iff₅.2 fun a b =>
    have : Valued.v ((1 : Matrix _ _ (v.adicCompletion k)) a b) ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
    ⟨Valuation.map_add_le _ this (i a b), Valuation.map_sub_le _ this (i a b)⟩
theorem exists_integral_column_operation (h : GL (Fin n) (v.adicCompletion k)) (j) (d : Fin n → v.adicCompletion k) (d0 : d j = 0) (i : ∀ b, Valued.v (d b) ≤ 1) :
    ∃ x ∈ KO v n, ∀ a b, (h * x).val a b = h.val a b + h.val a j * d b :=
  ⟨un (vecMulVec (Pi.single j 1) d) (by simp [vecMulVec_mul_vecMulVec, d0]), unipotent_mem_integralGL _ fun a b => by
    by_cases e : a = j <;> simp [vecMulVec_apply, e, i], fun a b => by simp [un, mul_add, mul_vecMulVec, vecMulVec_apply]⟩
theorem v_zpow {ϖ : (v.adicCompletion k)ˣ} (h : Unif v ϖ) (l : ℤ) : Valued.v (ϖ ^ l).val = WithZero.exp (-l) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, h, ← WithZero.exp_zsmul]; simp

theorem main : LocalIwasawaDecomposition₃ := by
  intro k _ _ v n ϖ hϖ g
  have ex : ∀ p ≤ n, ∃ x ∈ KO v n, ∀ a b : Fin n, p ≤ a.val → b < a → (g * x).val a b = 0 := fun p hp => by
    induction hp using Nat.decreasingInduction with
    | self => exact ⟨1, one_mem _, fun a _ c => absurd a.2 c.not_gt⟩
    | of_succ p hp ih =>
      obtain ⟨x, x1, x2⟩ := ih
      let P : Fin n := ⟨p, hp⟩
      obtain ⟨j, j1, j2⟩ := Finset.exists_max_image (Finset.Iic P) (fun b => Valued.v ((g * x).val P b)) Finset.nonempty_Iic
      simp only [Finset.mem_Iic] at j1 j2
      obtain ⟨y, y1, y2, y3⟩ : ∃ y ∈ KO v n, (∀ a b : Fin n, p + 1 ≤ a.val → b < a → (g * y).val a b = 0) ∧
          ∀ b < P, Valued.v ((g * y).val P b) ≤ Valued.v ((g * y).val P P) := by
        rcases (j2 P le_rfl).eq_or_lt with e | e
        · exact ⟨x, x1, x2, fun b c => e ▸ j2 b c.le⟩
        obtain ⟨y, y1, y2⟩ := exists_integral_column_operation (g * x) j (Pi.single P 1) (Pi.single_eq_of_ne (fun c : j = P => e.ne (c ▸ rfl)) _) fun b => by
          rw [Pi.single_apply]; split_ifs <;> simp
        refine ⟨x * y, mul_mem x1 y1, fun a b c d => ?_, fun b c => ?_⟩ <;> rw [← mul_assoc, y2]
        · rw [x2 a b c d, x2 a j c (j1.trans_lt c), zero_mul, add_zero]
        · rw [y2, Pi.single_eq_of_ne c.ne, Pi.single_eq_same, mul_zero, add_zero, mul_one, Valuation.map_add_eq_of_lt_right _ e]
          exact j2 b c.le
      obtain ⟨z, z1, z2⟩ := exists_integral_column_operation (g * y) P (fun b => if b < P then -((g * y).val P b / (g * y).val P P) else 0) (by simp) fun b => by
        split_ifs with c
        exacts [by rw [Valuation.map_neg, map_div₀]; exact div_le_one_of_le₀ (y3 b c) zero_le', by simp]
      refine ⟨y * z, mul_mem y1 z1, fun a b c d => ?_⟩
      rw [← mul_assoc, z2]
      rcases (show P ≤ a from c).eq_or_lt with rfl | e
      · by_cases f : (g * y).val P P = 0
        · simpa [-Units.val_mul, f] using y3 b d
        · rw [if_pos d, mul_neg, mul_div_cancel₀ _ f, add_neg_cancel]
      · rw [y2 a b e d, y2 a P e e, zero_mul, add_zero]
  obtain ⟨x, x1, x2⟩ := ex 0 n.zero_le
  have t : (g * x).val.BlockTriangular id := fun a b c => x2 a b (Nat.zero_le _) c
  have d0 := fun a => Finset.prod_ne_zero_iff.1 (det_of_upperTriangular t ▸ (g * x).det_ne_zero) a (Finset.mem_univ a)
  let s := fun a => Units.mk0 _ (d0 a)
  let l := fun a => -WithZero.log (Valued.v (s a).val)
  have le : ∀ {l l' : Fin n → ℤ} {y y' x x'}, Uni y → Uni y' → x ∈ KO v n → x' ∈ KO v n →
      y * dg (fun j => ϖ ^ l j) * x = y' * dg (fun j => ϖ ^ l' j) * x' → l' ≤ l := fun {l l' y y' x x'} a b c d e j => by
    have := (mem_integralGL_iff₅.1 (mul_mem d (inv_mem c)) j j).1
    rw [show x' * x⁻¹ = (dg fun j => ϖ ^ l' j)⁻¹ * (y'⁻¹ * y) * dg fun j => ϖ ^ l j by
      rw [mul_assoc, mul_assoc, eq_mul_inv_of_mul_eq e]; group, diagonal_inv_mul_mul_diagonal_apply, (uni_iff.1 (uni_mul (uni_inv b) a)).2, mul_one,
      ← _root_.zpow_neg, ← _root_.zpow_add, v_zpow hϖ, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    show l' j ≤ l j
    omega
  refine existsUnique_of_exists_of_unique ⟨l, g * x * dg s⁻¹, dg (fun j => ϖ ^ (-l j) * s j) * x⁻¹, uni_iff.2
    ⟨t.mul (blockTriangular_diagonal _), fun a => (mul_diagonal _ _ _ _).trans (s a).mul_inv⟩,
    mul_mem (mem_integralGL_iff₅.2 fun a b => ?_) (inv_mem x1), ?_⟩ fun _ _ ⟨_, _, a, b, c⟩ ⟨_, _, d, e, f⟩ =>
      (le d a e b (f.symm.trans c)).antisymm (le a d b e (c.symm.trans f))
  · have : Valued.v (ϖ ^ (-l a) * s a).val = 1 := by
      rw [Units.val_mul, map_mul, v_zpow hϖ, neg_neg, WithZero.exp_neg, WithZero.exp_log (by simp), inv_mul_cancel₀ (by simp)]
    simp only [dg, diagonal_apply, Units.val_inv_eq_inv_val]
    split_ifs <;> simp only [map_inv₀, this, inv_one, le_refl, map_zero, zero_le', and_self]
  · rw [← mul_assoc, mul_assoc (g * x), mul_assoc (g * x), ← diagonalGL_map_mul, ← diagonalGL_map_mul, show dg _ = 1 from Units.ext (by simp [dg]),
      mul_one, mul_inv_cancel_right]

end GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition
