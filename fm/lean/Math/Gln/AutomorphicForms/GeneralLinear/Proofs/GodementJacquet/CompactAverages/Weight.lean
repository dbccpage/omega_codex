import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CompactAverages.InverseLastRow

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GindikinKarpelevichIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {K : Type} [NormedField K] {n : ℕ}

theorem mul_up (hm : MatApi K (n + 1)) (κ : GL (Fin (n + 1)) K) (x : GL (Fin n) K) (r : Fin (n + 1)) (c : Fin n) :
    (κ * up n.le_succ x).val r c.castSucc = ∑ b : Fin n, κ.val r b.castSucc * x.val b c := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have h1 : (up n.le_succ x).val (Fin.last n) c.castSucc = 0 := by
    rw [(hm.up n n.le_succ x).2.2.2.2, dif_neg (by simp), if_neg]
    exact (Fin.castSucc_lt_last c).ne'
  rw [h1, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [(hm.up n n.le_succ x).2.2.2.2, dif_pos ⟨by simp, by simp⟩]
  rfl

theorem up_mul_last (hm : MatApi K (n + 1)) (κ : GL (Fin (n + 1)) K) (x : GL (Fin n) K) (j : Fin (n + 1)) :
    (up n.le_succ x * κ).val (Fin.last n) j = κ.val (Fin.last n) j := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
  · rw [(hm.up n n.le_succ x).2.2.2.2, dif_neg (by simp), if_pos rfl, one_mul]
  · intro b _ hb
    rw [(hm.up n n.le_succ x).2.2.2.2, dif_neg (by simp), if_neg (Ne.symm hb), zero_mul]
  · simp

theorem blk_mul (hm : MatApi K (n + 1)) (κ : GL (Fin (n + 1)) K) (y x : GL (Fin n) K)
    (hy : ∀ a c, κ.val a.succ c.castSucc = y.val a c) (a c : Fin n) :
    (κ * up n.le_succ x).val a.succ c.castSucc = (y * x).val a c := by
  rw [mul_up hm, Units.val_mul, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [hy]

theorem bt_succ_eq_mul_norm_det (g : GL (Fin (n + 1)) K) (z : GL (Fin n) K) (h : ∀ a c, g.val a.succ c.castSucc = z.val a c) :
    bt g = bt z * ‖z.val.det‖ := by
  unfold bt
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    unfold mn
    have e : (g.val.submatrix (fun a : Fin i.castSucc => (⟨n + 1 - i.castSucc + a, by omega⟩ : Fin (n + 1))) (Fin.castLE i.castSucc.2.le)) =
        (z.val.submatrix (fun a : Fin i => (⟨n - i + a, by omega⟩ : Fin n)) (Fin.castLE i.2.le)) := by
      ext a b
      rw [submatrix_apply, submatrix_apply, ← h]
      have := i.2
      refine congrArg₂ g.val (Fin.ext ?_) (Fin.ext ?_)
      · simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      · rfl
    exact congrArg Matrix.det e
  · congr 1
    unfold mn
    have e : (g.val.submatrix (fun a : Fin (Fin.last n) => (⟨n + 1 - (Fin.last n) + a, by omega⟩ : Fin (n + 1))) (Fin.castLE (Fin.last n).2.le)) =
        z.val := by
      ext a b
      rw [submatrix_apply, ← h]
      refine congrArg₂ g.val (Fin.ext ?_) (Fin.ext ?_)
      · simp only [Fin.val_last, Fin.val_succ]
        omega
      · rfl
    exact congrArg Matrix.det e

theorem det_unipotent_mul_diagonalUnit (y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y) : (y * dg t).val.det = ∏ a, (t a).val := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_congr rfl fun a _ => by rw [unipotent_mul_diagonal_apply y t hy a a le_rfl, if_pos rfl]
  · intro a c h
    have h' : c < a := h
    rw [unipotent_mul_diagonal_apply y t hy a c h'.le, if_neg h'.ne']

theorem det_diagonalUnit₃ (t : Fin n → Kˣ) : (dg t).val.det = ∏ a, (t a).val := by
  simp [dg]

def DiagonalNormWeight (t : Fin n → Kˣ) : ℝ := ∏ l : Fin n, ‖(t l).val‖ ^ (l.val + 1)

theorem wt_pos (t : Fin n → Kˣ) : 0 < DiagonalNormWeight t :=
  Finset.prod_pos fun l _ => pow_pos (norm_pos_iff.2 (t l).ne_zero) _

theorem zero_lt_torusModulus (t : Fin n → Kˣ) : 0 < dh t :=
  Finset.prod_pos fun l _ => Real.rpow_pos_of_pos (norm_pos_iff.2 (t l).ne_zero) _

theorem weight_mul_torusModulus (t : Fin n → Kˣ) : DiagonalNormWeight t * dh t = ‖(dg t).val.det‖ ^ (((n : ℝ) - 1) / 2) * ‖(dg t).val.det‖ := by
  rw [det_diagonalUnit₃, norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _), DiagonalNormWeight, dh, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hp : 0 < ‖(t l).val‖ := norm_pos_iff.2 (t l).ne_zero
  rw [← Real.rpow_natCast, ← Real.rpow_add hp, ← Real.rpow_add_one hp.ne']
  congr 1
  push_cast
  ring

end GeneralLinearForms.GodementJacquet.GindikinKarpelevichIntegral
