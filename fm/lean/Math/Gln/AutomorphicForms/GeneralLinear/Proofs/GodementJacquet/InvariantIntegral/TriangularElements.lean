import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HarishChandraFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelIntegration.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.IntegrationOnMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelZetaIntegral.TriangularDiagonal
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicZetaIntegral.Majorant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TriangularInvariantIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.BorelIntegrationFormula GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration

theorem per (x : ℝ) (hx : 0 < x) (n i : ℕ) :
    x ^ i * (x⁻¹) ^ n * (x ^ (((n : ℝ) - 1) / 2 - i)) ^ 2 = (x ^ (i + 1))⁻¹ := by
  rw [← Real.rpow_natCast x i, ← Real.rpow_natCast (x⁻¹) n, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
    ← Real.rpow_natCast (x ^ _) 2, ← Real.rpow_mul hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx,
    ← Real.rpow_natCast x (i + 1), ← Real.rpow_neg hx.le]
  congr 1; push_cast; ring

theorem prod_tri_snd {n : ℕ} {M : Type} [CommMonoid M] (g : Fin n → M) :
    ∏ q : Tri n, g q.1.2 = ∏ a : Fin n, g a ^ (a.val + 1) := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun x : Fin n × Fin n => x.1 ≤ x.2) (by simp) (fun x => g x.2),
    Finset.prod_filter, Fintype.prod_prod_type, Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hI : (Finset.univ.filter fun c : Fin n => c ≤ a) = Finset.Iic a := by ext; simp
  rw [← Fin.card_Iic, ← hI, ← Finset.prod_const, Finset.prod_filter]

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

def bb (b : Tri n → K) : GL (Fin n) K := r (Tm b)
def W (b : Tri n → K) : ℝ≥0∞ := ENNReal.ofReal (∏ i : Fin n, ‖b (dgT i)‖ ^ (i.val + 1))⁻¹

theorem bb_val_eq_tri (b : Tri n → K) (hb : ∀ i, b (dgT i) ≠ 0) : (bb b).val = tri b :=
  of.symm.injective (e_r (x := Tm b) (BorelZetaIntegralFormula.tri_unit b hb))

theorem exists_uni_bb_eq_mul_dg (b : Tri n → K) (hb : ∀ i, b (dgT i) ≠ 0) :
    ∃ y : GL (Fin n) K, Uni y ∧ bb b = y * dg (BorelZetaIntegralFormula.tu b hb) := by
  obtain ⟨y, hy, h⟩ := BorelZetaIntegralFormula.tri_dec b hb
  exact ⟨y, hy, Units.ext (by rw [bb_val_eq_tri b hb, h])⟩

theorem apply_bb_mul_eq_ofReal_dh_sq_mul {F : GL (Fin n) K → ℝ≥0∞}
    (hF : ∀ (y : GL (Fin n) K) (t : Fin n → Kˣ) (g : GL (Fin n) K), Uni y → F (y * dg t * g) = ENNReal.ofReal (dh t ^ 2) * F g)
    (b : Tri n → K) (hb : ∀ i, b (dgT i) ≠ 0) (g : GL (Fin n) K) :
    F (bb b * g) = ENNReal.ofReal (dh (BorelZetaIntegralFormula.tu b hb) ^ 2) * F g := by
  obtain ⟨y, hy, h⟩ := exists_uni_bb_eq_mul_dg b hb
  rw [h, hF y _ g hy]

theorem w_eq (b : Tri n → K) (hb : ∀ i, b (dgT i) ≠ 0) :
    BorelIntegrationFormula.BorelDiagonalWeight b * δ (Tm b) * ENNReal.ofReal (dh (BorelZetaIntegralFormula.tu b hb) ^ 2) = W b := by
  unfold BorelIntegrationFormula.BorelDiagonalWeight δ W
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hd : (of (Tm b)).det = ∏ i, b (dgT i) := BorelZetaIntegralFormula.tri_det b
  rw [hd, norm_prod, ← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  unfold dh
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => per _ (norm_pos_iff.2 (hb i)) n i.val

theorem p_diag (p : GL (Fin n) K) (h : IsUpperTriangularMatrix₂ p.val) (i : Fin n) : p.val i i ≠ 0 :=
  right_ne_zero_of_mul_eq_one (inv_diag p h i)

theorem trG_one_apply_dgT (p : GL (Fin n) K) (h : IsUpperTriangularMatrix₂ p.val) (b : Tri n → K) (i : Fin n) :
    trG (1 : Matrix (Fin n) (Fin n) K) p.val b (dgT i) = b (dgT i) * p.val i i := by
  rw [trG_apply_dgT isUpperTriangularMatrix_one h, one_apply_eq, one_mul]

theorem bb_trG_eq_mul (p : GL (Fin n) K) (h : IsUpperTriangularMatrix₂ p.val) (b : Tri n → K) (hb : ∀ i, b (dgT i) ≠ 0) :
    bb (trG (1 : Matrix (Fin n) (Fin n) K) p.val b) = bb b * p := by
  refine Units.ext ?_
  rw [bb_val_eq_tri _ (fun i => by rw [trG_one_apply_dgT p h]; exact mul_ne_zero (hb i) (p_diag p h i)), tri_trG_eq_mul_tri_mul isUpperTriangularMatrix_one h, Matrix.one_mul]
  show _ = (bb b).val * p.val
  rw [bb_val_eq_tri b hb]

theorem weight_trG_one_eq_inv_norm_det_mul (p : GL (Fin n) K) (h : IsUpperTriangularMatrix₂ p.val) (b : Tri n → K) :
    W (trG (1 : Matrix (Fin n) (Fin n) K) p.val b) =
      ENNReal.ofReal ‖(LinearMap.toMatrix' (trG (1 : Matrix (Fin n) (Fin n) K) p.val)).det‖⁻¹ * W b := by
  unfold W
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [det_toMatrix_trG_eq_prod isUpperTriangularMatrix_one h, ← mul_inv]
  congr 1
  simp only [one_apply_eq, one_mul, trG_one_apply_dgT p h, norm_mul, mul_pow, Finset.prod_mul_distrib, norm_prod]
  rw [prod_tri_snd (fun c => ‖p.val c c‖), mul_comm]

theorem W_ne (b : Tri n → K) (hb : ∀ i, b (dgT i) ≠ 0) : W b ≠ 0 :=
  (ENNReal.ofReal_pos.2 (inv_pos.2 (Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.2 (hb i)) _))).ne'
end

end GeneralLinearForms.GodementJacquet.TriangularInvariantIntegral
