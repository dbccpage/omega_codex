import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanLocal
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwiners.Homogeneity

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SimpleRootFunctionalProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.SphericalVectors GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral GeneralLinearForms.Proofs₂.IntertwinerConvergentIntegral

variable {n : ℕ}

theorem det_uni (y : GL (Fin n) ℝ) (h : Uni y) : y.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun a b hab => by rw [h a b (le_of_lt hab)]; exact if_neg (ne_of_gt hab))]
  exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, if_pos rfl]

theorem blk_tr {p q : Fin n} (h : p ≠ q) (α β γ δ : ℝ) :
    (of (blk p q α β γ δ) : Matrix (Fin n) (Fin n) ℝ)ᵀ = of (blk p q α γ β δ) := by
  ext a b
  simp only [transpose_apply, of_apply, blk]
  by_cases ha : a = p <;> by_cases hb : b = p <;> by_cases ha' : a = q <;> by_cases hb' : b = q <;>
    simp_all [eq_comm]

theorem det_up {p q : Fin n} (h : p < q) (β : ℝ) : (of (blk p q 1 β 0 1) : Matrix (Fin n) (Fin n) ℝ).det = 1 :=
  det_uni (up p q h.ne β) (up_uni h β)

theorem det_lo {p q : Fin n} (h : p < q) (β : ℝ) : (of (blk p q 1 0 β 1) : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  rw [← blk_tr h.ne, det_transpose, det_up h]

theorem det_rot {p q : Fin n} (h : p < q) (c s : ℝ) (hs : s ≠ 0) (h1 : c ^ 2 + s ^ 2 = 1) :
    (of (blk p q c (-s) s c) : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (c - 1) / s := ⟨_, rfl⟩
  have has : a * s = c - 1 := by rw [ha]; field_simp
  have ha2 : a * (c + 1) = -s := by rw [ha]; field_simp; linear_combination h1
  have e : (of (blk p q c (-s) s c) : Matrix (Fin n) (Fin n) ℝ) =
      of (blk p q 1 a 0 1) * of (blk p q 1 0 s 1) * of (blk p q 1 a 0 1) := by
    rw [blk_mul h.ne, blk_mul h.ne]
    congr 2 <;> first | ring1 | linear_combination -has | linear_combination -ha2 - a * has
  rw [e, det_mul, det_mul, det_up h, det_lo h]; norm_num

theorem rotation_mul_conjTranspose {p q : Fin n} (h : p ≠ q) (c s : ℝ) (h1 : c ^ 2 + s ^ 2 = 1) :
    (of (blk p q c (-s) s c) : Matrix (Fin n) (Fin n) ℝ) * (of (blk p q c (-s) s c) : Matrix (Fin n) (Fin n) ℝ)ᴴ = 1 := by
  rw [conjTranspose_eq_transpose_of_trivial, blk_tr h, blk_mul h, ← blk_one p q]
  congr 2 <;> first | ring1 | linear_combination h1

theorem iv_val_eq_rotation_block {p q : Fin n} (h : p ≠ q) (t y : ℝ) (h1 : t ^ 2 * (1 + y ^ 2) = 1) :
    (iv p q t (t * y)).val = of (blk p q (t * y) (-t) t (t * y)) := by
  have hss : ss (t, t * y) = 1 := by
    simp only [ss, Real.norm_eq_abs, sq_abs]; linear_combination h1
  have := iv_val_eq_of_Am h (t, t * y) (by rw [hss]; exact one_ne_zero)
  rw [this]; simp [CompletedBlockMatrix, hss]

theorem fix {p q : Fin n} (h : p < q) (t y : ℝ) (ht : t ≠ 0) (h1 : t ^ 2 * (1 + y ^ 2) = 1) (f : GL (Fin n) ℝ → ℂ)
    (hf : FxK (MonoidHom.id _) f) : f (iv p q t (t * y)) = f 1 := by
  have h2 : (t * y) ^ 2 + t ^ 2 = 1 := by linear_combination h1
  have := hf (iv p q t (t * y)) (by unfold IsUnitaryGL; rw [iv_val_eq_rotation_block h.ne t y h1]; exact rotation_mul_conjTranspose h.ne _ _ h2)
    (fun _ => by rw [iv_val_eq_rotation_block h.ne t y h1]; exact det_rot h _ _ ht h2) 1
  simpa using this

end GeneralLinearForms.Proofs₂.SimpleRootFunctionalProof
