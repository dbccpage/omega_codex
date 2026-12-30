import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwiners.TorusAction

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwinerConvergentIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant GeneralLinearForms.Proofs₂.TateConditionalConvergence

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem uni_one : Uni (1 : GL (Fin n) 𝕜) := by
  intro a b _; simp [one_apply]

theorem ss1_pos (y : 𝕜) : 0 < ss ((1 : 𝕜), y) := by simp only [ss]; simp; positivity

theorem ss_mul_eq_norm_sq_mul (t y : 𝕜) : ss (t, t * y) = ‖t‖ ^ 2 * ss ((1 : 𝕜), y) := by
  simp only [ss, norm_mul, norm_one]; ring

theorem iv_val_eq_of_Am {p q : Fin n} (h : p ≠ q) (v : 𝕜 × 𝕜) (hv : ss v ≠ 0) : (iv p q v.1 v.2).val = of (CompletedBlockMatrix p q v) := by
  rw [blockUnit_eq_completedBlockMatrix h v hv]

theorem mp_fac (t : 𝕜ˣ) (A : ℂ) : mp (t⁻¹ : 𝕜ˣ).val A * mp t.val (A - 1) = ((md t.val : ℝ) : ℂ)⁻¹ := by
  have hm : 0 < md t.val := modulus_unit_pos t.ne_zero
  have e : md (t⁻¹ : 𝕜ˣ).val = (md t.val)⁻¹ := by simp [md]
  unfold mp
  rw [e, Real.log_inv, ← exp_add, ← Complex.ofReal_inv, ← Real.exp_log (inv_pos.2 hm), Real.log_inv, Complex.ofReal_exp]
  congr 1; push_cast; ring

theorem hom {L : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) {p q : Fin n} (hq : p.val + 1 = q.val) (t : 𝕜ˣ) (y : 𝕜) :
    f (iv p q t.val (t.val * y)) = (ch (L.getD p 0 - L.getD q 0) t)⁻¹ * ((md t.val : ℝ) : ℂ)⁻¹ * f (iv p q 1 y) := by
  have h : p ≠ q := by intro e; rw [e] at hq; omega
  have ht : t.val ≠ 0 := t.ne_zero
  have h1 := (ss1_pos y).ne'
  have h2 : ss (t.val, t.val * y) ≠ 0 := by
    rw [ss_mul_eq_norm_sq_mul]; exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 ht)) h1
  have e : iv p q t.val (t.val * y) = 1 * dg (twoPlaceTorusElement p q t⁻¹ t) * iv p q 1 y := by
    apply Units.ext
    rw [one_mul, Units.val_mul, diagonal_pair_val h, iv_val_eq_of_Am h (t.val, t.val * y) h2, iv_val_eq_of_Am h ((1 : 𝕜), y) h1]
    unfold CompletedBlockMatrix
    rw [blk_mul h]
    have s1 : (ss ((1 : 𝕜), y) : 𝕜) ≠ 0 := by exact_mod_cast h1
    have s2 : (ss (t.val, t.val * y) : 𝕜) = star t.val * t.val * (ss ((1 : 𝕜), y) : 𝕜) := by
      rw [ss_mul_eq_norm_sq_mul, RCLike.star_def, RCLike.conj_mul]; push_cast; ring
    have s3 : star t.val ≠ 0 := by simpa using ht
    simp only [s2, Units.val_inv_eq_inv_val, star_mul', star_one]
    congr 2 <;> field_simp <;> ring
  rw [e, apply_torus_mul_of_mem_II hf h _ _ _ _ uni_one]
  congr 1
  have eq : (((n : ℂ) - 1) / 2 - (q.val : ℂ)) = ((n : ℂ) - 1) / 2 - p.val - 1 := by
    rw [← hq]; push_cast; ring
  rw [eq, ← mp_fac t (((n : ℂ) - 1) / 2 - p.val), archimedeanChar_sub, archimedeanChar_inv, mul_inv, inv_inv]
  ring

theorem apply_swap_mul_exp_single {L : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) {p q : Fin n} (hq : p.val + 1 = q.val) (y : 𝕜) :
    f (transpositionMatrix₂ p q * ex (single p q y)) = ch (L.getD p 0) (-1 : 𝕜ˣ) * f (iv p q 1 y) := by
  have hl : p < q := by rw [Fin.lt_def]; omega
  have h : p ≠ q := hl.ne
  have h1 := (ss1_pos y).ne'
  have e : transpositionMatrix₂ p q * ex (single p q y) = up p q h (star y / (ss ((1 : 𝕜), y) : 𝕜)) * dg (twoPlaceTorusElement p q (-1) 1) * iv p q 1 y := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_mul, diagonal_pair_val h, iv_val_eq_of_Am h ((1 : 𝕜), y) h1, swapMatrix_val h, ex_val h]
    show _ = of (blk p q 1 _ 0 1) * _ * _
    unfold CompletedBlockMatrix
    rw [blk_mul h, blk_mul h, blk_mul h]
    have s1 : (ss ((1 : 𝕜), y) : 𝕜) ≠ 0 := by exact_mod_cast h1
    have s2 := sumSq_eq_star_mul_self_add ((1 : 𝕜), y)
    simp only [star_one, mul_one] at s2
    simp only [Units.val_neg, Units.val_one, star_one]
    congr 2
    · field_simp; ring
    · field_simp; rw [s2]; ring
    · ring
    · ring
  rw [e, apply_torus_mul_of_mem_II hf h _ _ _ _ (up_uni hl _)]
  have m1 : ∀ s : ℂ, mp ((-1 : 𝕜ˣ) : 𝕜ˣ).val s = 1 := fun s => by simp [mp, md]
  rw [m1, archimedeanChar_one]
  simp [mp_one]

end GeneralLinearForms.Proofs₂.IntertwinerConvergentIntegral
