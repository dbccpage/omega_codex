import Gln.Functoriality.SmallRank.RealGroups.Symplectic.KostantConvexity
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.HarishChandraXiBounds
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.DirichletApproximation
open Matrix Finset MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {n : ℕ}
def lowerRowsUpTo (j : Fin n) (g : Sp n ℝ) : Matrix {i : Fin n // i ≤ j} (Fin n ⊕ Fin n) ℝ :=
  g.val.submatrix (fun i => .inr i.1) id
def gram (j : Fin n) (g : Sp n ℝ) : ℝ := (lowerRowsUpTo j g * (lowerRowsUpTo j g)ᵀ).det
theorem dhalf_eq (g : Sp n ℝ) : dhalf g = ∏ j, gram j g ^ (-1 / 2 : ℝ) := rfl
theorem lowerRowsUpTo_mul (j : Fin n) (g h : Sp n ℝ) : lowerRowsUpTo j (g * h) = lowerRowsUpTo j g * h.val := rfl
theorem gram_pos (j : Fin n) (g : Sp n ℝ) : 0 < gram j g := by
  refine (CellEstimates.posDef_of_minor (B := (g⁻¹).val.submatrix id fun i : {i : Fin n // i ≤ j} => .inr i.1) ?_).det_pos
  rw [lowerRowsUpTo, ← submatrix_mul _ _ _ _ _ Function.bijective_id, ← Submonoid.coe_mul, mul_inv_cancel,
    OneMemClass.coe_one, submatrix_one _ (fun a b h => Subtype.ext (Sum.inr_injective h))]
  simp
theorem gram_K (j : Fin n) (g : Sp n ℝ) {k} (hk : k ∈ Kre n) : gram j (g * k) = gram j g := by
  rw [gram, lowerRowsUpTo_mul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k.val, mem_Kre.1 hk, Matrix.one_mul, gram]
theorem dhalf_cont : Continuous (dhalf (n := n)) := by
  rw [funext dhalf_eq]
  refine continuous_finsetProd _ fun j _ => Continuous.rpow_const ?_ fun g => Or.inl (gram_pos j g).ne'
  have : Continuous (lowerRowsUpTo j) := continuous_matrix fun a b => continuous_symplectic_entry _ _
  exact (this.matrix_mul this.matrix_transpose).matrix_det
theorem pow_mul_gram_le_gram_mul_diagonal (j : Fin n) (g : Sp n ℝ) (H : Fin n → ℝ) {m : ℝ} (m0 : 0 ≤ m) (h : ∀ a, m ≤ Real.exp (wtL H a)) :
    (m * m) ^ Fintype.card {i : Fin n // i ≤ j} * gram j g ≤ gram j (g * dgR H) := by
  have a := cauchy_binet (lowerRowsUpTo j g) (lowerRowsUpTo j g)ᵀ
  have b := cauchy_binet (lowerRowsUpTo j (g * dgR H)) (lowerRowsUpTo j (g * dgR H))ᵀ
  have p : (0 : ℝ) < Fintype.card (Equiv.Perm {i : Fin n // i ≤ j}) := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ p
  rw [mul_left_comm, gram, gram, a, b, mul_sum]
  refine sum_le_sum fun f _ => ?_
  have e : ∀ g, ((lowerRowsUpTo j g)ᵀ.submatrix f id).det = ((lowerRowsUpTo j g).submatrix id f).det := fun g =>
    det_transpose ((lowerRowsUpTo j g).submatrix id f)
  have e1 : ((lowerRowsUpTo j (g * dgR H)).submatrix id f).det =
      (∏ i, Real.exp (wtL H (f i))) * ((lowerRowsUpTo j g).submatrix id f).det := by
    rw [← det_mul_row, lowerRowsUpTo_mul, realDiagonalSp_val]; congr 1; ext i k; simp [mul_comm]
  have e2 : m ^ Fintype.card {i : Fin n // i ≤ j} ≤ ∏ i, Real.exp (wtL H (f i)) := by
    rw [← card_univ, ← prod_const]; exact prod_le_prod₀ (fun _ _ => m0) fun i _ => h _
  rw [e, e, e1, mul_pow, mul_mul_mul_comm (∏ i, _)]
  exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (pow_nonneg m0 _) e2) (mul_self_nonneg _)
theorem dhalf_cmp {Ω : Set (Sp n ℝ)} (hΩ : IsCompact Ω) : ∃ C : ℝ, ∀ g, ∀ y ∈ Ω, dhalf (g * y) ≤ C * dhalf g := by
  have c := (Kre_compact (n := n)).mul (hΩ.inv.mul Kre_compact)
  obtain ⟨B, hB⟩ := (c.image (f := fun g : Sp n ℝ => fun a => g.val a a)
    (continuous_pi fun a => continuous_symplectic_entry a a)).isBounded.exists_norm_le
  let m : ℝ := (1 + |B|)⁻¹
  have m0 : 0 < m := by positivity
  refine ⟨∏ j : Fin n, ((m * m) ^ Fintype.card {i : Fin n // i ≤ j}) ^ (-1 / 2 : ℝ), fun g y hy => ?_⟩
  obtain ⟨k, hk, k', hk', H, -, -, rfl⟩ := exists_cartan_kak_decomposition_Sp y
  have h : ∀ a, m ≤ Real.exp (wtL H a) := fun a => by
    have h1 := (le_abs_self _).trans ((norm_le_pi_norm _ a).trans (hB _ ⟨(dgR H)⁻¹, ⟨k', hk',
      (k * dgR H * k')⁻¹ * k, ⟨_, Set.inv_mem_inv.2 hy, k, hk, rfl⟩, by group⟩, rfl⟩))
    have h2 : (dgR H)⁻¹ = dgR (-H) := inv_eq_of_mul_eq_one_right (by rw [← realDiagonal_add]; simp)
    have h3 : wtL (-H) a = -wtL H a := by cases a <;> simp [wtL]
    simp only [h2, realDiagonalSp_val, diagonal_apply_eq, h3, Real.exp_neg] at h1
    refine inv_le_of_inv_le₀ (Real.exp_pos _) (h1.trans ?_)
    have := le_abs_self B
    linarith
  rw [dhalf_eq, dhalf_eq, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => Real.rpow_nonneg (gram_pos _ _).le _) fun j _ => ?_
  rw [← Real.mul_rpow (by positivity) (gram_pos _ _).le, ← mul_assoc, ← mul_assoc, gram_K _ _ hk', ← gram_K j g hk]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (gram_pos _ _)) (pow_mul_gram_le_gram_mul_diagonal j _ H m0.le h) (by norm_num)
theorem inXi_of (h : InXi' n) : InXi n := by
  have c : Continuous fun p : Sp n ℝ × Kre n => dhalf (p.2.1 * p.1) :=
    dhalf_cont.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)
  have it : ∀ g, Integrable (fun k : Kre n => dhalf (k.1 * g)) (normalizedHaar (Kre n) Set.univ) := fun g =>
    (dhalf_cont.comp (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨h.1, h.2.1, h.2.2, ?_, fun k hk k' hk' g => ?_, fun Ω hΩ => ?_⟩
  · have := continuous_parametric_integral_of_continuous (μ := normalizedHaar (Kre n) Set.univ)
      (f := fun (g : Sp n ℝ) (k : Kre n) => dhalf (k.1 * g)) c isCompact_univ
    rw [Measure.restrict_univ] at this
    exact this
  · rw [HarishChandraXi, HarishChandraXi, ← integral_mul_right_eq_self (fun x : Kre n => dhalf (x.1 * g)) ⟨k, hk⟩]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [dhalf_eq, ← mul_assoc, gram_K _ _ hk']; rfl
  · obtain ⟨C, hC⟩ := dhalf_cmp hΩ
    refine ⟨C, fun g y hy => ?_⟩
    rw [HarishChandraXi, HarishChandraXi, ← integral_const_mul]
    exact integral_mono (it _) ((it g).const_mul C) fun k => by simpa only [mul_assoc] using hC (k.1 * g) y hy
end WhittakerFunctionals
