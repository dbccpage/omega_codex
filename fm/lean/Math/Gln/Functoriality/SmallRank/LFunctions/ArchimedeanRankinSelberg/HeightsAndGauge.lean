import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeBound
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaIntegral
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.PolynomialGrowth
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.HolomorphicFamilies
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.I.PaddingHeightsGauge
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral
open SymplecticTransfer (rt UniT)
variable {n m : ℕ}
theorem dk2 : (dk ℂ : ℝ) = 2 := by simp [dk, Complex.finrank_real_complex]
theorem sum_norm_entries_nonneg (x : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ ∑ i, ∑ j, ‖x i j‖ := by positivity
theorem hM_ge (x : Gc n) : 1 ≤ hM x := by
  have := sum_norm_entries_nonneg x.val; have := sum_norm_entries_nonneg (x⁻¹).val; unfold hM; linarith
theorem hM_pos (x : Gc n) : 0 < hM x := one_pos.trans_le (hM_ge x)
theorem matrixHeight_continuous : Continuous (hM : Gc n → ℝ) := by
  unfold hM
  refine (continuous_const.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ => ?_)).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ => ?_)
  · exact (Continuous.matrix_elem Units.continuous_val i c).norm
  · exact (Continuous.matrix_elem (Units.continuous_val.comp continuous_inv) i c).norm
theorem sum_norm_entries_mul_le (x y : Matrix (Fin n) (Fin n) ℂ) : ∑ i, ∑ j, ‖(x * y) i j‖ ≤ (∑ i, ∑ j, ‖x i j‖) * ∑ i, ∑ j, ‖y i j‖ := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc _ ≤ ∑ j, ∑ k, ‖x i k‖ * ‖y k j‖ := Finset.sum_le_sum fun j _ => by
        rw [mul_apply]; exact (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    _ = ∑ k, ‖x i k‖ * ∑ j, ‖y k j‖ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ k, ‖x i k‖ * ∑ i, ∑ j, ‖y i j‖ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun i => ∑ j, ‖y i j‖) (fun _ _ => by positivity) (Finset.mem_univ k)) (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm
theorem matrixHeight_submultiplicative (x y : Gc n) : hM (x * y) ≤ hM x * hM y := by
  have a := sum_norm_entries_mul_le x.val y.val
  have b := sum_norm_entries_mul_le (y⁻¹).val (x⁻¹).val
  have := sum_norm_entries_nonneg x.val; have := sum_norm_entries_nonneg (x⁻¹).val; have := sum_norm_entries_nonneg y.val; have := sum_norm_entries_nonneg (y⁻¹).val
  unfold hM
  rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  nlinarith [mul_nonneg (sum_norm_entries_nonneg x.val) (sum_norm_entries_nonneg (y⁻¹).val), mul_nonneg (sum_norm_entries_nonneg y.val) (sum_norm_entries_nonneg (x⁻¹).val)]
theorem sum_norm_entries_blockEmbedding (x : Gc n) : ∑ i, ∑ j, ‖(em x).val i j‖ = ∑ i, ∑ j, ‖x.val i j‖ + 1 := by
  simp [Fin.sum_univ_castSucc, GodementSections.em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, one_apply, Fin.ext_iff, Nat.ne_of_lt, Nat.ne_of_gt]
theorem em_mul (x y : Gc n) : em (x * y) = em x * em y := map_mul _ _ _
theorem em_inv (x : Gc n) : (em x)⁻¹ = em x⁻¹ := (map_inv _ _).symm
theorem matrixHeight_blockEmbedding_le (x : Gc n) : hM (em x) ≤ 3 * hM x := by
  have := hM_ge x
  unfold hM at *
  rw [em_inv, sum_norm_entries_blockEmbedding, sum_norm_entries_blockEmbedding]; linarith
theorem det_embedding_of_le (h : m ≤ n) (x : Gc m) : dt (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h x) = dt x := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det h x
theorem det_blockEmbedding₂ (x : Gc n) : dt (em x) = dt x := det_embedding_of_le _ x
theorem norm_det_pos₄ (x : Gc n) : 0 < ‖dt x‖ := norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ x)
theorem det_bd {x : Matrix (Fin n) (Fin n) ℂ} {B : ℝ} (h : ∀ i j, ‖x i j‖ ≤ B) : ‖x.det‖ ≤ n.factorial * B ^ n := by
  have := Matrix.det_le (A := x) (abv := NormedField.toAbsoluteValue ℂ) (x := B) h
  simp only [Fintype.card_fin, nsmul_eq_mul] at this
  exact this
theorem norm_entry_le_matrixHeight (x : Gc n) (i j) : ‖x.val i j‖ ≤ hM x := by
  have a := Finset.single_le_sum (f := fun j => ‖x.val i j‖) (fun _ _ => by positivity) (Finset.mem_univ j)
  have b := Finset.single_le_sum (f := fun i => ∑ j, ‖x.val i j‖) (fun _ _ => by positivity) (Finset.mem_univ i)
  have := sum_norm_entries_nonneg (x⁻¹).val
  unfold hM; linarith
theorem matrixHeight_inv (x : Gc n) : hM x⁻¹ = hM x := by unfold hM; rw [inv_inv]; ring
theorem norm_det_rpow_le_matrixHeight (x : Gc n) (e : ℝ) : ‖dt x‖ ^ e ≤ (n.factorial : ℝ) ^ |e| * hM x ^ (n * |e|) := by
  have p := hM_pos x
  have k : ∀ y : Gc n, hM y = hM x → ‖dt y‖ ^ |e| ≤ (n.factorial : ℝ) ^ |e| * hM x ^ (n * |e|) := fun y hy => by
    rw [Real.rpow_natCast_mul p.le, ← Real.mul_rpow (by positivity) (by positivity), ← hy]
    exact Real.rpow_le_rpow (norm_nonneg _) (det_bd (norm_entry_le_matrixHeight y)) (abs_nonneg _)
  rcases le_total 0 e with h | h
  · have := k x rfl; rwa [abs_of_nonneg h] at this ⊢
  · have := k x⁻¹ (matrixHeight_inv x)
    rwa [glDet_inv₂, norm_inv, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _), show -|e| = e by rw [abs_of_nonpos h, neg_neg]] at this
theorem matrixHeight_le_of_entry_bound {x : Gc n} {B : ℝ} (B1 : 1 ≤ B) (h : ∀ i j, ‖x.val i j‖ ≤ B) :
    hM x ≤ (1 + n ^ 2 + n ^ 2 * n.factorial) * (B ^ (n + 1) * (1 + ‖dt x‖⁻¹)) := by
  have i0 : 0 ≤ ‖dt x‖⁻¹ := by positivity
  have a : ∀ i j, ‖(x⁻¹).val i j‖ ≤ ‖dt x‖⁻¹ * (n.factorial * B ^ n) := fun i j => by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, norm_smul, Ring.inverse_eq_inv', norm_inv, adjugate_apply]
    refine mul_le_mul_of_nonneg_left (det_bd fun a b => ?_) i0
    rw [updateRow_apply]; split_ifs
    · rw [Pi.single_apply]; split_ifs <;> simp [B1, zero_le_one.trans B1]
    · exact h a b
  have s : ∀ (y : Matrix (Fin n) (Fin n) ℂ) (D : ℝ), (∀ i j, ‖y i j‖ ≤ D) → ∑ i, ∑ j, ‖y i j‖ ≤ n ^ 2 * D := fun y D hy =>
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hy i j).trans (le_of_eq (by simp; ring))
  have s1 := s _ _ h
  have s2 := s _ _ a
  have b1 : B ≤ B ^ (n + 1) := le_self_pow₀ B1 (by omega)
  have b2 : B ^ n ≤ B ^ (n + 1) := pow_le_pow_right₀ B1 (by omega)
  set P := B ^ (n + 1)
  set T := P * (1 + ‖dt x‖⁻¹)
  have t1 : P ≤ T := le_mul_of_one_le_right (by linarith) (by linarith)
  have t2 : ‖dt x‖⁻¹ * B ^ n ≤ T := by nlinarith
  have u1 : (n : ℝ) ^ 2 * B ≤ n ^ 2 * T := by gcongr; linarith
  have u2 : (n : ℝ) ^ 2 * n.factorial * (‖dt x‖⁻¹ * B ^ n) ≤ n ^ 2 * n.factorial * T := by gcongr
  unfold hM
  nlinarith
theorem augmentedMatrix_one_blockEmbedding_mul (h : Gc n) (g : Gc (n + 1)) : hy 1 0 (em h * g) = hy h 0 g := by
  rw [SchwartzFiniteDifferences.augmentedRows_mul_right, hy_eq_rM_hy_one h]
  congr 1
  ext r c
  rw [hy_top, hy_one_eq_snoc]
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [GodementSections.em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, one_apply, Fin.ext_iff, Nat.ne_of_lt]
theorem augmentedMatrix_inv_blockEmbedding_mul (h : Gc n) (g : Gc (n + 1)) : hy h⁻¹ 0 (em h * g) = hy 1 0 g := by
  rw [← augmentedMatrix_one_blockEmbedding_mul, ← mul_assoc, ← em_mul, inv_mul_cancel]; simp [GodementSections.em]
theorem norm_le_one_of_mem_unitary {k : Gc n} (hk : k ∈ MaximalCompactGL ℂ n) : nm k ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => GaugeIntegrability₃.K_ent hk a b
theorem top_le {k₀ : Gc n} (h0 : k₀ ∈ MaximalCompactGL ℂ n) {k : Gc (n + 1)} (hk : k ∈ MaximalCompactGL ℂ (n + 1)) (v : Gc (n + 1)) (r : Fin n) (c) :
    ‖v.val r.castSucc c‖ ≤ (n + 1) * n * ‖hy 1 0 ((em k₀)⁻¹ * (v * k))‖ := by
  rw [em_inv, augmentedMatrix_one_blockEmbedding_mul]
  have h1 : ‖v.val r.castSucc c‖ ≤ ‖hy 1 0 v‖ := by
    rw [← hy_top]; exact (norm_le_pi_norm _ c).trans (norm_le_pi_norm (hy 1 0 v) r)
  have h2 := norm_rM_le k⁻¹ (hy 1 0 (v * k))
  rw [← SchwartzFiniteDifferences.augmentedRows_mul_right, mul_inv_cancel_right] at h2
  have h3 : ‖hy 1 0 (v * k)‖ ≤ n * ‖hy k₀⁻¹ 0 (v * k)‖ := by
    have := hy_mul_left k₀ k₀⁻¹ 0 (v * k)
    rw [mul_inv_cancel, mulVec_zero] at this
    rw [this]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
    rw [mul_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (1 * ‖hy k₀⁻¹ 0 (v * k)‖) fun d _ => ?_).trans
      (by simp))
    rw [norm_mul]
    exact mul_le_mul (GaugeIntegrability₃.K_ent h0 a d) ((norm_le_pi_norm _ c).trans (norm_le_pi_norm (hy k₀⁻¹ 0 (v * k)) d)) (norm_nonneg _) zero_le_one
  have q := norm_le_one_of_mem_unitary (inv_mem hk)
  calc _ ≤ (n + 1) * nm k⁻¹ * ‖hy 1 0 (v * k)‖ := h1.trans h2
    _ ≤ (n + 1) * 1 * (n * ‖hy k₀⁻¹ 0 (v * k)‖) := by gcongr
    _ = _ := by ring
def gb (p q : ℝ) (g : Gc n) : ℝ :=
  Real.exp (∑ a, 2 * ((rhoB n a).re * Real.log (dI g a) + min (p * Real.log (dI g a)) (-(q * Real.log (dI g a)))))
theorem twoSidedGauge_pos (p q : ℝ) (g : Gc n) : 0 < gb p q g := Real.exp_pos _
theorem continuous_twoSidedGauge (p q : ℝ) : Continuous (gb p q : Gc n → ℝ) := by
  have c : ∀ a, Continuous fun g : Gc n => Real.log (dI g a) := fun a =>
    (F.continuous_dI_apply (𝕜 := ℂ) (n := n) LocalHarmonicAnalysis.Lr.ext a).log fun g => (F.iwasawaDiag_pos g a).ne'
  unfold gb
  fun_prop
theorem twoSidedGauge_unipotent_mul (p q : ℝ) {u : Gc n} (hu : UniT u) (g) : gb p q (u * g) = gb p q g := by simp only [gb, SchwartzFiniteDifferences.iwasawaDiagonal_unipotent_mul hu]
theorem twoSidedGauge_diagonal_mul_unitary (p q : ℝ) (s : Fin n → ℝ) {k : Gc n} (hk : k ∈ MaximalCompactGL ℂ n) :
    gb p q (dg s * k) = Real.exp (∑ a, 2 * ((rhoB n a).re * s a + min (p * s a) (-(q * s a)))) := by
  simp only [gb, GaugeIntegrability₃.dI_dg_mul_eq_exp s hk, Real.log_exp]
end CyclicBaseChange.I.PaddingHeightsGauge
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.I.PaddingHeightsGauge
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral
open SymplecticTransfer (rt UniT)
variable {n m : ℕ}
open Real
theorem log_iwasawaDiagonal_triangular_mul {b k₀ v k : Gc n} (hb : b.val.BlockTriangular id) (hv : v.val.BlockTriangular id) (h0 : k₀ ∈ MaximalCompactGL ℂ n) (hk : k ∈ MaximalCompactGL ℂ n)
    {s : Fin n → ℝ} (hd : ∀ a, v.val a a = ((exp (s a) : ℝ) : ℂ)) (a) :
    log (dI (b * k₀ * (k₀⁻¹ * (v * k))) a) = log (dI (b * k₀) a) + s a := by
  have e : b * k₀ * (k₀⁻¹ * (v * k)) = b * v * k := by group
  rw [e, B.dI_triangular_mul_compact (by rw [Units.val_mul]; exact hb.mul hv) hk a, Units.val_mul, F.tri_diag hb hv, hd, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), ← B.dI_triangular_mul_compact hb h0 a, log_mul (F.iwasawaDiag_pos _ a).ne' (exp_pos _).ne', log_exp]
theorem norm_det_eq_exp_sum_log_iwasawaDiagonal (t : Gc n) : ‖dt t‖ = exp (∑ a, log (dI t a)) := by
  rw [norm_dt_eq_prod_dI, exp_sum]; exact Finset.prod_congr rfl fun a _ => (exp_log (F.iwasawaDiag_pos t a)).symm
theorem mm {p q q' : ℝ} (h1 : 0 ≤ p + q') (h2 : q' ≤ q) (a s : ℝ) :
    min (p * (a + s)) (-(q * (a + s))) ≤ min (p * a) (-(q' * a)) + max (p * s) (-(q' * s)) := by
  have k : min (p * (a + s)) (-(q * (a + s))) ≤ -(q' * (a + s)) := by
    rcases le_total 0 (a + s) with h | h
    · exact (min_le_right _ _).trans (by nlinarith)
    · exact (min_le_left _ _).trans (by nlinarith)
  have k' := min_le_left (p * (a + s)) (-(q * (a + s)))
  have := le_max_left (p * s) (-(q' * s)); have := le_max_right (p * s) (-(q' * s))
  rcases min_choice (p * a) (-(q' * a)) with e | e <;> rw [e] <;> linarith
theorem em_K {k : Gc n} (hk : k ∈ MaximalCompactGL ℂ n) : em k ∈ MaximalCompactGL ℂ (n + 1) := by rw [GaugeIntegrability₃.em_eq]; exact (L.emb_K (l := 1) hk).1
theorem twoSidedGauge_triangular_bound {p q q' : ℝ} (h1 : 0 ≤ p + q') (h2 : q' ≤ q) {b k₀ : Gc n} {v k : Gc (n + 1)} (hb : b.val.BlockTriangular id)
    (hv : v.val.BlockTriangular id) (h0 : k₀ ∈ MaximalCompactGL ℂ n) (hk : k ∈ MaximalCompactGL ℂ (n + 1)) {s : Fin (n + 1) → ℝ}
    (hd : ∀ a, v.val a a = ((exp (s a) : ℝ) : ℂ)) :
    gb p q (em (b * k₀) * ((em k₀)⁻¹ * (v * k))) ≤ ‖dt (b * k₀)‖ * gb p q' (b * k₀) * exp (∑ a, 2 * (rhoB (n + 1) a).re * s a +
      (∑ i : Fin n, 2 * max (p * s i.castSucc) (-(q' * s i.castSucc)) + 2 * min (p * s (Fin.last n)) (-(q * s (Fin.last n))))) := by
  have hb' : (em b).val.BlockTriangular id := by rw [GaugeIntegrability₃.em_eq]; exact L.emb_tri (l := 1) hb
  have e := log_iwasawaDiagonal_triangular_mul hb' hv (em_K h0) hk hd
  rw [← em_mul] at e
  rw [norm_det_eq_exp_sum_log_iwasawaDiagonal, gb, gb, ← exp_add, ← exp_add, exp_le_exp]
  simp only [e, Fin.sum_univ_castSucc, (SchwartzFiniteDifferences₂.iwasawaDiagonal_blockEmbed _).1, (SchwartzFiniteDifferences₂.iwasawaDiagonal_blockEmbed _).2, log_one, zero_add, GaugeIntegrability₃.rho_succ]
  have := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) => mm h1 h2 (log (dI (b * k₀) i)) (s i.castSucc)
  simp only [mul_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc] at this ⊢
  linarith
theorem op {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using Finset.prod_le_prod₀ (s := s) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) fun i _ => h i
theorem sp {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∀ i, 1 ≤ f i) (a : ι) : f a ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  exact le_mul_of_one_le_right (zero_le_one.trans (h a)) (op _ _ h)
theorem tt1 {p q q' ν η δ n M a ρ : ℝ} (s : ℝ) (hη : 0 ≤ η) (n0 : 0 ≤ n * η) (h1 : 0 ≤ p + q') (δ1 : δ ≤ ν - q' - (n + 2) * η)
    (δ2 : δ ≤ q - ν - (n + 2) * η) (δ0 : 0 < δ) (hM : 3 + 2 * (p + q) ≤ M) (hρ : ρ = n / 2 - a) :
    -(M * max s 0) + s * (2 * (ν + n / 2)) + (n + 3) * η * |s| + (2 * ρ * s + 2 * max (p * s) (-(q' * s))) ≤
      -δ * |s| + 4 * ρ * s + 2 * a * s := by
  subst hρ
  rcases le_total 0 s with h | h
  · rw [max_eq_left h, abs_of_nonneg h, max_eq_left (by nlinarith [mul_nonneg h1 h])]
    nlinarith [mul_nonneg h (show 0 ≤ M - 2 * ν - (n + 3) * η - 2 * p - δ by linarith)]
  · rw [max_eq_right h, abs_of_nonpos h, max_eq_right (by nlinarith [mul_nonneg h1 (neg_nonneg.2 h)])]
    nlinarith [mul_nonneg (neg_nonneg.2 h) (show 0 ≤ 2 * ν - (n + 3) * η - 2 * q' - δ by linarith)]
theorem tt2 {p q q' ν η δ n a ρ : ℝ} (s : ℝ) (hη : 0 ≤ η) (n0 : 0 ≤ n * η) (h1 : 0 ≤ p + q') (δ1 : δ ≤ ν - q' - (n + 2) * η)
    (δ2 : δ ≤ q - ν - (n + 2) * η) (δ0 : 0 < δ) (hρ : ρ = n / 2 - a) :
    s * (2 * (ν + n / 2)) + (n + 3) * η * |s| + (2 * ρ * s + 2 * min (p * s) (-(q * s))) ≤ -δ * |s| + 4 * ρ * s + 2 * a * s := by
  subst hρ
  have := min_le_left (p * s) (-(q * s)); have := min_le_right (p * s) (-(q * s))
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg h (show 0 ≤ 2 * q - 2 * ν - (n + 3) * η - δ by linarith)]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonneg (neg_nonneg.2 h) (show 0 ≤ 2 * ν - (n + 3) * η + 2 * p - δ by linarith)]
def UnipotentHeightProduct (Y : NP n → ℂ) (s : Fin n → ℝ) : ℝ := ∏ p : NP n, (1 + ‖Y p‖ * exp (s p.1.2))
theorem one_le_unipotentHeightProduct (Y : NP n → ℂ) (s : Fin n → ℝ) : 1 ≤ UnipotentHeightProduct Y s :=
  op _ _ fun p => le_add_of_nonneg_right (by positivity)
theorem matrixHeight_le_unipotentHeightProduct {k₀ k : Gc n} (h0 : k₀ ∈ MaximalCompactGL ℂ n) (hk : k ∈ MaximalCompactGL ℂ n) (Y : NP n → ℂ) (s : Fin n → ℝ) :
    3 * hM (k₀⁻¹ * (uN Y * dg s * k)) ≤ 6 * (1 + n ^ 2 + n ^ 2 * n.factorial) * (1 + n ^ 2) ^ (n + 1) *
      (UnipotentHeightProduct Y s ^ (n + 1) * exp ((n + 2) * ∑ a, |s a|)) := by
  set E := exp (∑ a, |s a|) with hE
  have E1 : 1 ≤ E := one_le_exp (by positivity)
  have P1 := one_le_unipotentHeightProduct Y s
  have PE : 1 ≤ UnipotentHeightProduct Y s * E := one_le_mul_of_one_le_of_one_le P1 E1
  have hv : ∀ i j, ‖(uN Y * dg s).val i j‖ ≤ UnipotentHeightProduct Y s * E := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · refine (GaugeIntegrability₃.v_up Y s ⟨(i, j), h⟩).le.trans (le_trans ?_ (le_mul_of_one_le_right (by linarith) E1))
      exact le_trans (le_add_of_nonneg_left zero_le_one) (sp (fun p : NP n => 1 + ‖Y p‖ * exp (s p.1.2))
        (fun p => le_add_of_nonneg_right (by positivity)) ⟨(i, j), h⟩)
    · rw [GaugeIntegrability₃.v_diag, RCLike.norm_ofReal, abs_of_pos (exp_pos _)]
      refine le_trans (exp_le_exp.2 ((le_abs_self _).trans ?_)) (le_mul_of_one_le_left (by linarith) P1)
      exact Finset.single_le_sum (f := fun a => |s a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    · rw [GaugeIntegrability₃.v_tri Y s h, norm_zero]; linarith
  have hx : ∀ i j, ‖(k₀⁻¹ * (uN Y * dg s * k)).val i j‖ ≤ (1 + n ^ 2) * (UnipotentHeightProduct Y s * E) := fun i j => by
    have := GaugeIntegrability₃.ent_bd (k₀⁻¹).val k.val (uN Y * dg s).val (GaugeIntegrability₃.K_ent (inv_mem h0)) (GaugeIntegrability₃.K_ent hk) i j
    rw [← Units.val_mul, ← Units.val_mul, mul_assoc] at this
    have h : ‖fun a b => (uN Y * dg s).val a b‖ ≤ UnipotentHeightProduct Y s * E :=
      (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun b => hv a b
    exact this.trans (mul_le_mul (by linarith) h (norm_nonneg _) (by positivity))
  have h := matrixHeight_le_of_entry_bound (one_le_mul_of_one_le_of_one_le (by simp) PE) hx
  have d := GaugeIntegrability₃.norm_det_inv_mul_triangular_rpow (GaugeIntegrability₃.v_tri Y s) h0 hk (GaugeIntegrability₃.v_diag Y s) (-1)
  rw [rpow_neg_one, ← exp_sum] at d
  have d2 : ‖dt (k₀⁻¹ * (uN Y * dg s * k))‖⁻¹ ≤ E := by
    rw [d]; exact exp_le_exp.2 (Finset.sum_le_sum fun a _ => by linarith [neg_abs_le (s a)])
  have e : exp ((n + 2) * ∑ a, |s a|) = E ^ (n + 1) * E := by
    rw [hE, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  rw [e]
  calc _ ≤ 3 * ((1 + n ^ 2 + n ^ 2 * n.factorial) * (((1 + n ^ 2) * (UnipotentHeightProduct Y s * E)) ^ (n + 1) * (E + E))) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (by norm_num)
        gcongr
    _ = _ := by simp only [mul_pow]; ring
def Kx (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (p q ν η : ℝ) (t : Gc n) (x : Gc (n + 1)) : ℝ :=
  ‖Φ (hy 1 0 x)‖ * ‖dt x‖ ^ (2 * (ν + n / 2)) * (3 * hM x) ^ η * gb p q (em t * x)
theorem continuous_godementKernelMajorant (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (p q ν η : ℝ) : Continuous fun z : Gc n × Gc (n + 1) => Kx Φ p q ν η z.1 z.2 := by
  have a : Continuous fun x : Gc (n + 1) => ‖Φ (hy 1 0 x)‖ * ‖dt x‖ ^ (2 * (ν + n / 2)) * (3 * hM x) ^ η :=
    (((Φ.continuous.comp (continuous_augmentedRows_uncurry.comp (f := fun x => ((1 : Gc n), 0, x)) (by fun_prop))).norm).mul
      (GaugeIntegrability₃.continuous_norm_glDet.rpow_const fun h => .inl (GaugeIntegrability₃.norm_glDet_ne_zero h))).mul
      ((continuous_const.mul matrixHeight_continuous).rpow_const fun x => .inl (mul_pos three_pos (hM_pos x)).ne')
  exact (a.comp continuous_snd).mul ((continuous_twoSidedGauge p q).comp ((GaugeIntegrability₃.em_cont.comp continuous_fst).mul continuous_snd))
theorem inv_one_add_exp_pow_le (M : ℕ) (s : ℝ) : ((1 + exp s) ^ M)⁻¹ ≤ exp (-(M * max s 0)) := by
  rw [exp_neg, exp_nat_mul]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (exp_pos _).le ?_ _)
  rcases max_choice s 0 with e | e <;> rw [e] <;> simp [(exp_pos s).le]
theorem godementKernel_pointwise_bound (Φ : SchwartzMatrixSpace ℂ n (n + 1)) {p q q' ν η : ℝ} (hη : 0 ≤ η) (h1 : 0 ≤ p + q') (h2 : q' + (n + 2) * η < ν) (h3 : ν + (n + 2) * η < q) :
    ∃ c δ : ℝ, 0 ≤ c ∧ 0 < δ ∧ ∃ M : ℕ, 2 < M ∧ ∀ b k₀ : Gc n, b.val.BlockTriangular id → k₀ ∈ MaximalCompactGL ℂ n → ∀ k ∈ MaximalCompactGL ℂ (n + 1), ∀ Y s,
    Kx Φ p q ν η (b * k₀) ((em k₀)⁻¹ * (uN Y * (dg s * k))) ≤ c * (‖dt (b * k₀)‖ * gb p q' (b * k₀)) *
      exp (∑ a, (-δ * |s a| + 4 * (rhoB (n + 1) a).re * s a + 2 * a * s a)) * ∏ z, ((1 + ‖Y z‖ * exp (s z.1.2)) ^ M)⁻¹ := by
  have n0 : 0 ≤ (n : ℝ) * η := by positivity
  obtain ⟨L, hL⟩ := exists_nat_ge ((n + 2) * η)
  set δ := min (ν - q' - (n + 2) * η) (q - ν - (n + 2) * η) with hδ
  have δ1 : δ ≤ ν - q' - (n + 2) * η := min_le_left _ _
  have δ2 : δ ≤ q - ν - (n + 2) * η := min_le_right _ _
  have δ0 : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨M, hM'⟩ := exists_nat_ge (3 + 2 * (p + q))
  set N := Fintype.card (Fin n ⊕ NP (n + 1)) * (L + M)
  obtain ⟨C, hC⟩ := schwartz_norm_le_of_le_mul_norm Φ 1 N
  set D : ℝ := 1 + (n + 1) * n
  set c₂ : ℝ := 6 * (1 + ((n + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 * (n + 1).factorial) * (1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ (n + 1 + 1)
  refine ⟨|C| * D ^ N * c₂ ^ η, δ, by positivity, δ0, M, by exact_mod_cast (show (2 : ℝ) < M by linarith), fun b k₀ hb h0 k hk Y s => ?_⟩
  rw [← mul_assoc (uN Y)]
  have g := twoSidedGauge_triangular_bound (q := q) h1 (by linarith) hb (GaugeIntegrability₃.v_tri Y s) h0 hk (GaugeIntegrability₃.v_diag Y s)
  have d := GaugeIntegrability₃.norm_det_inv_mul_triangular_rpow (GaugeIntegrability₃.v_tri Y s) (em_K h0) hk (GaugeIntegrability₃.v_diag Y s) (2 * (ν + n / 2))
  have P1 := one_le_unipotentHeightProduct Y s
  have h : (3 * hM ((em k₀)⁻¹ * (uN Y * dg s * k))) ^ η ≤ c₂ ^ η * (UnipotentHeightProduct Y s ^ L * exp (∑ a, (n + 3) * η * |s a|)) := by
    refine (rpow_le_rpow (by have := hM_pos ((em k₀)⁻¹ * (uN Y * dg s * k)); positivity) (matrixHeight_le_unipotentHeightProduct (em_K h0) hk Y s) hη).trans ?_
    rw [mul_rpow (x := c₂) (by positivity) (by positivity), mul_rpow (x := UnipotentHeightProduct Y s ^ _) (by positivity) (by positivity), ← exp_mul, ← Finset.mul_sum,
      ← rpow_natCast_mul (by positivity), ← rpow_natCast _ L]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (rpow_le_rpow_of_exponent_le P1 (by push_cast; linarith))
      (le_of_eq (by congr 1; push_cast; ring)) (by positivity) (by positivity)) (by positivity)
  set S := ‖hy 1 0 ((em k₀)⁻¹ * (uN Y * dg s * k))‖
  have S0 : 0 ≤ S := norm_nonneg _
  have en : ∀ (i : Fin n) j, 1 + ‖(uN Y * dg s).val i.castSucc j‖ ≤ D * (1 + S) := fun i j => by
    have := top_le h0 hk (uN Y * dg s) i j
    have : 0 ≤ ((n : ℝ) + 1) * n := by positivity
    simp only [D]; nlinarith
  have ib := GaugeIntegrability₃.inv_bd (ι := Fin n ⊕ NP (n + 1)) (Sum.elim (fun a => exp (s a.castSucc)) fun p => ‖Y p‖ * exp (s p.1.2)) S0
    (show 1 ≤ D from le_add_of_nonneg_right (by positivity))
    (by rintro (a | p) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity) (by
      rintro (a | p)
      · have := en a a.castSucc
        rwa [GaugeIntegrability₃.v_diag, RCLike.norm_ofReal, abs_of_pos (exp_pos _)] at this
      · have := en (p.1.1.castPred (p.2.trans_le (Fin.le_last _)).ne) p.1.2
        rwa [Fin.castSucc_castPred, GaugeIntegrability₃.v_up] at this) (L + M)
  rw [Fintype.prod_sum_type] at ib
  simp only [Sum.elim_inl, Sum.elim_inr] at ib
  set Q := ∏ z : NP (n + 1), ((1 + ‖Y z‖ * exp (s z.1.2)) ^ M)⁻¹
  have Q0 : 0 ≤ Q := by positivity
  have e : UnipotentHeightProduct Y s ^ L * ∏ z : NP (n + 1), ((1 + ‖Y z‖ * exp (s z.1.2)) ^ (L + M))⁻¹ = Q := by
    rw [UnipotentHeightProduct, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => by rw [pow_add]; field_simp
  have i2 : ∏ a : Fin n, ((1 + exp (s a.castSucc)) ^ (L + M))⁻¹ ≤ exp (∑ a : Fin n, -((L + M : ℕ) * max (s a.castSucc) 0)) := by
    rw [exp_sum]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun a _ => inv_one_add_exp_pow_le _ _
  have f : ‖Φ (hy 1 0 ((em k₀)⁻¹ * (uN Y * dg s * k)))‖ ≤ |C| * (D ^ N * (exp (∑ a : Fin n, -((L + M : ℕ) * max (s a.castSucc) 0)) *
      ∏ z : NP (n + 1), ((1 + ‖Y z‖ * exp (s z.1.2)) ^ (L + M))⁻¹)) :=
    (hC _ S S0 (by simp [S])).trans (mul_le_mul (le_abs_self _) (ib.trans (by gcongr)) (by positivity) (abs_nonneg _))
  have gp := twoSidedGauge_pos p q' (b * k₀)
  have gp' := twoSidedGauge_pos p q (em (b * k₀) * ((em k₀)⁻¹ * (uN Y * dg s * k)))
  have hp := hM_pos ((em k₀)⁻¹ * (uN Y * dg s * k))
  rw [Kx, d, ← exp_sum, ← e]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right f (by positivity)) h (by positivity) (by positivity)) g
    (by positivity) (by positivity)).trans ?_
  have z : ∀ a b c d e A B R T G P : ℝ, a + b + c + d ≤ e → 0 ≤ A * B * T * G * (P * R) →
      A * (B * (exp a * R)) * exp b * (T * (P * exp c)) * (G * exp d) ≤ A * B * T * G * exp e * (P * R) := fun a b c d e A B R T G P h h0 => by
    have := mul_le_mul_of_nonneg_left (exp_le_exp.2 h) h0
    simp only [exp_add] at this
    linarith
  refine z _ _ _ _ _ _ _ _ _ _ _ ?_ (by positivity)
  have L0 : (0 : ℝ) ≤ L := by positivity
  have t1 := fun i : Fin n => tt1 (M := (L + M : ℕ)) (a := (i.castSucc : ℕ)) (ρ := (rhoB (n + 1) i.castSucc).re) (s i.castSucc) hη n0 h1 δ1 δ2 δ0
    (by push_cast; linarith) (by rw [GaugeIntegrability₃.rho_re]; push_cast; ring)
  have t2 := tt2 (a := (Fin.last n : ℕ)) (ρ := (rhoB (n + 1) (Fin.last n)).re) (s (Fin.last n)) hη n0 h1 δ1 δ2 δ0
    (by rw [GaugeIntegrability₃.rho_re]; push_cast; ring)
  have t := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) => t1 i
  simp only [Fin.sum_univ_castSucc, Finset.sum_add_distrib] at t ⊢
  linarith
theorem kl (hI : IwasawaMeasureFormula) (Φ : SchwartzMatrixSpace ℂ n (n + 1)) {p q q' ν η : ℝ} (hη : 0 ≤ η) (h1 : 0 ≤ p + q') (h2 : q' + (n + 2) * η < ν)
    (h3 : ν + (n + 2) * η < q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
    ∫⁻ x, ENNReal.ofReal (Kx Φ p q ν η t x) ∂μG ℂ (n + 1) ≤ ENNReal.ofReal (C * (‖dt t‖ * gb p q' t)) := by
  obtain ⟨-, ⟨c, c0, ct, hc⟩, -⟩ := hI ℂ (n + 1)
  have : (μG ℂ (n + 1)).IsMulLeftInvariant := SchwartzFiniteDifferences.μG_left
  obtain ⟨A, δ, A0, δ0, M, hM2, h⟩ := godementKernel_pointwise_bound Φ hη h1 h2 h3
  set If := ∫ s : ℝ, exp (-δ * |s|)
  have If0 : 0 ≤ If := integral_nonneg fun s => (exp_pos _).le
  have I0 := GaugeIntegrability₃.I0_nn (𝕜 := ℂ) M
  refine ⟨c.toReal * (A * GaugeIntegrability₃.I0 ℂ M ^ Fintype.card (NP (n + 1)) * If ^ (n + 1)), by positivity, fun t => ?_⟩
  obtain ⟨b, k₀, h0, hb, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ t
  have gp := twoSidedGauge_pos p q' (b * k₀)
  set g := ‖dt (b * k₀)‖ * gb p q' (b * k₀)
  have g0 : 0 ≤ g := by positivity
  set H : Gc (n + 1) → ℝ≥0∞ := fun x => ENNReal.ofReal (Kx Φ p q ν η (b * k₀) x) with hH
  have Hm : Measurable H := ((continuous_godementKernelMajorant Φ p q ν η).comp (Continuous.prodMk_right _)).measurable.ennreal_ofReal
  rw [← lintegral_mul_left_eq_self H (em k₀)⁻¹, hc (fun x => H ((em k₀)⁻¹ * x)) (Hm.comp (continuous_const.mul continuous_id).measurable)]
  have := GaugeIntegrability₃.nu_le (𝕜 := ℂ) (n := n + 1) (GaugeIntegrability₃.fcont _) (GaugeIntegrability₃.int_f δ0) (fun _ => (exp_pos _).le)
    (c := A * g * GaugeIntegrability₃.I0 ℂ M ^ Fintype.card (NP (n + 1))) (by positivity)
    (F := fun x => ∫⁻ Y : NP (n + 1) → ℂ, H ((em k₀)⁻¹ * (uN Y * x))) fun s k hk => by
      refine (lintegral_mono fun Y => ENNReal.ofReal_le_ofReal (h b k₀ hb h0 k hk Y s)).trans
        ((GaugeIntegrability₃.lint_Y (by rw [dk2]; exact_mod_cast hM2) s (by positivity)).trans_le (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      simp only [← exp_nat_mul, ← exp_neg, ← exp_sum, dk2]
      have : ∀ a b c d P Q : ℝ, a + b = c + d → P * exp a * (Q * exp b) = P * Q * exp c * exp d := fun a b c d P Q h => by
        have := congrArg exp h
        simp only [exp_add] at this
        linear_combination P * Q * this
      refine this _ _ _ _ _ _ ?_
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
  calc _ ≤ c * ENNReal.ofReal (A * g * GaugeIntegrability₃.I0 ℂ M ^ Fintype.card (NP (n + 1)) * If ^ (n + 1)) := by gcongr
    _ = _ := by
      rw [mul_assoc c.toReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ct]
      congr 2; ring
end CyclicBaseChange.I.PaddingHeightsGauge
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.I.PaddingHeightsGauge
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral
open SymplecticTransfer (rt UniT)
variable {n m : ℕ}
section
variable {A B D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D] (μ : Measure A) (ν : Measure B) (τ : Measure D)
  [SFinite μ] [SFinite ν] [SFinite τ]
theorem lintegral_swap_three {f : (A × B) × D → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, ∫⁻ c, ∫⁻ b, f ((a, b), c) ∂ν ∂τ ∂μ = ∫⁻ p, ∫⁻ c, f (p, c) ∂τ ∂μ.prod ν := by
  rw [lintegral_prod _ hf.lintegral_prod_right'.aemeasurable]
  exact lintegral_congr fun a => (lintegral_lintegral_swap (f := fun b c => f ((a, b), c))
    (hf.comp (by fun_prop : Measurable fun z : B × D => ((a, z.1), z.2))).aemeasurable).symm
theorem sw3 {f : (A × B) × D → ℂ} (hf : Integrable f ((μ.prod ν).prod τ)) :
    ∫ a, ∫ c, ∫ b, f ((a, b), c) ∂ν ∂τ ∂μ = ∫ p, ∫ c, f (p, c) ∂τ ∂μ.prod ν := by
  rw [integral_prod _ hf.integral_prod_left]
  have h := ((measurePreserving_prodAssoc μ ν τ).symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
  exact integral_congr_ae (h.prod_right_ae.mono fun a ha => (integral_integral_swap (f := fun b c => f ((a, b), c)) ha).symm)
theorem int_of {f : A × B → ℂ} {g : A × B → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ z, ‖f z‖ₑ ≤ C * g z) (hi : ∫⁻ a, ∫⁻ b, g (a, b) ∂ν ∂μ < ∞) : Integrable f (μ.prod ν) := by
  refine ⟨hf.aestronglyMeasurable, (lintegral_mono h).trans_lt ?_⟩
  rw [lintegral_const_mul' _ _ hC, lintegral_prod _ hg.aemeasurable]
  exact ENNReal.mul_lt_top hC.lt_top hi
end
def φ (z : Gc n × (NP n → ℂ)) : Gc n := uN z.2 * z.1
theorem φ_cont : Continuous (φ : Gc n × (NP n → ℂ) → Gc n) := (continuous_unipotentOfCoordinates₂.comp continuous_snd).mul continuous_fst
theorem iw2 (hI : IwasawaMeasureFormula) (n : ℕ) : ∃ c : ℝ≥0, ((νS ℂ n).prod volume).map φ = c • μG ℂ n := by
  obtain ⟨sf, ⟨c, c0, c1, h⟩, -⟩ := hI ℂ n
  refine ⟨(c⁻¹).toNNReal, ?_⟩
  ext s hs
  have m := measurable_one.indicator (β := ℝ≥0∞) hs
  rw [Measure.smul_apply, ← lintegral_indicator_one hs, ← lintegral_indicator_one hs, h _ m, lintegral_map m φ_cont.measurable,
    lintegral_prod (fun z => s.indicator 1 (φ z)) (m.comp φ_cont.measurable).aemeasurable, ENNReal.smul_def,
    ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 c0), smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel c0 c1, one_mul]
  rfl
theorem ch0 (u : ℂ) : chC 0 u = fun x => ab x u := by
  funext x; simp [chC, ab, dk, Complex.finrank_real_complex]
theorem xc0 (u : ℂ) : IsQuasiCharacterOfExponent (chC 0 u) u.re := by
  rw [ch0]
  refine ⟨fun x hx => ContinuousAt.continuousWithinAt ?_, fun x hx => ab_norm hx u⟩
  exact (Complex.continuous_ofReal.comp continuous_norm).continuousAt.cpow continuousAt_const
    (Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hx))
theorem norm_abs_det_cpow (t : Gc n) (s : ℂ) : ‖ab (dt t) s‖ = ‖dt t‖ ^ (2 * s.re) := by rw [ab_norm (SchwartzFiniteDifferences.glDet_ne_zero₃ t), dk2]
theorem ab_0 (x : ℂ) : ab x 0 = 1 := by simp [ab]
theorem ab_inv (t : Gc n) (s : ℂ) : ab (dt t⁻¹) s = ab (dt t) (-s) := by
  have a : ab (dt t⁻¹) s * ab (dt t) s = 1 := by rw [← SchwartzFiniteDifferences.ab_mul, ← SchwartzFiniteDifferences.determinant_mul_eq_mul, inv_mul_cancel]; simp [dt, SchwartzFiniteDifferences.ab_one]
  have b : ab (dt t) s * ab (dt t) (-s) = 1 := by rw [← SchwartzFiniteDifferences.ab_add (SchwartzFiniteDifferences.glDet_ne_zero₃ t), add_neg_cancel, ab_0]
  rw [← mul_one (ab (dt t⁻¹) s), ← b, ← mul_assoc, a, one_mul]
def kx (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (u : ℂ) (x : Gc (n + 1)) : ℂ := Φ (hy 1 0 x) * (ab (dt x) u * ab (dt x) (n / 2))
theorem continuous_godementKernel (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (u : ℂ) : Continuous (kx Φ u) :=
  (Φ.continuous.comp (continuous_augmentedRows_uncurry.comp (f := fun x => ((1 : Gc n), 0, x)) (by fun_prop))).mul ((ab_cont _).mul (ab_cont _))
theorem norm_godementKernel (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (u : ℂ) (x) : ‖kx Φ u x‖ = ‖Φ (hy 1 0 x)‖ * ‖dt x‖ ^ (2 * (u.re + n / 2)) := by
  rw [kx, norm_mul, norm_mul, norm_abs_det_cpow, norm_abs_det_cpow, ← Real.rpow_add (norm_det_pos₄ x)]
  congr 2; simp; ring
theorem norm_absDet_neg_half (t : Gc n) : ‖ab (dt t) (-1 / 2)‖ = ‖dt t‖⁻¹ := by
  rw [norm_abs_det_cpow, ← Real.rpow_neg_one]; congr 1; norm_num
def GodementIntegrand (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (u : ℂ) (P : Fn n) (t : Gc n) (g : Gc (n + 1)) : ℂ :=
  Φ (hy t⁻¹ 0 g) * (ab (dt g) u * ab (dt g) (n / 2)) * (P t * (ab (dt t⁻¹) u * ab (dt t⁻¹) ((n + 1) / 2)))
theorem Rk_cont (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (u : ℂ) {P : Fn n} (hP : Continuous P) : Continuous fun z : Gc (n + 1) × Gc n => GodementIntegrand Φ u P z.2 z.1 :=
  ((Φ.continuous.comp (continuous_augmentedRows_uncurry.comp (f := fun z : Gc (n + 1) × Gc n => (z.2⁻¹, 0, z.1)) (by fun_prop))).mul
    (((ab_cont _).mul (ab_cont _)).comp continuous_fst)).mul ((hP.comp continuous_snd).mul
    (((ab_cont _).mul (ab_cont _)).comp continuous_snd.inv))
theorem Rk_em (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (u : ℂ) (P : Fn n) (t x) : GodementIntegrand Φ u P t (em t * x) = kx Φ u x * (P t * ab (dt t) (-1 / 2)) := by
  have : ab (dt t) u * ab (dt t) (n / 2) * (ab (dt t) (-u) * ab (dt t) (-((n + 1) / 2))) = ab (dt t) (-1 / 2) := by
    simp only [← SchwartzFiniteDifferences.ab_add (SchwartzFiniteDifferences.glDet_ne_zero₃ t)]; congr 1; ring
  rw [GodementIntegrand, kx, augmentedMatrix_inv_blockEmbedding_mul, SchwartzFiniteDifferences.determinant_mul_eq_mul, det_blockEmbedding₂, ab_inv, ab_inv, SchwartzFiniteDifferences.ab_mul, SchwartzFiniteDifferences.ab_mul, ← this]; ring
def GodementAdjointTransform (c : ℝ≥0) (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (u : ℂ) (V : Fn (n + 1)) (t : Gc n) : ℂ :=
  c * ab (dt t) (-1 / 2) * ∫ x, kx Φ u x * V (em t * x) ∂μG ℂ (n + 1)
theorem enorm_le_twoSidedGauge {V : Fn n} {p q C : ℝ} (h : ∀ g, ‖V g‖ ≤ C * gb p q g) (g) : ‖V g‖ₑ ≤ ENNReal.ofReal |C| * ENNReal.ofReal (gb p q g) := by
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((h g).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (twoSidedGauge_pos _ _ _).le))
theorem kl0 (hI : IwasawaMeasureFormula) (Φ : SchwartzMatrixSpace ℂ n (n + 1)) {p q q' : ℝ} {u : ℂ} (h1 : 0 ≤ p + q') (h2 : q' < u.re) (h3 : u.re < q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Gc n,
    (∫⁻ x, ‖kx Φ u x‖ₑ * ENNReal.ofReal (gb p q (em t * x)) ∂μG ℂ (n + 1)) * ‖ab (dt t) (-1 / 2)‖ₑ ≤
      ENNReal.ofReal C * ENNReal.ofReal (gb p q' t) := by
  obtain ⟨C, C0, hC⟩ := kl hI Φ (η := 0) (q := q) (ν := u.re) le_rfl h1 (by simpa) (by simpa)
  refine ⟨C, C0, fun t => ?_⟩
  have e : ∀ x, ‖kx Φ u x‖ₑ * ENNReal.ofReal (gb p q (em t * x)) = ENNReal.ofReal (Kx Φ p q u.re 0 t x) := fun x => by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), norm_godementKernel, Kx, Real.rpow_zero, mul_one]
  have := twoSidedGauge_pos p q' t; have := norm_det_pos₄ t
  simp only [e]
  refine (mul_le_mul_left (hC t) _).trans (le_of_eq ?_)
  rw [← ofReal_norm, norm_absDet_neg_half, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul C0]
  congr 1; field_simp
theorem one (hI : IwasawaMeasureFormula) (n : ℕ) : ∃ c : ℝ≥0, ∀ (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (u : ℂ) (P : Fn n) (α p q q' : ℝ), WhittakerWithSharpGauge false α P → 0 ≤ p + q' →
    q' < u.re → u.re < q → ∫⁻ t, ENNReal.ofReal (gb p q' t) * ‖P t‖ₑ ∂νS ℂ n < ∞ →
    ∫⁻ g, ENNReal.ofReal (gb p q g) * ‖God false (chC 0 u) P Φ g‖ₑ ∂νS ℂ (n + 1) < ∞ ∧
    ∀ V : Fn (n + 1), Measurable V → GodementSections.IsUnipotentEquivariant true V → (∃ C, ∀ g, ‖V g‖ ≤ C * gb p q g) →
      ∫ g, V g * God false (chC 0 u) P Φ g ∂νS ℂ (n + 1) = ∫ t, GodementAdjointTransform c Φ u V t * P t ∂νS ℂ n := by
  obtain ⟨c, -, hc⟩ := godement_integral_unfolding hI ℂ n
  obtain ⟨d, hd⟩ := iw2 hI (n + 1)
  have sf := (hI ℂ n).1
  have sf' := (hI ℂ (n + 1)).1
  have : (μG ℂ (n + 1)).IsMulLeftInvariant := SchwartzFiniteDifferences.μG_left
  refine ⟨c * d, fun Φ u P α p q q' hP h1 h2 h3 hi => ?_⟩
  obtain ⟨C, C0, hC⟩ := kl0 hI Φ h1 h2 h3
  have G : ∀ g, God false (chC 0 u) P Φ g = c * ∫ t, ∫ Y : NP (n + 1) → ℂ,
      GodementIntegrand Φ u P t (φ (g, Y)) * ps true (SymplecticTransfer.supA (uN Y).val) ∂volume ∂νS ℂ n := fun g => by
    rw [(hc false _ _ α P Φ g (xc0 u) hP).2, mul_left_comm, ← integral_const_mul]
    congr 2; funext t
    simp only [K, ch0, ← integral_mul_const, ← integral_const_mul]
    congr 1; funext Y
    simp only [GodementIntegrand, φ, ArchimedeanWhittakerTheory.GodementGaugeCalculus.dt_mul_left_of_uniT (uniT_uN Y), Bool.not_false]; ring
  have Rm := (Rk_cont Φ u hP.cont).measurable
  set M : (Gc (n + 1) × (NP (n + 1) → ℂ)) × Gc n → ℝ≥0∞ := fun z => ENNReal.ofReal (gb p q (φ z.1)) * ‖GodementIntegrand Φ u P z.2 (φ z.1)‖ₑ with hM
  have φm : Measurable fun z : (Gc (n + 1) × (NP (n + 1) → ℂ)) × Gc n => (φ z.1, z.2) :=
    (φ_cont.measurable.comp measurable_fst).prodMk measurable_snd
  have gm : Measurable fun g : Gc (n + 1) => ENNReal.ofReal (gb p q g) := (continuous_twoSidedGauge p q).measurable.ennreal_ofReal
  have R1 : Measurable fun z : (Gc (n + 1) × (NP (n + 1) → ℂ)) × Gc n => GodementIntegrand Φ u P z.2 (φ z.1) := by
    simpa only [Function.comp_def] using Rm.comp φm
  have R2 : ∀ t, Measurable fun g => GodementIntegrand Φ u P t g := fun t => by
    simpa only [Function.comp_def] using Rm.comp (measurable_prodMk_right (y := t))
  have φ1 : Measurable fun z : (Gc (n + 1) × (NP (n + 1) → ℂ)) × Gc n => φ z.1 := φ_cont.measurable.comp measurable_fst
  have Mm : Measurable M := Measurable.mul (gm.comp φ1) R1.enorm
  have L : ∫⁻ z, ∫⁻ t, M (z, t) ∂νS ℂ n ∂(νS ℂ (n + 1)).prod volume < ∞ := by
    rw [lintegral_lintegral_swap (f := fun z t => M (z, t)) Mm.aemeasurable]
    refine (lintegral_mono (g := fun t => d * ENNReal.ofReal C * (ENNReal.ofReal (gb p q' t) * ‖P t‖ₑ)) fun t => ?_).trans_lt ?_
    · have m1 : Measurable fun g => ENNReal.ofReal (gb p q g) * ‖GodementIntegrand Φ u P t g‖ₑ := gm.mul (R2 t).enorm
      have e := lintegral_map (μ := (νS ℂ (n + 1)).prod volume) m1 φ_cont.measurable
      rw [hd, lintegral_smul_measure, ← lintegral_mul_left_eq_self _ (em t)] at e
      simp only [hM]
      rw [← e, ENNReal.smul_def, smul_eq_mul, mul_assoc, ← mul_assoc (ENNReal.ofReal C)]
      refine mul_le_mul_right (le_trans (le_of_eq ?_) (mul_le_mul_left (hC t) _)) _
      rw [mul_assoc, ← lintegral_mul_const' _ _ (by finiteness)]
      exact lintegral_congr fun x => by rw [Rk_em, enorm_mul, enorm_mul]; ring
    · rw [lintegral_const_mul' _ _ (by finiteness)]; exact ENNReal.mul_lt_top (by finiteness) hi
  refine ⟨?_, fun V Vm Vn ⟨B, hB⟩ => ?_⟩
  · rw [← lintegral_swap_three _ _ _ Mm] at L
    refine (lintegral_mono (g := fun g => c * ∫⁻ t, ∫⁻ Y, M ((g, Y), t) ∂volume ∂νS ℂ n) fun g => ?_).trans_lt ?_
    · simp only [hM, φ, twoSidedGauge_unipotent_mul p q (uniT_uN _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [G, enorm_mul, mul_left_comm]
      gcongr
      · simp [enorm]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono fun Y => le_of_eq ?_))
      rw [enorm_mul, ← ofReal_norm (ps _ _), ps_norm]; simp [φ]
    · rw [lintegral_const_mul' _ _ (by finiteness)]; exact ENNReal.mul_lt_top (by finiteness) L
  · have i : Integrable (fun z : (Gc (n + 1) × (NP (n + 1) → ℂ)) × Gc n => V (φ z.1) * GodementIntegrand Φ u P z.2 (φ z.1))
        (((νS ℂ (n + 1)).prod volume).prod (νS ℂ n)) :=
      int_of _ _ (Measurable.mul (Vm.comp φ1) R1) Mm (C := ENNReal.ofReal |B|) ENNReal.ofReal_ne_top
        (fun z => by rw [enorm_mul, hM, ← mul_assoc]; exact mul_le_mul_left (enorm_le_twoSidedGauge hB _) _) L
    have e1 : ∀ g, V g * God false (chC 0 u) P Φ g = c * ∫ t, ∫ Y : NP (n + 1) → ℂ,
        V (φ (g, Y)) * GodementIntegrand Φ u P t (φ (g, Y)) ∂volume ∂νS ℂ n := fun g => by
      rw [G, mul_left_comm, ← integral_const_mul]
      congr 2; funext t
      rw [← integral_const_mul]
      congr 1; funext Y
      rw [φ, Vn _ (uniT_uN Y)]; ring
    simp only [e1]
    rw [integral_const_mul, sw3 _ _ _ i, integral_integral_swap (f := fun z t => V (φ z) * GodementIntegrand Φ u P t (φ z)) i, ← integral_const_mul]
    congr 1; funext t
    have m1 : Measurable fun g => V g * GodementIntegrand Φ u P t g := Vm.mul (R2 t)
    have e := integral_map (μ := (νS ℂ (n + 1)).prod volume) φ_cont.measurable.aemeasurable m1.aestronglyMeasurable
    rw [hd, integral_smul_nnreal_measure, ← integral_mul_left_eq_self _ (em t)] at e
    rw [← e, GodementAdjointTransform]
    have e2 : ∀ x, V (em t * x) * GodementIntegrand Φ u P t (em t * x) = kx Φ u x * V (em t * x) * (P t * ab (dt t) (-1 / 2)) := fun x => by
      rw [Rk_em]; ring
    simp only [e2, integral_mul_const, NNReal.smul_def, Complex.real_smul]
    push_cast; ring
end CyclicBaseChange.I.PaddingHeightsGauge
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.I.PaddingHeightsGauge
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral
open SymplecticTransfer (rt UniT)
variable {n m : ℕ}
theorem em_ne {V : Fn (n + 1)} (hV : GodementSections.IsUnipotentEquivariant true V) {v : Gc n} (hv : UniT v) (g) : V (em v * g) = ps true (SymplecticTransfer.supA v.val) * V g :=
  (hV _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ hv) g).trans (by rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup])
theorem emb_cont (h : m ≤ n) : Continuous (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h : Gc m → Gc n) :=
  have c : Continuous fun g : Matrix (Fin m) (Fin m) ℂ => LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix n g := by unfold LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix; fun_prop
  Units.continuous_iff.2 ⟨c.comp Units.continuous_val, c.comp Units.continuous_coe_inv⟩
theorem measurable_godementAdjointTransform (c : ℝ≥0) (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (u : ℂ) {V : Fn (n + 1)} (hV : Measurable V) : Measurable (GodementAdjointTransform c Φ u V) := by
  have : SFinite (μG ℂ (n + 1)) := by unfold μG; infer_instance
  refine (measurable_const.mul (ab_cont _).measurable).mul (StronglyMeasurable.integral_prod_right'
    (f := fun z : Gc n × Gc (n + 1) => kx Φ u z.2 * V (em z.1 * z.2)) (Measurable.stronglyMeasurable ?_)).measurable
  exact ((continuous_godementKernel Φ u).measurable.comp measurable_snd).mul (hV.comp ((GaugeIntegrability₃.em_cont.comp continuous_fst).mul continuous_snd).measurable)
theorem unipotentEquivariant_godementAdjointTransform (c : ℝ≥0) (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (u : ℂ) {V : Fn (n + 1)} (hV : GodementSections.IsUnipotentEquivariant true V) : GodementSections.IsUnipotentEquivariant true (GodementAdjointTransform c Φ u V) := fun v hv t => by
  have e : ∀ x, kx Φ u x * V (em (v * t) * x) = ps true (SymplecticTransfer.supA v.val) * (kx Φ u x * V (em t * x)) := fun x => by
    rw [em_mul, mul_assoc, em_ne hV hv]; ring
  simp only [GodementAdjointTransform, e, integral_const_mul, ArchimedeanWhittakerTheory.GodementGaugeCalculus.dt_mul_left_of_uniT hv]; ring
theorem godementAdjointTransform_le_twoSidedGauge (hI : IwasawaMeasureFormula) (c : ℝ≥0) (Φ : SchwartzMatrixSpace ℂ n (n + 1)) {p q q' : ℝ} {u : ℂ} (h1 : 0 ≤ p + q') (h2 : q' < u.re) (h3 : u.re < q)
    {V : Fn (n + 1)} {B : ℝ} (hB : ∀ g, ‖V g‖ ≤ B * gb p q g) : ∃ C, ∀ t, ‖GodementAdjointTransform c Φ u V t‖ ≤ C * gb p q' t := by
  obtain ⟨C, C0, hC⟩ := kl0 hI Φ h1 h2 h3
  refine ⟨c * (|B| * C), fun t => ?_⟩
  have := twoSidedGauge_pos p q' t
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm, GodementAdjointTransform, enorm_mul, enorm_mul, mul_assoc, mul_assoc, mul_assoc,
    ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul C0]
  refine mul_le_mul' (by simp [enorm]) (le_trans ?_ (mul_le_mul_right (hC t) _))
  rw [← mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
  refine mul_le_mul_left ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)) _
  rw [enorm_mul, mul_left_comm]
  exact mul_le_mul_right (enorm_le_twoSidedGauge hB _) _
theorem hint (hI : IwasawaMeasureFormula) (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ Integrable (fun x : Gc n => hM x ^ (-D)) (μG ℂ n) := by
  obtain ⟨D, hD⟩ := SchwartzFiniteDifferences₂.base_int (𝕜 := ℂ) (m := n) hI
  refine ⟨D + n * |(-(2 * n) : ℝ)|, by positivity, (hD.const_mul (2 ^ D * (n.factorial : ℝ) ^ |(-(2 * n) : ℝ)|)).mono'
    (matrixHeight_continuous.rpow_const fun x => .inl (hM_pos x).ne').aestronglyMeasurable (.of_forall fun x => ?_)⟩
  have p := hM_pos x; have p1 := hM_ge x; have d := norm_det_pos₄ x
  have a := norm_det_rpow_le_matrixHeight x (-(2 * n))
  have b : ‖EuclideanFourierIntegrals.mv x‖ ≤ hM x := (pi_norm_le_iff_of_nonneg p.le).2 fun i => (pi_norm_le_iff_of_nonneg p.le).2 fun j => norm_entry_le_matrixHeight x i j
  have b2 : (1 + ‖EuclideanFourierIntegrals.mv x‖) ^ D ≤ 2 ^ D * hM x ^ D := by rw [← mul_pow]; gcongr; linarith
  have e : ‖dt x‖ ^ (dk ℂ * n) = (‖dt x‖ ^ (-(2 * n) : ℝ))⁻¹ := by
    rw [Real.rpow_neg d.le, inv_inv, ← Real.rpow_natCast]; push_cast; rw [dk2]
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg p.le, Real.rpow_add p, Real.rpow_natCast, e, SchwartzFiniteDifferences₂.ph0, ← mul_inv,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact (mul_le_mul b2 a (by positivity) (by positivity)).trans (le_of_eq (by ring))
def wt (w : Fn m) (n : ℕ) (t : Gc m) : ℂ := w t * ab (dt t) (-(((n : ℂ) - m) / 2))
theorem wt_succ (w : Fn m) (n : ℕ) (t) : wt w (n + 1) t = wt w n t * ab (dt t) (-1 / 2) := by
  rw [wt, wt, mul_assoc, ← SchwartzFiniteDifferences.ab_add (SchwartzFiniteDifferences.glDet_ne_zero₃ t)]; congr 2; push_cast; ring
def GaugeMajorant (h : m ≤ n) (w : Fn m) (p q δ η : ℝ) (k : ℂ) (x : Gc n) (H : ℝ) (t : Gc m) : ℝ :=
  ‖k‖ * ‖dt x‖ ^ (2 * δ) * H ^ η * (gb p q (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * x) * ‖wt w n t‖)
theorem measurable_gaugeMajorant (h : m ≤ n) {w : Fn m} (hw : Continuous w) (p q δ η : ℝ) {Y : Type} [MeasurableSpace Y] {X : Y → Gc n} {κ : Y → ℂ} {H : Y → ℝ}
    (mX : Measurable X) (mκ : Measurable κ) (mH : Measurable H) :
    Measurable fun z : Y × Gc m => ENNReal.ofReal (GaugeMajorant h w p q δ η (κ z.1) (X z.1) (H z.1) z.2) :=
  ((((mκ.comp measurable_fst).norm.mul (((GaugeIntegrability₃.continuous_norm_glDet.measurable.comp mX).comp measurable_fst).pow_const _)).mul
    ((mH.comp measurable_fst).pow_const _)).mul (((continuous_twoSidedGauge p q).measurable.comp (((emb_cont h).measurable.comp measurable_snd).mul
    (mX.comp measurable_fst))).mul ((hw.mul (ab_cont _)).measurable.comp measurable_snd).norm)).ennreal_ofReal
structure Dat (h : m ≤ n) (w : Fn m) (P : Fn n) (α' η q ρ : ℝ) {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (X : Y → Gc n)
    (κ : Y → ℂ) (H : Y → ℝ) : Prop where
  sf : SFinite ν
  mX : Measurable X
  mκ : Measurable κ
  mH : Measurable H
  h1 : ∀ y, 1 ≤ H y ∧ hM (X y) ≤ H y
  c : Integrable (fun y => ‖κ y‖ * H y ^ (-ρ)) ν
  a' : ∀ p, α' < p → ∫⁻ g, ENNReal.ofReal (gb p q g) * ‖P g‖ₑ ∂νS ℂ n < ∞
  a : ∀ p δ, α' < p → |δ| ≤ 2 * η → ∫⁻ y, ∫⁻ t, ENNReal.ofReal (GaugeMajorant h w p q δ η (κ y) (X y) (H y) t) ∂νS ℂ m ∂ν < ∞
  b : ∀ p, α' < p → ∀ V : Fn n, Measurable V → GodementSections.IsUnipotentEquivariant true V → (∃ C, ∀ g, ‖V g‖ ≤ C * gb p q g) →
    ∫ g, V g * P g ∂νS ℂ n = ∫ y, κ y * ∫ t, V (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * X y) * wt w n t ∂νS ℂ m ∂ν
theorem lintegral_twoSidedGauge_mul_whittaker_lt_top {w : Fn m} {α' p q : ℝ} (hw : WhittakerWithSharpGauge false α' w) (hp : α' < p) (hq : α' < q) :
    ∫⁻ g, ENNReal.ofReal (gb p q g) * ‖w g‖ₑ ∂νS ℂ m < ∞ := by
  have h0 : α' < min p q := lt_min hp hq
  have h1 := min_le_left p q; have h2 := min_le_right p q
  obtain ⟨A, A0, hA⟩ := SchwartzFiniteDifferences₂.whittaker_norm_le_gauge hw (β := (α' + min p q) / 2) (by linarith) 0
  refine (GaugeIntegrability₃.nu_le (GaugeIntegrability₃.fcont _) (GaugeIntegrability₃.int_f (δ := min p q - α') (by linarith)) (fun _ => (Real.exp_pos _).le) A0
    fun t k hk => ?_).trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (twoSidedGauge_pos _ _ _).le]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hA _) (twoSidedGauge_pos _ _ _).le).trans ?_)
  rw [twoSidedGauge_diagonal_mul_unitary p q t hk, GaugeTorusIntegral.gauge_dg _ _ t hk, ← Real.exp_sum, mul_assoc A, ← Real.exp_add, mul_left_comm]
  simp only [pow_zero, inv_one, Finset.prod_const_one, mul_one, ← Real.exp_add, dk2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (Finset.sum_le_sum fun a _ => ?_)) A0
  rw [GaugeIntegrability₃.rho_re]
  have := min_le_left (p * t a) (-(q * t a)); have := min_le_right (p * t a) (-(q * t a))
  rcases le_total 0 (t a) with h | h
  · rw [abs_of_nonneg h]; nlinarith [mul_nonneg h (sub_nonneg.2 h2)]
  · rw [abs_of_nonpos h]; nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 h1)]
theorem base {w : Fn m} {α' q : ℝ} (η : ℝ) (hw : WhittakerWithSharpGauge false α' w) (hq : α' < q) :
    Dat le_rfl w w α' η q 0 (Measure.dirac ()) (fun _ => 1) (fun _ => 1) (fun _ => hM (1 : Gc m)) := by
  have e : wt w m = w := funext fun t => by simp [wt, ab_0]
  refine ⟨inferInstance, measurable_const, measurable_const, measurable_const, fun _ => ⟨hM_ge _, le_rfl⟩, integrable_const _,
    fun p hp => lintegral_twoSidedGauge_mul_whittaker_lt_top hw hp hq, fun p δ hp _ => ?_, fun p _ V _ _ _ => by simp [e, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self]⟩
  have := hM_pos (1 : Gc m)
  simp only [lintegral_dirac, GaugeMajorant, e, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self, mul_one]
  simp only [ENNReal.ofReal_mul (show 0 ≤ ‖(1 : ℂ)‖ * ‖dt (1 : Gc m)‖ ^ (2 * δ) * hM (1 : Gc m) ^ η by positivity),
    ENNReal.ofReal_mul (twoSidedGauge_pos _ _ _).le, ofReal_norm]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_twoSidedGauge_mul_whittaker_lt_top hw hp hq)
theorem step (hI : IwasawaMeasureFormula) (n : ℕ) : ∃ γ : ℝ, 0 ≤ γ ∧ ∀ (h : m ≤ n) (w : Fn m) (P : Fn n) (α α' η q q' ρ : ℝ) (Φ : SchwartzMatrixSpace ℂ n (n + 1)) (u : ℂ)
    (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) X κ H, Continuous w → WhittakerWithSharpGauge false α P → 0 ≤ α' → 0 ≤ q' → 0 ≤ η → 0 ≤ ρ →
    q' + (n + 4) * η < u.re → u.re + (n + 4) * η < q → Dat h w P α' η q' ρ ν X κ H →
    ∃ (ν' : Measure (Y × Gc (n + 1))), ∃ X' κ' H',
      Dat (h.trans n.le_succ) w (God false (chC 0 u) P Φ) α' η q (ρ + γ * (1 + ‖u‖)) ν' X' κ' H' := by
  obtain ⟨c, hc⟩ := one hI n
  obtain ⟨D, D0, hD⟩ := hint hI (n + 1)
  have sG : SFinite (μG ℂ (n + 1)) := by unfold μG; infer_instance
  have sm := (hI ℂ m).1
  refine ⟨n + D + ((n + 1 : ℕ) : ℝ) * (n + 2), by positivity, fun h w P α α' η q q' ρ Φ u Y _ ν X κ H hw hP a0 q0 η0 ρ0 h2 h3 d => ?_⟩
  have sf := d.sf
  have nη : 0 ≤ (n : ℝ) * η := by positivity
  set X' : Y × Gc (n + 1) → Gc (n + 1) := fun z => em (X z.1) * z.2 with hX
  set κ' : Y × Gc (n + 1) → ℂ := fun z => c * κ z.1 * ab (dt (X z.1)) (-1 / 2) * kx Φ u z.2 with hκ
  set H' : Y × Gc (n + 1) → ℝ := fun z => H z.1 * (3 * hM z.2) with hH
  have mX : Measurable X' := ((GaugeIntegrability₃.em_cont.measurable.comp d.mX).comp measurable_fst).mul measurable_snd
  have mκ : Measurable κ' := ((measurable_const.mul (d.mκ.comp measurable_fst)).mul
    (((ab_cont _).measurable.comp d.mX).comp measurable_fst)).mul ((continuous_godementKernel Φ u).measurable.comp measurable_snd)
  have mH : Measurable H' := (d.mH.comp measurable_fst).mul ((continuous_const.mul matrixHeight_continuous).measurable.comp measurable_snd)
  have H1 : ∀ z, 1 ≤ H' z := fun z => one_le_mul_of_one_le_of_one_le (d.h1 z.1).1 (by linarith [hM_ge z.2])
  have eX : ∀ t z, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (h.trans n.le_succ) t * X' z = em (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * X z.1) * z.2 := fun t z => by
    rw [em_mul, mul_assoc, GodementSections.em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb]
  have o := fun p (hp : α' < p) => hc Φ u P α p q q' hP (by linarith) (by linarith) (by linarith) (d.a' p hp)
  have A : ∀ p δ, α' < p → |δ| ≤ 2 * η → ∫⁻ z, ∫⁻ t, ENNReal.ofReal (GaugeMajorant (h.trans n.le_succ) w p q δ η (κ' z) (X' z) (H' z) t)
      ∂νS ℂ m ∂ν.prod (μG ℂ (n + 1)) < ∞ := fun p δ hp hδ => by
    obtain ⟨δ1, δ2⟩ := abs_le.1 hδ
    obtain ⟨C, C0, hC⟩ := kl hI Φ (p := p) (q := q) (q' := q') (ν := u.re + δ) η0 (by linarith) (by linarith) (by linarith)
    rw [← lintegral_swap_three _ _ _ (measurable_gaugeMajorant _ hw p q δ η mX mκ mH)]
    refine (lintegral_mono (g := fun y => ENNReal.ofReal (c * C) * ∫⁻ t, ENNReal.ofReal (GaugeMajorant h w p q' δ η (κ y) (X y) (H y) t) ∂νS ℂ m)
      fun y => ?_).trans_lt ?_
    · simp only
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun t => ?_
      set T := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * X y with hT
      have H0 : 0 < H y := one_pos.trans_le (d.h1 y).1
      set F := c * ‖κ y‖ * ‖dt (X y)‖ ^ (2 * δ) * H y ^ η * ‖wt w n t‖ * ‖dt T‖⁻¹ with hF
      have F0 : 0 ≤ F := by positivity
      have e : ∀ x, ENNReal.ofReal (GaugeMajorant (h.trans n.le_succ) w p q δ η (κ' (y, x)) (X' (y, x)) (H' (y, x)) t) =
          ENNReal.ofReal F * ENNReal.ofReal (Kx Φ p q (u.re + δ) η T x) := fun x => by
        have := hM_pos x
        rw [← ENNReal.ofReal_mul F0, GaugeMajorant, eX, Kx, hF, wt_succ, show 2 * (u.re + δ + n / 2) = 2 * (u.re + n / 2) + 2 * δ by ring,
          Real.rpow_add (norm_det_pos₄ x)]
        simp only [hX, hκ, hH, hT, norm_mul, norm_absDet_neg_half, norm_godementKernel, SchwartzFiniteDifferences.determinant_mul_eq_mul, det_blockEmbedding₂, det_embedding_of_le, Complex.norm_real, NNReal.norm_eq,
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Real.mul_rpow H0.le (show 0 ≤ 3 * hM x by positivity), mul_inv]
        congr 1; ring
      simp only [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (hC T) _).trans (le_of_eq ?_)
      have := norm_det_pos₄ T
      rw [← ENNReal.ofReal_mul F0, ← ENNReal.ofReal_mul (by positivity), GaugeMajorant, hF, ← hT]
      congr 1; field_simp
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (d.a p δ hp hδ)
  refine ⟨ν.prod (μG ℂ (n + 1)), X', κ', H', inferInstance, mX, mκ, mH, fun z => ⟨H1 z, ?_⟩, ?_, fun p hp => (o p hp).1, A,
    fun p hp V Vm Vn ⟨B, hB⟩ => ?_⟩
  · have := matrixHeight_blockEmbedding_le (X z.1); have := (d.h1 z.1).2; have := hM_pos z.2
    exact (matrixHeight_submultiplicative _ _).trans (by simp only [hH]; nlinarith)
  · obtain ⟨C, hC⟩ := schwartz_norm_le_of_le_mul_norm Φ 0 0
    set e := 2 * (u.re + n / 2)
    have he : |e| ≤ (n + 2) * (1 + ‖u‖) := by
      have := abs_le.1 (Complex.abs_re_le_norm u)
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg u)
      rw [abs_le]; constructor <;> simp only [e] <;> nlinarith
    refine ((d.c.mul_prod hD).const_mul (c * n.factorial * (|C| * ((n + 1).factorial : ℝ) ^ |e|))).mono'
      (mκ.norm.mul (mH.pow_const _)).aestronglyMeasurable (.of_forall fun z => ?_)
    have H0 := (d.h1 z.1).1; have p := hM_ge z.2; have u0 := norm_nonneg u
    set r := ρ + (n + D + ((n + 1 : ℕ) : ℝ) * (n + 2)) * (1 + ‖u‖) with hr
    have r1 : (n + 1 : ℕ) * |e| ≤ ((n + 1 : ℕ) : ℝ) * (n + 2) * (1 + ‖u‖) := by rw [mul_assoc]; gcongr
    have r0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * |e| := by positivity
    have r2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) u0
    have r3 := mul_nonneg D0 u0
    have r4 := Nat.cast_nonneg (α := ℝ) n
    have a1 : ‖dt (X z.1)‖⁻¹ * H z.1 ^ (-r) ≤ n.factorial * H z.1 ^ (-ρ) := by
      have := norm_det_rpow_le_matrixHeight (X z.1) (-1)
      rw [Real.rpow_neg_one, abs_neg, abs_one, Real.rpow_one, mul_one] at this
      have := hM_pos (X z.1)
      calc _ ≤ n.factorial * H z.1 ^ (n : ℝ) * H z.1 ^ (-r) := by
            gcongr; refine le_trans ‹_› ?_; gcongr; exact (d.h1 z.1).2
        _ ≤ _ := by
            rw [mul_assoc, ← Real.rpow_add (by linarith)]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le H0 (by linarith)) (by positivity)
    have a2 : ‖kx Φ u z.2‖ * (3 * hM z.2) ^ (-r) ≤ |C| * ((n + 1).factorial : ℝ) ^ |e| * hM z.2 ^ (-D) := by
      have f : ‖Φ (hy 1 0 z.2)‖ ≤ |C| := by simpa using (hC _ 0 le_rfl (by simp)).trans (by simpa using le_abs_self C)
      calc _ ≤ |C| * (((n + 1).factorial : ℝ) ^ |e| * hM z.2 ^ ((n + 1 : ℕ) * |e|)) * hM z.2 ^ (-r) := by
            rw [norm_godementKernel]
            exact mul_le_mul (mul_le_mul f (norm_det_rpow_le_matrixHeight _ _) (by positivity) (abs_nonneg _))
              (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) (by positivity) (by positivity)
        _ ≤ _ := by
            rw [← mul_assoc, mul_assoc, ← Real.rpow_add (by linarith)]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le p (by linarith)) (by positivity)
    have := mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 (by positivity) (by positivity)) (show 0 ≤ c * ‖κ z.1‖ by positivity)
    rw [Real.norm_of_nonneg (by have := H1 z; positivity)]
    simp only [hκ, hH, norm_mul, norm_absDet_neg_half, Complex.norm_real, NNReal.norm_eq,
      Real.mul_rpow (zero_le_one.trans H0) (show 0 ≤ 3 * hM z.2 by positivity)]
    linarith
  · rw [(o p hp).2 V Vm Vn ⟨B, hB⟩, d.b p hp _ (measurable_godementAdjointTransform c Φ u Vm) (unipotentEquivariant_godementAdjointTransform c Φ u Vn)
      (godementAdjointTransform_le_twoSidedGauge hI c Φ (q := q) (by linarith) (by linarith) (by linarith) hB)]
    have i : Integrable (fun z : (Y × Gc (n + 1)) × Gc m => κ' z.1 * (V (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (h.trans n.le_succ) z.2 * X' z.1) * wt w (n + 1) z.2))
        ((ν.prod (μG ℂ (n + 1))).prod (νS ℂ m)) :=
      int_of _ _ ((mκ.comp measurable_fst).mul ((Vm.comp (((emb_cont _).measurable.comp measurable_snd).mul (mX.comp measurable_fst))).mul
        ((hw.mul (ab_cont _)).measurable.comp measurable_snd))) (measurable_gaugeMajorant _ hw p q 0 η mX mκ mH) (C := ENNReal.ofReal |B|) ENNReal.ofReal_ne_top
        (fun z => by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (abs_nonneg _), GaugeMajorant, mul_zero, Real.rpow_zero, mul_one, norm_mul (κ' z.1), norm_mul (V _)]
          have g := twoSidedGauge_pos p q (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (h.trans n.le_succ) z.2 * X' z.1)
          have := (hB (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (h.trans n.le_succ) z.2 * X' z.1)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) g.le)
          have k := Real.one_le_rpow (H1 z.1) η0
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ (‖κ' z.1‖ * H' z.1 ^ η) * (|B| * gb p q (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (h.trans n.le_succ) z.2 * X' z.1) * ‖wt w (n + 1) z.2‖) := by
                gcongr; exact le_mul_of_one_le_right (norm_nonneg _) k
            _ = _ := by ring) (A p 0 hp (by simpa))
    simp only [← integral_const_mul]
    rw [← sw3 _ _ _ i]
    congr 1; funext y; congr 1; funext t
    simp only [GodementAdjointTransform, eX, hκ, wt_succ, SchwartzFiniteDifferences.determinant_mul_eq_mul, det_embedding_of_le, SchwartzFiniteDifferences.ab_mul, ← integral_const_mul, ← integral_mul_const]
    congr 1; funext x; ring
end CyclicBaseChange.I.PaddingHeightsGauge
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.I.PaddingHeightsGauge
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral
open SymplecticTransfer (rt UniT)
variable {n m : ℕ}
open Real in
theorem V_bd {W : Fn (n + 1)} {α β σ q : ℝ} (hW : WhittakerWithSharpGauge true α W) (a0 : 0 ≤ α) (hβ : α < β) (h : 0 ≤ σ - β + q) :
    ∃ C, 0 ≤ C ∧ ∀ g : Gc n, ‖W (em g)‖ * ‖dt g‖ ^ (2 * (σ - 1 / 2)) ≤ C * gb (σ - β) q g := by
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * β + 2 * (σ - β + q))
  obtain ⟨A, A0, hA⟩ := SchwartzFiniteDifferences₂.whittaker_norm_le_gauge hW hβ N
  refine ⟨A, A0, fun g => ?_⟩
  obtain ⟨u, hu, t, k, hk, rfl⟩ := exists_iwasawa_decomposition_dg g
  rw [em_mul, em_ne hW.ne hu, norm_mul, ps_norm, one_mul, twoSidedGauge_unipotent_mul _ _ hu, ArchimedeanWhittakerTheory.GodementGaugeCalculus.dt_mul_left_of_uniT hu, GaugeIntegrability₃.norm_det_expDiagonal_mul_rpow t hk, twoSidedGauge_diagonal_mul_unitary _ _ t hk]
  refine (mul_le_mul_of_nonneg_right ((hA _).trans (mul_le_mul_of_nonneg_left (GaugeIntegrability₃.gauge_blockEmbed_expDiagonal_mul_le β N t hk) A0)) (by positivity)).trans ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, exp_sum]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun a _ => by have := GaugeIntegrability₃.maxExp_pos (t a); positivity) fun a _ => ?_) A0
  have e : GaugeIntegrability₃.mx (t a) = exp |t a| := by rw [GaugeIntegrability₃.mx, ← exp_neg, ← exp_monotone.map_max]; rfl
  rw [e, ← exp_mul, dk2]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inv_one_add_exp_pow_le N (t a)) (by positivity)) (by positivity)).trans ?_
  simp only [← exp_add, exp_le_exp]
  rcases le_total 0 (t a) with h' | h'
  · rw [abs_of_nonneg h', max_eq_left h', min_eq_right (by nlinarith [mul_nonneg h h'])]
    nlinarith [mul_nonneg h' (sub_nonneg.2 hN)]
  · rw [abs_of_nonpos h', max_eq_right h', min_eq_left (by nlinarith [mul_nonneg h (neg_nonneg.2 h')])]
    nlinarith
theorem whittaker_gauge_mono {b α β} {W : Fn n} (h : WhittakerWithSharpGauge b α W) (hβ : α ≤ β) : WhittakerWithSharpGauge b β W := ⟨h.cont, h.ne, fun ε hε N => by
  obtain ⟨A, -, hA⟩ := SchwartzFiniteDifferences₂.whittaker_norm_le_gauge h (β := β + ε) (by linarith) N
  exact ⟨A, hA⟩⟩
theorem ind (hI : IwasawaMeasureFormula) (m d : ℕ) : ∃ γ : ℝ, 0 ≤ γ ∧ ∀ (w : Fn m) (α' η : ℝ) (u : ℕ → ℂ) (Φ : Tw ℂ) (q : ℕ → ℝ), WhittakerWithSharpGauge false α' w → 0 ≤ α' →
    0 ≤ η → α' < q 0 → (∀ i < d, q i + ((m + i : ℕ) + 4) * η < (u i).re ∧ (u i).re + ((m + i : ℕ) + 4) * η < q (i + 1)) →
    α' < q d ∧ WhittakerWithSharpGauge false (q d) (unramifiedPadding u w (fun j => Φ j) d) ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y), ∃ X κ H ρ, 0 ≤ ρ ∧
      ρ ≤ γ * (1 + ∑ j ∈ Finset.range d, ‖u j‖) ∧ Dat (Nat.le_add_right m d) w (unramifiedPadding u w (fun j => Φ j) d) α' η (q d) ρ ν X κ H := by
  induction d with
  | zero => exact ⟨0, le_rfl, fun w α' η u Φ q hw a0 η0 h0 _ => ⟨h0, whittaker_gauge_mono hw h0.le, Unit, inferInstance, _, _, _, _, 0, le_rfl,
      by simp, base η hw h0⟩⟩
  | succ d ih =>
    obtain ⟨γ, γ0, ih⟩ := ih
    obtain ⟨γ', γ0', st⟩ := step (m := m) hI (m + d)
    refine ⟨γ + γ', by positivity, fun w α' η u Φ q hw a0 η0 h0 hq => ?_⟩
    obtain ⟨h1, hP, Y, _, ν, X, κ, H, ρ, ρ0, ρ1, D⟩ := ih w α' η u Φ q hw a0 η0 h0 fun i hi => hq i (by omega)
    obtain ⟨h2, h3⟩ := hq d d.lt_succ_self
    have : 0 ≤ (((m + d : ℕ) : ℝ) + 4) * η := by positivity
    obtain ⟨ν', X', κ', H', D'⟩ := st _ w _ _ α' η (q (d + 1)) (q d) ρ (Φ (m + d)) (u d) Y _ ν X κ H hw.cont hP a0 (by linarith) η0 ρ0 h2 h3 D
    have s0 : 0 ≤ ∑ j ∈ Finset.range d, ‖u j‖ := by positivity
    refine ⟨by linarith, Wh_God_of_Wh hI (xc0 _) (abs_le.2 ⟨by linarith, by linarith⟩) (whittaker_gauge_mono hP (by linarith)) _, _, inferInstance,
      ν', X', κ', H', _, by positivity, ?_, D'⟩
    rw [Finset.sum_range_succ]
    nlinarith [mul_nonneg γ0 (norm_nonneg (u d)), mul_nonneg γ0' s0]
theorem rp2 {x a b e : ℝ} (hx : 0 < x) (h1 : a ≤ e) (h2 : e ≤ b) : x ^ e ≤ x ^ a + x ^ b := by
  have := Real.rpow_pos_of_pos hx a; have := Real.rpow_pos_of_pos hx b
  rcases le_total 1 x with h | h
  · linarith [Real.rpow_le_rpow_of_exponent_le h h2]
  · linarith [Real.rpow_le_rpow_of_exponent_ge hx h h1]
theorem pw {a b σ σ' e e' : ℝ} (ha : 0 < a) (hb : 0 < b) (h : e = e' + 2 * σ - 1) :
    a⁻¹ * (a * a) ^ σ' * b ^ e = a ^ (2 * (σ' - σ)) * (b * a) ^ (2 * (σ - 1 / 2)) * b ^ e' := by
  rw [← Real.rpow_neg_one]
  simp only [Real.rpow_def_of_pos, ha, hb, mul_pos, Real.log_mul ha.ne' ha.ne', Real.log_mul hb.ne' ha.ne', ← Real.exp_add, h]
  congr 1; ring
theorem ab2 (x : Gc n) (s : ℂ) : ((‖dt x‖ * ‖dt x‖ : ℝ) : ℂ) ^ s = ab (dt x) s := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), ← Complex.cpow_add _ _ (by simpa using SchwartzFiniteDifferences.glDet_ne_zero₃ x), ab]
  congr 1; simp [dk, Complex.finrank_real_complex]; ring
section
variable {h : m ≤ n} {w : Fn m} {P : Fn n} {α α' η q ρ : ℝ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {X : Y → Gc n}
  {κ : Y → ℂ} {H : Y → ℝ} {W : Fn (n + 1)}
theorem whittaker_embed_le_gauge (hW : WhittakerWithSharpGauge true α W) (a0 : 0 ≤ α) (a0' : 0 ≤ α') (q0 : 0 ≤ q) {σ : ℝ} (hσ : α + α' < σ) :
    ∃ p C, α' < p ∧ 0 ≤ C ∧ ∀ g : Gc n, ‖W (em g)‖ * ‖dt g‖ ^ (2 * (σ - 1 / 2)) ≤ C * gb p q g := by
  obtain ⟨C, hC⟩ := V_bd (σ := σ) (q := q) (β := (σ + α - α') / 2) hW a0 (by linarith) (by linarith)
  exact ⟨_, C, by linarith, hC⟩
theorem hol (D : Dat h w P α' η q ρ ν X κ H) (hP : Continuous P) (hW : WhittakerWithSharpGauge true α W) (a0 : 0 ≤ α) (a0' : 0 ≤ α') (q0 : 0 ≤ q) :
    DifferentiableOn ℂ (fun s => AdjacentRankRankinSelbergIntegral s W P) {s | α + α' < s.re} := by
  have c1 : Continuous fun g : Gc n => W (em g) * P g := (hW.cont.comp GaugeIntegrability₃.em_cont).mul hP
  have i : ∀ σ, α + α' < σ → Integrable (fun g : Gc n => ‖W (em g) * P g‖ * ‖dt g‖ ^ (2 * (σ - 1 / 2))) (νS ℂ n) := fun σ hσ => by
    obtain ⟨p, C, hp, C0, hC⟩ := whittaker_embed_le_gauge hW a0 a0' q0 hσ
    refine ⟨(c1.norm.mul (GaugeIntegrability₃.continuous_norm_glDet.rpow_const fun h => .inl (GaugeIntegrability₃.norm_glDet_ne_zero h))).aestronglyMeasurable,
      (lintegral_mono (g := fun g => ENNReal.ofReal C * (ENNReal.ofReal (gb p q g) * ‖P g‖ₑ)) fun g => ?_).trans_lt ?_⟩
    · simp only
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (twoSidedGauge_pos _ _ _).le, ← ENNReal.ofReal_mul C0, Real.norm_of_nonneg (by positivity),
        norm_mul, mul_right_comm, ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hC g) (norm_nonneg _))
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (D.a' p hp)
  refine ArchimedeanWhittakerTheory.holInt (isOpen_lt continuous_const Complex.continuous_re) (fun s g => W (em g) * P g * ab (dt g) (s - 1 / 2))
    (.of_forall fun g => Differentiable.differentiableOn ?_) (fun s _ => (c1.mul (ab_cont _)).aestronglyMeasurable) fun s₀ hs => ?_
  · exact (differentiable_const _).mul (((differentiable_id.sub_const _).const_mul _).const_cpow (.inl (by simpa using SchwartzFiniteDifferences.glDet_ne_zero₃ g)))
  · have hs' : α + α' < s₀.re := hs
    refine ⟨{s | (α + α' + s₀.re) / 2 < s.re} ∩ {s | s.re < s₀.re + 1}, ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨show (α + α' + s₀.re) / 2 < s₀.re by linarith, show s₀.re < s₀.re + 1 by linarith⟩, _,
      (i ((α + α' + s₀.re) / 2) (by linarith)).add (i (s₀.re + 1) (by linarith)), .of_forall fun g s ⟨h1, h2⟩ => ?_⟩
    have h1 : (α + α' + s₀.re) / 2 < s.re := h1
    have h2 : s.re < s₀.re + 1 := h2
    rw [norm_mul, norm_abs_det_cpow, Pi.add_apply, ← mul_add]
    have e : (s - 1 / 2).re = s.re - 1 / 2 := by simp
    exact mul_le_mul_of_nonneg_left (rp2 (norm_det_pos₄ g) (by linarith) (by linarith)) (norm_nonneg _)
theorem zeta_integral_representation (D : Dat h w P α' η q ρ ν X κ H) (hW : WhittakerWithSharpGauge true α W) (a0 : 0 ≤ α) (a0' : 0 ≤ α') (q0 : 0 ≤ q) (s : ℂ) (hs : α + α' < s.re) :
    AdjacentRankRankinSelbergIntegral s W P = ∫ y, κ y * ab (dt (X y)) (-1 / 2) * ((‖dt (X y)‖ * ‖dt (X y)‖ : ℝ) : ℂ) ^ s *
      PsiM (h.trans n.le_succ) s (rt (em (X y)) W) w ∂ν := by
  obtain ⟨p, C, hp, C0, hC⟩ := whittaker_embed_le_gauge hW a0 a0' q0 hs
  have e : (s - 1 / 2).re = s.re - 1 / 2 := by simp
  have := D.b p hp (fun g => W (em g) * ab (dt g) (s - 1 / 2)) ((hW.cont.comp GaugeIntegrability₃.em_cont).mul (ab_cont _)).measurable
    (fun v hv t => by simp only [ArchimedeanWhittakerTheory.GodementGaugeCalculus.dt_mul_left_of_uniT hv]; rw [em_mul, em_ne hW.ne hv, mul_assoc])
    ⟨C, fun g => by rw [norm_mul, norm_abs_det_cpow, e]; exact hC g⟩
  simp only [AdjacentRankRankinSelbergIntegral, mul_right_comm _ (P _)]
  rw [this]
  congr 1; funext y
  rw [ab2, mul_assoc, mul_assoc, ← mul_assoc (ab _ _), ← SchwartzFiniteDifferences.ab_add (SchwartzFiniteDifferences.glDet_ne_zero₃ _), PsiM, ← integral_const_mul (ab _ _)]
  congr 2; funext t
  have e2 : ab (dt t) (s - ((n.succ : ℂ) - m) / 2) = ab (dt t) (s - 1 / 2) * ab (dt t) (-(((n : ℂ) - m) / 2)) := by
    rw [← SchwartzFiniteDifferences.ab_add (SchwartzFiniteDifferences.glDet_ne_zero₃ _)]; congr 1; push_cast; ring
  rw [e2, wt, em_mul, SchwartzFiniteDifferences.determinant_mul_eq_mul, det_embedding_of_le, SchwartzFiniteDifferences.ab_mul, GodementSections.em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb, show -1 / 2 + s = s - 1 / 2 by ring, SymplecticTransfer.rt]
  ring
theorem fin1 (D : Dat h w P α' η q ρ ν X κ H) (hW : WhittakerWithSharpGauge true α W) (a0 : 0 ≤ α) (a0' : 0 ≤ α') (q0 : 0 ≤ q) {σ σ' : ℝ} (hs : α + α' < σ)
    (hδ : |σ' - σ| ≤ 2 * η) : ∫⁻ y, ENNReal.ofReal (‖κ y * ab (dt (X y)) (-1 / 2)‖ * (‖dt (X y)‖ * ‖dt (X y)‖) ^ σ' * (3 * H y) ^ η) *
      SM' (h.trans n.le_succ) σ (rt (em (X y)) W) w ∂ν < ∞ := by
  obtain ⟨p, C, hp, C0, hC⟩ := whittaker_embed_le_gauge hW a0 a0' q0 hs
  refine (lintegral_mono (g := fun y => ENNReal.ofReal (3 ^ η * C) *
    ∫⁻ t, ENNReal.ofReal (GaugeMajorant h w p q (σ' - σ) η (κ y) (X y) (H y) t) ∂νS ℂ m) fun y => ?_).trans_lt ?_
  · simp only [SM', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    have H0 : 0 < H y := one_pos.trans_le (D.h1 y).1
    have k := hC (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * X y)
    rw [em_mul, SchwartzFiniteDifferences.determinant_mul_eq_mul, det_embedding_of_le, norm_mul, GodementSections.em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb] at k
    have e := pw (σ := σ) (σ' := σ') (e := 2 * ((σ : ℂ) - ((n.succ : ℂ) - m) / 2).re) (e' := 2 * (-(((n : ℂ) - m) / 2)).re)
      (norm_det_pos₄ (X y)) (norm_det_pos₄ t) (by simp; ring)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), GaugeMajorant, wt, SymplecticTransfer.rt,
      Real.mul_rpow three_pos.le H0.le]
    simp only [norm_mul, norm_absDet_neg_half, norm_abs_det_cpow t]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left k (show 0 ≤ ‖κ y‖ * (3 ^ η * H y ^ η) * ‖w t‖ * ‖dt (X y)‖ ^ (2 * (σ' - σ)) *
      ‖dt t‖ ^ (2 * (-(((n : ℂ) - m) / 2)).re) by positivity)
    linear_combination this + (‖κ y‖ * (3 ^ η * H y ^ η) * ‖w t‖ * ‖W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (h.trans n.le_succ) t * em (X y))‖) * e
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (D.a p _ hp hδ)
theorem fin2 (D : Dat h w P α' η q ρ ν X κ H) (ρ0 : 0 ≤ ρ) {σ' r : ℝ} (hr : ρ + n * |2 * σ' - 1| ≤ r) :
    Integrable (fun y => ‖κ y * ab (dt (X y)) (-1 / 2)‖ * (‖dt (X y)‖ * ‖dt (X y)‖) ^ σ' * (3 * H y) ^ (-r)) ν := by
  have md : Measurable fun y => ‖dt (X y)‖ := GaugeIntegrability₃.continuous_norm_glDet.measurable.comp D.mX
  refine (D.c.const_mul ((n.factorial : ℝ) ^ |2 * σ' - 1|)).mono' (((D.mκ.mul ((ab_cont _).measurable.comp D.mX)).norm.mul
    ((md.mul md).pow_const _)).mul ((D.mH.const_mul 3).pow_const _)).aestronglyMeasurable (.of_forall fun y => ?_)
  obtain ⟨H1, H2⟩ := D.h1 y
  have p := norm_det_pos₄ (X y); have p' := hM_pos (X y)
  have r0 : 0 ≤ (n : ℝ) * |2 * σ' - 1| := by positivity
  have e : ‖dt (X y)‖⁻¹ * (‖dt (X y)‖ * ‖dt (X y)‖) ^ σ' = ‖dt (X y)‖ ^ (2 * σ' - 1) := by
    rw [← Real.rpow_neg_one, Real.mul_rpow p.le p.le, ← Real.rpow_add p, ← Real.rpow_add p]; congr 1; ring
  rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_absDet_neg_half, mul_assoc ‖κ y‖, e, mul_left_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc _ ≤ (n.factorial : ℝ) ^ |2 * σ' - 1| * H y ^ (n * |2 * σ' - 1|) * H y ^ (-r) :=
        mul_le_mul ((norm_det_rpow_le_matrixHeight _ _).trans (by gcongr)) (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith))
          (by positivity) (by positivity)
    _ ≤ _ := by
        rw [mul_assoc, ← Real.rpow_add (by linarith)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le H1 (by linarith)) (by positivity)
end
theorem pad_eq {u : ℕ → ℝ} {v : ℕ → ℂ} (w : Fn m) (Φ) : ∀ d, (∀ j < d, v j = u j) → unramifiedPadding v w Φ d = pad u w Φ d
  | 0, _ => rfl
  | d + 1, h => by rw [unramifiedPadding, pad, pad_eq w Φ d fun j hj => h j (by omega), h d d.lt_succ_self]
end CyclicBaseChange.I.PaddingHeightsGauge
namespace CyclicBaseChange.I
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral PaddingHeightsGauge
theorem padG (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) : PaddingLargeGaps := fun m d => by
  obtain ⟨γ, γ0, h⟩ := ind hI m d
  set n : ℝ := ((m + d : ℕ) : ℝ) with hn
  have n0 : 0 ≤ n := by positivity
  refine ⟨γ + 2 * n + 2 * (n + 5), by positivity, fun α α' η u W w Φ a0 a0' η0 h0 hu hW hw => ?_⟩
  have t1 := mul_nonneg γ0 η0.le; have t2 := mul_nonneg n0 η0.le
  obtain ⟨h1, hP, Y, _, ν, X, κ, H, ρ, ρ0, ρ1, D⟩ := h w α' η u Φ (fun i => (u i).re - (n + 5) * η) hw a0' η0.le (by linarith) fun i hi => by
    have : ((m + i : ℕ) : ℝ) * η ≤ n * η := mul_le_mul_of_nonneg_right (by rw [hn]; exact_mod_cast (by omega)) η0.le
    have := hu i
    constructor <;> linarith
  have q0 := a0'.trans h1.le
  have md : Measurable fun y => ‖dt (X y)‖ := GaugeIntegrability₃.continuous_norm_glDet.measurable.comp D.mX
  have s0 : 0 ≤ ∑ j ∈ Finset.range d, ‖u j‖ := by positivity
  refine ⟨hol D hP.cont hW a0 a0' q0, Y, inferInstance, ν, fun y => GodementSections.em (X y), fun y => κ y * ab (dt (X y)) (-1 / 2),
    fun y => ‖dt (X y)‖ * ‖dt (X y)‖, fun y => 3 * H y, ρ + n * (1 + 2 * (α + α' + η)), D.sf, GaugeIntegrability₃.em_cont.measurable.comp D.mX,
    D.mκ.mul ((ab_cont _).measurable.comp D.mX), md.mul md, D.mH.const_mul 3, by positivity, ?_,
    fun y => ⟨mul_pos (norm_det_pos₄ _) (norm_det_pos₄ _), by linarith [(D.h1 y).1], by linarith [matrixHeight_blockEmbedding_le (X y), (D.h1 y).2]⟩,
    fun s hs _ => zeta_integral_representation D hW a0 a0' q0 s hs, fun σ σ' h2 h3 h4 => ?_⟩
  · have : 0 ≤ α + α' + η := by positivity
    nlinarith [mul_nonneg γ0 this, mul_nonneg n0 this, mul_nonneg n0 s0]
  · obtain ⟨h5, h6⟩ := abs_le.1 h4
    refine ⟨fin1 D hW a0 a0' q0 h2 (abs_le.2 ⟨by linarith, by linarith⟩), fin2 D ρ0 ?_⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) n0)
theorem padL (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) : PadL := fun m d u W w Φ hu h0 _ hW hw => by
  obtain ⟨γ, γ0, h⟩ := padG hI m d
  have ev : ∀ a b : ℝ, a < b → ∀ᶠ η in 𝓝[>] (0 : ℝ), a + γ * η < b := fun a b hab =>
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun η : ℝ => a + γ * η).continuousAt.eventually_lt continuousAt_const (by simpa))
  obtain ⟨η, ⟨⟨e1, e2⟩, e3⟩, η0⟩ := ((((ev _ _ h0).and (ev 0 1 one_pos)).and ((eventually_all_finset (Finset.range d)).2
    fun j _ => ev _ _ (hu j.lt_succ_self))).and self_mem_nhdsWithin).exists
  have := h (1 / 4) (1 / 4) η (fun j => ((u (min j d) + (j - d : ℕ) : ℝ) : ℂ)) W w Φ (by norm_num) (by norm_num) η0 (by simpa using e1)
    (fun j => by
      simp only [Complex.ofReal_re]
      rcases lt_or_ge j d with hj | hj
      · rw [min_eq_left hj.le, min_eq_left hj, Nat.sub_eq_zero_of_le hj.le, Nat.sub_eq_zero_of_le hj]
        simpa using e3 j (Finset.mem_range.2 hj)
      · rw [min_eq_right hj, min_eq_right (hj.trans j.le_succ), Nat.succ_sub hj]; push_cast; linarith) hW hw
  rw [pad_eq (u := u) w _ d fun j hj => by simp [hj.le, Nat.sub_eq_zero_of_le hj.le], show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num] at this
  obtain ⟨a, Y, _, ν, X, κ, D, H, ρ, b1, b2, b3, b4, b5, b6, -, b7⟩ := this
  exact ⟨a, Y, inferInstance, ν, X, κ, D, H, η, ρ, b1, b2, b3, b4, b5, η0, b6, b7⟩
end CyclicBaseChange.I
namespace CyclicBaseChange.I.PaddingHeightsGauge
end CyclicBaseChange.I.PaddingHeightsGauge
end
end
