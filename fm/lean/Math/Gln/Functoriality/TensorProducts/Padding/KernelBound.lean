import Gln.Functoriality.TensorProducts.Padding.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.HeightsAndGauge
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FontaineMazurTheory.Z.PaddedIntegralBounds
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral
open SymplecticTransfer (rt UniT)
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem d1 : (1 : ℝ) ≤ dk 𝕜 := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := 𝕜))
theorem d2 : (dk 𝕜 : ℝ) ≤ 2 := by exact_mod_cast RCLike.finrank_le_two 𝕜
theorem sum_norm_entries_nonneg₂ (x : Matrix (Fin n) (Fin n) 𝕜) : 0 ≤ ∑ i, ∑ j, ‖x i j‖ := by positivity
theorem hM_ge (x : G 𝕜 n) : 1 ≤ hM x := by
  have := sum_norm_entries_nonneg₂ x.val; have := sum_norm_entries_nonneg₂ (x⁻¹).val; unfold hM; linarith
theorem hM_pos (x : G 𝕜 n) : 0 < hM x := one_pos.trans_le (hM_ge x)
theorem continuous_matrixHeight₃ : Continuous (hM : G 𝕜 n → ℝ) := by
  unfold hM
  refine (continuous_const.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ => ?_)).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ => ?_)
  · exact (Continuous.matrix_elem Units.continuous_val i c).norm
  · exact (Continuous.matrix_elem (Units.continuous_val.comp continuous_inv) i c).norm
theorem sum_norm_entries_mul_le₂ (x y : Matrix (Fin n) (Fin n) 𝕜) : ∑ i, ∑ j, ‖(x * y) i j‖ ≤ (∑ i, ∑ j, ‖x i j‖) * ∑ i, ∑ j, ‖y i j‖ := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc _ ≤ ∑ j, ∑ k, ‖x i k‖ * ‖y k j‖ := Finset.sum_le_sum fun j _ => by
        rw [mul_apply]; exact (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    _ = ∑ k, ‖x i k‖ * ∑ j, ‖y k j‖ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ k, ‖x i k‖ * ∑ i, ∑ j, ‖y i j‖ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun i => ∑ j, ‖y i j‖) (fun _ _ => by positivity) (Finset.mem_univ k)) (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm
theorem matrixHeight_mul_le₂ (x y : G 𝕜 n) : hM (x * y) ≤ hM x * hM y := by
  have a := sum_norm_entries_mul_le₂ x.val y.val
  have b := sum_norm_entries_mul_le₂ (y⁻¹).val (x⁻¹).val
  have := sum_norm_entries_nonneg₂ x.val; have := sum_norm_entries_nonneg₂ (x⁻¹).val; have := sum_norm_entries_nonneg₂ y.val; have := sum_norm_entries_nonneg₂ (y⁻¹).val
  unfold hM
  rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  nlinarith [mul_nonneg (sum_norm_entries_nonneg₂ x.val) (sum_norm_entries_nonneg₂ (y⁻¹).val), mul_nonneg (sum_norm_entries_nonneg₂ y.val) (sum_norm_entries_nonneg₂ (x⁻¹).val)]
theorem sum_norm_entries_embed (x : G 𝕜 n) : ∑ i, ∑ j, ‖(em x).val i j‖ = ∑ i, ∑ j, ‖x.val i j‖ + 1 := by
  simp [Fin.sum_univ_castSucc, GodementSections.em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, one_apply, Fin.ext_iff, Nat.ne_of_lt, Nat.ne_of_gt]
theorem em_mul (x y : G 𝕜 n) : em (x * y) = em x * em y := map_mul _ _ _
theorem em_inv (x : G 𝕜 n) : (em x)⁻¹ = em x⁻¹ := (map_inv _ _).symm
theorem matrixHeight_embed_le (x : G 𝕜 n) : hM (em x) ≤ 3 * hM x := by
  have := hM_ge x
  unfold hM at *
  rw [em_inv, sum_norm_entries_embed, sum_norm_entries_embed]; linarith
theorem det_embed_of_le (h : m ≤ n) (x : G 𝕜 m) : dt (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h x) = dt x := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det h x
theorem det_embed_succ (x : G 𝕜 n) : dt (em x) = dt x := det_embed_of_le _ x
theorem norm_det_pos₇ (x : G 𝕜 n) : 0 < ‖dt x‖ := norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ x)
theorem det_bd {x : Matrix (Fin n) (Fin n) 𝕜} {B : ℝ} (h : ∀ i j, ‖x i j‖ ≤ B) : ‖x.det‖ ≤ n.factorial * B ^ n := by
  have := Matrix.det_le (A := x) (abv := NormedField.toAbsoluteValue 𝕜) (x := B) h
  simp only [Fintype.card_fin, nsmul_eq_mul] at this
  exact this
theorem norm_entry_le_matrixHeight₂ (x : G 𝕜 n) (i j) : ‖x.val i j‖ ≤ hM x := by
  have a := Finset.single_le_sum (f := fun j => ‖x.val i j‖) (fun _ _ => by positivity) (Finset.mem_univ j)
  have b := Finset.single_le_sum (f := fun i => ∑ j, ‖x.val i j‖) (fun _ _ => by positivity) (Finset.mem_univ i)
  have := sum_norm_entries_nonneg₂ (x⁻¹).val
  unfold hM; linarith
theorem matrixHeight_inv₂ (x : G 𝕜 n) : hM x⁻¹ = hM x := by unfold hM; rw [inv_inv]; ring
theorem norm_det_rpow_le_matrixHeight₂ (x : G 𝕜 n) (e : ℝ) : ‖dt x‖ ^ e ≤ (n.factorial : ℝ) ^ |e| * hM x ^ (n * |e|) := by
  have p := hM_pos x
  have k : ∀ y : G 𝕜 n, hM y = hM x → ‖dt y‖ ^ |e| ≤ (n.factorial : ℝ) ^ |e| * hM x ^ (n * |e|) := fun y hy => by
    rw [Real.rpow_natCast_mul p.le, ← Real.mul_rpow (by positivity) (by positivity), ← hy]
    exact Real.rpow_le_rpow (norm_nonneg _) (det_bd (norm_entry_le_matrixHeight₂ y)) (abs_nonneg _)
  rcases le_total 0 e with h | h
  · have := k x rfl; rwa [abs_of_nonneg h] at this ⊢
  · have := k x⁻¹ (matrixHeight_inv₂ x)
    rwa [glDet_inv₂, norm_inv, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _), show -|e| = e by rw [abs_of_nonpos h, neg_neg]] at this
def nd (x : G 𝕜 n) : ℝ := ‖dt x‖ ^ ((dk 𝕜 : ℝ) / 2)
theorem normDet_pos₂ (x : G 𝕜 n) : 0 < nd x := Real.rpow_pos_of_pos (norm_det_pos₇ x) _
theorem normDet_mul₂ (x y : G 𝕜 n) : nd (x * y) = nd x * nd y := by
  rw [nd, SchwartzFiniteDifferences.determinant_mul_eq_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; rfl
theorem nd_emb_eq (h : m ≤ n) (x : G 𝕜 m) : nd (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h x) = nd x := by rw [nd, det_embed_of_le]; rfl
theorem nd_em_eq (x : G 𝕜 n) : nd (em x) = nd x := nd_emb_eq _ x
theorem continuous_normDet : Continuous (nd : G 𝕜 n → ℝ) := GaugeIntegrability₃.continuous_norm_glDet.rpow_const fun h => .inl (GaugeIntegrability₃.norm_glDet_ne_zero h)
theorem dn (x : G 𝕜 n) (e : ℝ) : nd x ^ (2 * e) = ‖dt x‖ ^ (dk 𝕜 * e) := by
  rw [nd, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
theorem nd_rpow_le_factorial_mul_hM (x : G 𝕜 n) (e : ℝ) : nd x ^ e ≤ (n.factorial : ℝ) ^ |e| * hM x ^ (n * |e|) := by
  have l : |(dk 𝕜 : ℝ) / 2 * e| ≤ |e| := by
    rw [abs_mul, abs_of_nonneg (by linarith [d1 (𝕜 := 𝕜)])]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [d2 (𝕜 := 𝕜)])
  have f1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have := hM_ge x
  rw [nd, ← Real.rpow_mul (norm_nonneg _)]
  refine (norm_det_rpow_le_matrixHeight₂ x _).trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le f1 l)
    (Real.rpow_le_rpow_of_exponent_le this (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _))) (by positivity) (by positivity))
theorem matrixHeight_le_of_entries_le {x : G 𝕜 n} {B : ℝ} (B1 : 1 ≤ B) (h : ∀ i j, ‖x.val i j‖ ≤ B) :
    hM x ≤ (1 + n ^ 2 + n ^ 2 * n.factorial) * (B ^ (n + 1) * (1 + ‖dt x‖⁻¹)) := by
  have i0 : 0 ≤ ‖dt x‖⁻¹ := by positivity
  have a : ∀ i j, ‖(x⁻¹).val i j‖ ≤ ‖dt x‖⁻¹ * (n.factorial * B ^ n) := fun i j => by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, norm_smul, Ring.inverse_eq_inv', norm_inv, adjugate_apply]
    refine mul_le_mul_of_nonneg_left (det_bd fun a b => ?_) i0
    rw [updateRow_apply]; split_ifs
    · rw [Pi.single_apply]; split_ifs <;> simp [B1, zero_le_one.trans B1]
    · exact h a b
  have s : ∀ (y : Matrix (Fin n) (Fin n) 𝕜) (D : ℝ), (∀ i j, ‖y i j‖ ≤ D) → ∑ i, ∑ j, ‖y i j‖ ≤ n ^ 2 * D := fun y D hy =>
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
theorem hy_one_embed_mul (h : G 𝕜 n) (g : G 𝕜 (n + 1)) : hy 1 0 (em h * g) = hy h 0 g := by
  rw [SchwartzFiniteDifferences.augmentedRows_mul_right, hy_eq_rM_hy_one h]
  congr 1
  ext r c
  rw [hy_top, hy_one_eq_snoc]
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [GodementSections.em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, one_apply, Fin.ext_iff, Nat.ne_of_lt]
theorem hy_inv_embed_mul (h : G 𝕜 n) (g : G 𝕜 (n + 1)) : hy h⁻¹ 0 (em h * g) = hy 1 0 g := by
  rw [← hy_one_embed_mul, ← mul_assoc, ← em_mul, inv_mul_cancel]; simp [GodementSections.em]
theorem norm_le_one_of_mem_maximalCompact {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : nm k ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => GaugeIntegrability₃.K_ent hk a b
theorem top_le {k₀ : G 𝕜 n} (h0 : k₀ ∈ MaximalCompactGL 𝕜 n) {k : G 𝕜 (n + 1)} (hk : k ∈ MaximalCompactGL 𝕜 (n + 1)) (v : G 𝕜 (n + 1)) (r : Fin n) (c) :
    ‖v.val r.castSucc c‖ ≤ (n + 1) * n * ‖hy 1 0 ((em k₀)⁻¹ * (v * k))‖ := by
  rw [em_inv, hy_one_embed_mul]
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
  have q := norm_le_one_of_mem_maximalCompact (inv_mem hk)
  calc _ ≤ (n + 1) * nm k⁻¹ * ‖hy 1 0 (v * k)‖ := h1.trans h2
    _ ≤ (n + 1) * 1 * (n * ‖hy k₀⁻¹ 0 (v * k)‖) := by gcongr
    _ = _ := by ring
def gb (p q : ℝ) (g : G 𝕜 n) : ℝ :=
  Real.exp (∑ a, dk 𝕜 * ((rhoB n a).re * Real.log (dI g a) + min (p * Real.log (dI g a)) (-(q * Real.log (dI g a)))))
theorem gauge_pos₂ (p q : ℝ) (g : G 𝕜 n) : 0 < gb p q g := Real.exp_pos _
theorem continuous_gauge₂ (p q : ℝ) : Continuous (gb p q : G 𝕜 n → ℝ) := by
  have c : ∀ a, Continuous fun g : G 𝕜 n => Real.log (dI g a) := fun a =>
    (F.continuous_dI_apply (𝕜 := 𝕜) (n := n) LocalHarmonicAnalysis.Lr.ext a).log fun g => (F.iwasawaDiag_pos g a).ne'
  unfold gb
  fun_prop
theorem gauge_unipotent_mul₂ (p q : ℝ) {u : G 𝕜 n} (hu : UniT u) (g) : gb p q (u * g) = gb p q g := by simp only [gb, SchwartzFiniteDifferences.iwasawaDiagonal_unipotent_mul hu]
theorem gauge_diagonal_mul_compact (p q : ℝ) (s : Fin n → ℝ) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) :
    gb p q (dg s * k) = Real.exp (∑ a, dk 𝕜 * ((rhoB n a).re * s a + min (p * s a) (-(q * s a)))) := by
  simp only [gb, GaugeIntegrability₃.dI_dg_mul_eq_exp s hk, Real.log_exp]
end FontaineMazurTheory.Z.PaddedIntegralBounds
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FontaineMazurTheory.Z.PaddedIntegralBounds
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral
open SymplecticTransfer (rt UniT)
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
open Real
theorem log_iwasawaDiagonal_mul {b k₀ v k : G 𝕜 n} (hb : b.val.BlockTriangular id) (hv : v.val.BlockTriangular id) (h0 : k₀ ∈ MaximalCompactGL 𝕜 n) (hk : k ∈ MaximalCompactGL 𝕜 n)
    {s : Fin n → ℝ} (hd : ∀ a, v.val a a = ((exp (s a) : ℝ) : 𝕜)) (a) :
    log (dI (b * k₀ * (k₀⁻¹ * (v * k))) a) = log (dI (b * k₀) a) + s a := by
  have e : b * k₀ * (k₀⁻¹ * (v * k)) = b * v * k := by group
  rw [e, B.dI_triangular_mul_compact (by rw [Units.val_mul]; exact hb.mul hv) hk a, Units.val_mul, F.tri_diag hb hv, hd, norm_mul,
    RCLike.norm_ofReal, abs_of_pos (exp_pos _), ← B.dI_triangular_mul_compact hb h0 a, log_mul (F.iwasawaDiag_pos _ a).ne' (exp_pos _).ne', log_exp]
theorem norm_det_eq_exp_sum_log (t : G 𝕜 n) : ‖dt t‖ = exp (∑ a, log (dI t a)) := by
  rw [norm_dt_eq_prod_dI, exp_sum]; exact Finset.prod_congr rfl fun a _ => (exp_log (F.iwasawaDiag_pos t a)).symm
theorem nd_eq_exp_sum_log (t : G 𝕜 n) : nd t = exp (dk 𝕜 / 2 * ∑ a, log (dI t a)) := by rw [nd, norm_det_eq_exp_sum_log, ← exp_mul, mul_comm]
theorem mm {p q q' : ℝ} (h1 : 0 ≤ p + q') (h2 : q' ≤ q) (a s : ℝ) :
    min (p * (a + s)) (-(q * (a + s))) ≤ min (p * a) (-(q' * a)) + max (p * s) (-(q' * s)) := by
  have k : min (p * (a + s)) (-(q * (a + s))) ≤ -(q' * (a + s)) := by
    rcases le_total 0 (a + s) with h | h
    · exact (min_le_right _ _).trans (by nlinarith)
    · exact (min_le_left _ _).trans (by nlinarith)
  have k' := min_le_left (p * (a + s)) (-(q * (a + s)))
  have := le_max_left (p * s) (-(q' * s)); have := le_max_right (p * s) (-(q' * s))
  rcases min_choice (p * a) (-(q' * a)) with e | e <;> rw [e] <;> linarith
theorem em_K {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : em k ∈ MaximalCompactGL 𝕜 (n + 1) := by rw [GaugeIntegrability₃.em_eq]; exact (L.emb_K (l := 1) hk).1
theorem kernel_gauge_bound {p q q' : ℝ} (h1 : 0 ≤ p + q') (h2 : q' ≤ q) {b k₀ : G 𝕜 n} {v k : G 𝕜 (n + 1)} (hb : b.val.BlockTriangular id)
    (hv : v.val.BlockTriangular id) (h0 : k₀ ∈ MaximalCompactGL 𝕜 n) (hk : k ∈ MaximalCompactGL 𝕜 (n + 1)) {s : Fin (n + 1) → ℝ}
    (hd : ∀ a, v.val a a = ((exp (s a) : ℝ) : 𝕜)) :
    gb p q (em (b * k₀) * ((em k₀)⁻¹ * (v * k))) ≤ nd (b * k₀) * gb p q' (b * k₀) * exp (∑ a, dk 𝕜 * (rhoB (n + 1) a).re * s a +
      (∑ i : Fin n, dk 𝕜 * max (p * s i.castSucc) (-(q' * s i.castSucc)) + dk 𝕜 * min (p * s (Fin.last n)) (-(q * s (Fin.last n))))) := by
  have hb' : (em b).val.BlockTriangular id := by rw [GaugeIntegrability₃.em_eq]; exact L.emb_tri (l := 1) hb
  have e := log_iwasawaDiagonal_mul hb' hv (em_K h0) hk hd
  rw [← em_mul] at e
  rw [nd_eq_exp_sum_log, gb, gb, ← exp_add, ← exp_add, exp_le_exp]
  simp only [e, Fin.sum_univ_castSucc, (SchwartzFiniteDifferences₂.iwasawaDiagonal_blockEmbed _).1, (SchwartzFiniteDifferences₂.iwasawaDiagonal_blockEmbed _).2, log_one, zero_add, GaugeIntegrability₃.rho_succ]
  have := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) =>
    mm h1 h2 (log (dI (b * k₀) i)) (s i.castSucc)) (zero_le_one.trans (d1 (𝕜 := 𝕜)))
  simp only [mul_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc] at this ⊢
  linarith
theorem op {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using Finset.prod_le_prod₀ (s := s) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) fun i _ => h i
theorem sp {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∀ i, 1 ≤ f i) (a : ι) : f a ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  exact le_mul_of_one_le_right (zero_le_one.trans (h a)) (op _ _ h)
theorem tt1 {p q q' ν η δ n M a ρ d : ℝ} (s : ℝ) (e1 : 1 ≤ d) (e2 : d ≤ 2) (hη : 0 ≤ η) (n0 : 0 ≤ n * η) (h1 : 0 ≤ p + q')
    (δ1 : δ ≤ ν - q' - (n + 3) * η) (δ2 : δ ≤ q - ν - (n + 3) * η) (δ0 : 0 < δ) (hM : 3 + 2 * (p + q) ≤ M) (hρ : ρ = n / 2 - a) :
    -(M * max s 0) + s * (d * (ν + n / 2)) + (n + 3) * η * |s| + (d * ρ * s + d * max (p * s) (-(q' * s))) ≤
      -δ * |s| + 2 * d * ρ * s + d * a * s := by
  subst hρ
  have k1 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ ν + p by linarith)
  have k2 := mul_le_mul_of_nonneg_right e1 (show 0 ≤ ν - q' by linarith)
  rcases le_total 0 s with h | h
  · rw [max_eq_left h, abs_of_nonneg h, max_eq_left (by nlinarith [mul_nonneg h1 h])]
    nlinarith [mul_nonneg h (show 0 ≤ M - d * (ν + p) - (n + 3) * η - δ by linarith)]
  · rw [max_eq_right h, abs_of_nonpos h, max_eq_right (by nlinarith [mul_nonneg h1 (neg_nonneg.2 h)])]
    nlinarith [mul_nonneg (neg_nonneg.2 h) (show 0 ≤ d * (ν - q') - (n + 3) * η - δ by linarith)]
theorem tt2 {p q q' ν η δ n a ρ d : ℝ} (s : ℝ) (e1 : 1 ≤ d) (hη : 0 ≤ η) (n0 : 0 ≤ n * η) (h1 : 0 ≤ p + q') (δ1 : δ ≤ ν - q' - (n + 3) * η)
    (δ2 : δ ≤ q - ν - (n + 3) * η) (δ0 : 0 < δ) (hρ : ρ = n / 2 - a) :
    s * (d * (ν + n / 2)) + (n + 3) * η * |s| + (d * ρ * s + d * min (p * s) (-(q * s))) ≤ -δ * |s| + 2 * d * ρ * s + d * a * s := by
  subst hρ
  have m1 := mul_le_mul_of_nonneg_left (min_le_left (p * s) (-(q * s))) (zero_le_one.trans e1)
  have m2 := mul_le_mul_of_nonneg_left (min_le_right (p * s) (-(q * s))) (zero_le_one.trans e1)
  have k1 := mul_le_mul_of_nonneg_right e1 (show 0 ≤ q - ν by linarith)
  have k2 := mul_le_mul_of_nonneg_right e1 (show 0 ≤ ν + p by linarith)
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg h (show 0 ≤ d * (q - ν) - (n + 3) * η - δ by linarith)]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonneg (neg_nonneg.2 h) (show 0 ≤ d * (ν + p) - (n + 3) * η - δ by linarith)]
def UnipotentWeightProduct (Y : NP n → 𝕜) (s : Fin n → ℝ) : ℝ := ∏ p : NP n, (1 + ‖Y p‖ * exp (s p.1.2))
theorem one_le_unipotentWeightProduct (Y : NP n → 𝕜) (s : Fin n → ℝ) : 1 ≤ UnipotentWeightProduct Y s :=
  op _ _ fun p => le_add_of_nonneg_right (by positivity)
theorem matrixHeight_le_unipotentWeightProduct {k₀ k : G 𝕜 n} (h0 : k₀ ∈ MaximalCompactGL 𝕜 n) (hk : k ∈ MaximalCompactGL 𝕜 n) (Y : NP n → 𝕜) (s : Fin n → ℝ) :
    3 * hM (k₀⁻¹ * (uN Y * dg s * k)) ≤ 6 * (1 + n ^ 2 + n ^ 2 * n.factorial) * (1 + n ^ 2) ^ (n + 1) *
      (UnipotentWeightProduct Y s ^ (n + 1) * exp ((n + 2) * ∑ a, |s a|)) := by
  set E := exp (∑ a, |s a|) with hE
  have E1 : 1 ≤ E := one_le_exp (by positivity)
  have P1 := one_le_unipotentWeightProduct Y s
  have PE : 1 ≤ UnipotentWeightProduct Y s * E := one_le_mul_of_one_le_of_one_le P1 E1
  have hv : ∀ i j, ‖(uN Y * dg s).val i j‖ ≤ UnipotentWeightProduct Y s * E := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · refine (GaugeIntegrability₃.v_up Y s ⟨(i, j), h⟩).le.trans (le_trans ?_ (le_mul_of_one_le_right (by linarith) E1))
      exact le_trans (le_add_of_nonneg_left zero_le_one) (sp (fun p : NP n => 1 + ‖Y p‖ * exp (s p.1.2))
        (fun p => le_add_of_nonneg_right (by positivity)) ⟨(i, j), h⟩)
    · rw [GaugeIntegrability₃.v_diag, RCLike.norm_ofReal, abs_of_pos (exp_pos _)]
      refine le_trans (exp_le_exp.2 ((le_abs_self _).trans ?_)) (le_mul_of_one_le_left (by linarith) P1)
      exact Finset.single_le_sum (f := fun a => |s a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    · rw [GaugeIntegrability₃.v_tri Y s h, norm_zero]; linarith
  have hx : ∀ i j, ‖(k₀⁻¹ * (uN Y * dg s * k)).val i j‖ ≤ (1 + n ^ 2) * (UnipotentWeightProduct Y s * E) := fun i j => by
    have := GaugeIntegrability₃.ent_bd (k₀⁻¹).val k.val (uN Y * dg s).val (GaugeIntegrability₃.K_ent (inv_mem h0)) (GaugeIntegrability₃.K_ent hk) i j
    rw [← Units.val_mul, ← Units.val_mul, mul_assoc] at this
    have h : ‖fun a b => (uN Y * dg s).val a b‖ ≤ UnipotentWeightProduct Y s * E :=
      (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun b => hv a b
    exact this.trans (mul_le_mul (by linarith) h (norm_nonneg _) (by positivity))
  have h := matrixHeight_le_of_entries_le (one_le_mul_of_one_le_of_one_le (by simp) PE) hx
  have d := GaugeIntegrability₃.norm_det_inv_mul_triangular_rpow (GaugeIntegrability₃.v_tri Y s) h0 hk (GaugeIntegrability₃.v_diag Y s) (-1)
  rw [rpow_neg_one, ← exp_sum] at d
  have d2 : ‖dt (k₀⁻¹ * (uN Y * dg s * k))‖⁻¹ ≤ E := by
    rw [d]; exact exp_le_exp.2 (Finset.sum_le_sum fun a _ => by linarith [neg_abs_le (s a)])
  have e : exp ((n + 2) * ∑ a, |s a|) = E ^ (n + 1) * E := by
    rw [hE, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  rw [e]
  calc _ ≤ 3 * ((1 + n ^ 2 + n ^ 2 * n.factorial) * (((1 + n ^ 2) * (UnipotentWeightProduct Y s * E)) ^ (n + 1) * (E + E))) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (by norm_num)
        gcongr
    _ = _ := by simp only [mul_pow]; ring
def Kx (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (p q ν η : ℝ) (t : G 𝕜 n) (x : G 𝕜 (n + 1)) : ℝ :=
  ‖Φ (hy 1 0 x)‖ * nd x ^ (2 * (ν + n / 2)) * (3 * hM x) ^ η * gb p q (em t * x)
theorem continuous_kernelMajorant (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (p q ν η : ℝ) : Continuous fun z : G 𝕜 n × G 𝕜 (n + 1) => Kx Φ p q ν η z.1 z.2 := by
  have a : Continuous fun x : G 𝕜 (n + 1) => ‖Φ (hy 1 0 x)‖ * nd x ^ (2 * (ν + n / 2)) * (3 * hM x) ^ η :=
    (((Φ.continuous.comp (continuous_augmentedRows_uncurry.comp (f := fun x => ((1 : G 𝕜 n), 0, x)) (by fun_prop))).norm).mul
      (continuous_normDet.rpow_const fun h => .inl (normDet_pos₂ h).ne')).mul
      ((continuous_const.mul continuous_matrixHeight₃).rpow_const fun x => .inl (mul_pos three_pos (hM_pos x)).ne')
  exact (a.comp continuous_snd).mul ((continuous_gauge₂ p q).comp ((GaugeIntegrability₃.em_cont.comp continuous_fst).mul continuous_snd))
theorem inv_one_add_exp_pow_le₂ (M : ℕ) (s : ℝ) : ((1 + exp s) ^ M)⁻¹ ≤ exp (-(M * max s 0)) := by
  rw [exp_neg, exp_nat_mul]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (exp_pos _).le ?_ _)
  rcases max_choice s 0 with e | e <;> rw [e] <;> simp [(exp_pos s).le]
theorem kernel_pointwise_bound (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) {p q q' ν η : ℝ} (hη : 0 ≤ η) (h1 : 0 ≤ p + q') (h2 : q' + (n + 3) * η < ν) (h3 : ν + (n + 3) * η < q) :
    ∃ c δ : ℝ, 0 ≤ c ∧ 0 < δ ∧ ∃ M : ℕ, 2 < M ∧ ∀ b k₀ : G 𝕜 n, b.val.BlockTriangular id → k₀ ∈ MaximalCompactGL 𝕜 n → ∀ k ∈ MaximalCompactGL 𝕜 (n + 1), ∀ Y s,
    Kx Φ p q ν η (b * k₀) ((em k₀)⁻¹ * (uN Y * (dg s * k))) ≤ c * (nd (b * k₀) * gb p q' (b * k₀)) *
      exp (∑ a, (-δ * |s a| + 2 * dk 𝕜 * (rhoB (n + 1) a).re * s a + dk 𝕜 * a * s a)) * ∏ z, ((1 + ‖Y z‖ * exp (s z.1.2)) ^ M)⁻¹ := by
  have n0 : 0 ≤ (n : ℝ) * η := by positivity
  obtain ⟨L, hL⟩ := exists_nat_ge ((n + 2) * η)
  set δ := min (ν - q' - (n + 3) * η) (q - ν - (n + 3) * η) with hδ
  have δ1 : δ ≤ ν - q' - (n + 3) * η := min_le_left _ _
  have δ2 : δ ≤ q - ν - (n + 3) * η := min_le_right _ _
  have δ0 : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨M, hM'⟩ := exists_nat_ge (3 + 2 * (p + q))
  set N := Fintype.card (Fin n ⊕ NP (n + 1)) * (L + M)
  obtain ⟨C, hC⟩ := schwartz_norm_le_of_le_mul_norm Φ 1 N
  set D : ℝ := 1 + (n + 1) * n
  set c₂ : ℝ := 6 * (1 + ((n + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 * (n + 1).factorial) * (1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ (n + 1 + 1)
  refine ⟨|C| * D ^ N * c₂ ^ η, δ, by positivity, δ0, M, by exact_mod_cast (show (2 : ℝ) < M by linarith), fun b k₀ hb h0 k hk Y s => ?_⟩
  rw [← mul_assoc (uN Y)]
  have g := kernel_gauge_bound (q := q) h1 (by linarith) hb (GaugeIntegrability₃.v_tri Y s) h0 hk (GaugeIntegrability₃.v_diag Y s)
  have d := GaugeIntegrability₃.norm_det_inv_mul_triangular_rpow (GaugeIntegrability₃.v_tri Y s) (em_K h0) hk (GaugeIntegrability₃.v_diag Y s) (dk 𝕜 * (ν + n / 2))
  have P1 := one_le_unipotentWeightProduct Y s
  have h : (3 * hM ((em k₀)⁻¹ * (uN Y * dg s * k))) ^ η ≤ c₂ ^ η * (UnipotentWeightProduct Y s ^ L * exp (∑ a, (n + 3) * η * |s a|)) := by
    refine (rpow_le_rpow (by have := hM_pos ((em k₀)⁻¹ * (uN Y * dg s * k)); positivity) (matrixHeight_le_unipotentWeightProduct (em_K h0) hk Y s) hη).trans ?_
    rw [mul_rpow (x := c₂) (by positivity) (by positivity), mul_rpow (x := UnipotentWeightProduct Y s ^ _) (by positivity) (by positivity), ← exp_mul, ← Finset.mul_sum,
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
  have e : UnipotentWeightProduct Y s ^ L * ∏ z : NP (n + 1), ((1 + ‖Y z‖ * exp (s z.1.2)) ^ (L + M))⁻¹ = Q := by
    rw [UnipotentWeightProduct, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => by rw [pow_add]; field_simp
  have i2 : ∏ a : Fin n, ((1 + exp (s a.castSucc)) ^ (L + M))⁻¹ ≤ exp (∑ a : Fin n, -((L + M : ℕ) * max (s a.castSucc) 0)) := by
    rw [exp_sum]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun a _ => inv_one_add_exp_pow_le₂ _ _
  have f : ‖Φ (hy 1 0 ((em k₀)⁻¹ * (uN Y * dg s * k)))‖ ≤ |C| * (D ^ N * (exp (∑ a : Fin n, -((L + M : ℕ) * max (s a.castSucc) 0)) *
      ∏ z : NP (n + 1), ((1 + ‖Y z‖ * exp (s z.1.2)) ^ (L + M))⁻¹)) :=
    (hC _ S S0 (by simp [S])).trans (mul_le_mul (le_abs_self _) (ib.trans (by gcongr)) (by positivity) (abs_nonneg _))
  have gp := gauge_pos₂ p q' (b * k₀)
  have gp' := gauge_pos₂ p q (em (b * k₀) * ((em k₀)⁻¹ * (uN Y * dg s * k)))
  have hp := hM_pos ((em k₀)⁻¹ * (uN Y * dg s * k))
  have np := normDet_pos₂ (b * k₀)
  rw [Kx, dn, d, ← exp_sum, ← e]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right f (by positivity)) h (by positivity) (by positivity)) g
    (by positivity) (by positivity)).trans ?_
  have z : ∀ a b c d e A B R T G P : ℝ, a + b + c + d ≤ e → 0 ≤ A * B * T * G * (P * R) →
      A * (B * (exp a * R)) * exp b * (T * (P * exp c)) * (G * exp d) ≤ A * B * T * G * exp e * (P * R) := fun a b c d e A B R T G P h h0 => by
    have := mul_le_mul_of_nonneg_left (exp_le_exp.2 h) h0
    simp only [exp_add] at this
    linarith
  refine z _ _ _ _ _ _ _ _ _ _ _ ?_ (by positivity)
  have L0 : (0 : ℝ) ≤ L := by positivity
  have t1 := fun i : Fin n => tt1 (M := (L + M : ℕ)) (a := (i.castSucc : ℕ)) (ρ := (rhoB (n + 1) i.castSucc).re) (s i.castSucc) (d1 (𝕜 := 𝕜)) d2 hη n0 h1 δ1 δ2 δ0
    (by push_cast; linarith) (by rw [GaugeIntegrability₃.rho_re]; push_cast; ring)
  have t2 := tt2 (a := (Fin.last n : ℕ)) (ρ := (rhoB (n + 1) (Fin.last n)).re) (s (Fin.last n)) (d1 (𝕜 := 𝕜)) hη n0 h1 δ1 δ2 δ0
    (by rw [GaugeIntegrability₃.rho_re]; push_cast; ring)
  have t := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) => t1 i
  simp only [Fin.sum_univ_castSucc, Finset.sum_add_distrib] at t ⊢
  linarith
theorem kl (hI : IwasawaMeasureFormula) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) {p q q' ν η : ℝ} (hη : 0 ≤ η) (h1 : 0 ≤ p + q') (h2 : q' + (n + 3) * η < ν)
    (h3 : ν + (n + 3) * η < q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
    ∫⁻ x, ENNReal.ofReal (Kx Φ p q ν η t x) ∂μG 𝕜 (n + 1) ≤ ENNReal.ofReal (C * (nd t * gb p q' t)) := by
  obtain ⟨-, ⟨c, c0, ct, hc⟩, -⟩ := hI 𝕜 (n + 1)
  have : (μG 𝕜 (n + 1)).IsMulLeftInvariant := SchwartzFiniteDifferences.μG_left
  obtain ⟨A, δ, A0, δ0, M, hM2, h⟩ := kernel_pointwise_bound Φ hη h1 h2 h3
  set If := ∫ s : ℝ, exp (-δ * |s|)
  have If0 : 0 ≤ If := integral_nonneg fun s => (exp_pos _).le
  have I0 := GaugeIntegrability₃.I0_nn (𝕜 := 𝕜) M
  refine ⟨c.toReal * (A * GaugeIntegrability₃.I0 𝕜 M ^ Fintype.card (NP (n + 1)) * If ^ (n + 1)), by positivity, fun t => ?_⟩
  obtain ⟨b, k₀, h0, hb, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ t
  have gp := gauge_pos₂ p q' (b * k₀)
  have np := normDet_pos₂ (b * k₀)
  set g := nd (b * k₀) * gb p q' (b * k₀)
  have g0 : 0 ≤ g := by positivity
  set H : G 𝕜 (n + 1) → ℝ≥0∞ := fun x => ENNReal.ofReal (Kx Φ p q ν η (b * k₀) x) with hH
  have Hm : Measurable H := ((continuous_kernelMajorant Φ p q ν η).comp (Continuous.prodMk_right _)).measurable.ennreal_ofReal
  rw [← lintegral_mul_left_eq_self H (em k₀)⁻¹, hc (fun x => H ((em k₀)⁻¹ * x)) (Hm.comp (continuous_const.mul continuous_id).measurable)]
  have := GaugeIntegrability₃.nu_le (𝕜 := 𝕜) (n := n + 1) (GaugeIntegrability₃.fcont _) (GaugeIntegrability₃.int_f δ0) (fun _ => (exp_pos _).le)
    (c := A * g * GaugeIntegrability₃.I0 𝕜 M ^ Fintype.card (NP (n + 1))) (by positivity)
    (F := fun x => ∫⁻ Y : NP (n + 1) → 𝕜, H ((em k₀)⁻¹ * (uN Y * x))) fun s k hk => by
      refine (lintegral_mono fun Y => ENNReal.ofReal_le_ofReal (h b k₀ hb h0 k hk Y s)).trans
        ((GaugeIntegrability₃.lint_Y (d2.trans_lt (by exact_mod_cast hM2)) s (by positivity)).trans_le (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      simp only [← exp_nat_mul, ← exp_neg, ← exp_sum]
      have : ∀ a b c d P Q : ℝ, a + b = c + d → P * exp a * (Q * exp b) = P * Q * exp c * exp d := fun a b c d P Q h => by
        have := congrArg exp h
        simp only [exp_add] at this
        linear_combination P * Q * this
      refine this _ _ _ _ _ _ ?_
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
  calc _ ≤ c * ENNReal.ofReal (A * g * GaugeIntegrability₃.I0 𝕜 M ^ Fintype.card (NP (n + 1)) * If ^ (n + 1)) := by gcongr
    _ = _ := by
      rw [mul_assoc c.toReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ct]
      congr 2; ring
end FontaineMazurTheory.Z.PaddedIntegralBounds
end
end
