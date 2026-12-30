import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.HadamardInequality
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeIntegrability₃
open ArchimedeanWhittakerTheory.GodementSections AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr Real
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem expDiagonal_val (t : Fin n → ℝ) : (dg (𝕜 := 𝕜) t).val = diagonal fun i => ((exp (t i) : ℝ) : 𝕜) := by
  refine toGL_val ?_
  rw [Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by simp
theorem expDiagonal_blockTriangular (t : Fin n → ℝ) : (dg (𝕜 := 𝕜) t).val.BlockTriangular id := by
  rw [expDiagonal_val]; exact blockTriangular_diagonal _
theorem dI_dg_mul_eq_exp (t : Fin n → ℝ) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (a) : dI (dg t * k) a = exp (t a) := by
  rw [B.dI_triangular_mul_compact (expDiagonal_blockTriangular t) hk, expDiagonal_val, diagonal_apply_eq, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
theorem norm_dt_dg_mul_eq_prod_exp (t : Fin n → ℝ) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : ‖dt (dg t * k)‖ = ∏ a, exp (t a) := by
  rw [dt, Units.val_mul, det_mul, norm_mul, ArchimedeanWhittakerTheory.Jac.K_det hk, mul_one, expDiagonal_val, det_diagonal, norm_prod]
  exact Finset.prod_congr rfl fun a _ => by rw [RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
theorem continuous_gauge_gl (β : ℝ) (N : ℕ) : Continuous (gg β N : G 𝕜 n → ℝ) := by
  have c := fun a => F.continuous_dI_apply (𝕜 := 𝕜) (n := n) LocalHarmonicAnalysis.Lr.ext a
  have p := fun (g : G 𝕜 n) a => F.iwasawaDiag_pos g a
  unfold gg
  refine Continuous.mul (continuous_finsetProd _ fun a _ => ((c a).rpow_const fun g => .inl (p g a).ne').mul
    (((c a).max ((c a).inv₀ fun g => (p g a).ne')).rpow_const fun g => .inl ?_))
    (continuous_finsetProd _ fun q _ => Continuous.inv₀ (((continuous_const.add
      ((c _).div (c _) fun g => (p g _).ne')).pow _)) fun g => ?_)
  · exact (lt_max_of_lt_left (p g a)).ne'
  · have := div_pos (p g q.1.1) (p g q.1.2)
    positivity
theorem nu_le {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f) (h0 : ∀ s, 0 ≤ f s) {c : ℝ} (hc : 0 ≤ c)
    {F : G 𝕜 n → ℝ≥0∞}
    (hb : ∀ t : Fin n → ℝ, ∀ k ∈ MaximalCompactGL 𝕜 n, F (dg t * k) ≤
      ENNReal.ofReal (c * (∏ i, f (t i)) * exp (2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i))) :
    ∫⁻ g, F g ∂νS 𝕜 n ≤ ENNReal.ofReal (c * (∫ s, f s) ^ n) := by
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  set w : (Fin n → ℝ) → ℝ≥0∞ := fun t => ENNReal.ofReal (exp (-(2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i))) with hw
  set H : (Fin n → ℝ) → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (c * (∏ i, f (t i)) * exp (2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i)) with hH
  have wm : Measurable w := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    fun_prop
  have Hm : Measurable H := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    fun_prop
  have hp : Integrable fun t : Fin n → ℝ => ∏ i, f (t i) := Integrable.fintype_prod fun _ => hi
  have dc : Continuous (dg : (Fin n → ℝ) → G 𝕜 n) := by
    have vc : Continuous fun t : Fin n → ℝ => (dg (𝕜 := 𝕜) t).val := by
      simp only [expDiagonal_val]
      exact Continuous.matrix_diagonal (continuous_pi fun i =>
        RCLike.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply i)))
    have iv : ∀ t : Fin n → ℝ, ((dg (𝕜 := 𝕜) t)⁻¹).val = (dg (𝕜 := 𝕜) (-t)).val := fun t => by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [expDiagonal_val, expDiagonal_val, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      rw [← RCLike.ofReal_mul, ← Real.exp_add]
      simp
    refine Units.continuous_iff.2 ⟨vc, ?_⟩
    simp only [iv]
    exact vc.comp continuous_neg
  have mc : Continuous fun p : (Fin n → ℝ) × MaximalCompactGL 𝕜 n => dg p.1 * (p.2.1 : G 𝕜 n) :=
    (dc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  calc ∫⁻ g, F g ∂νS 𝕜 n
      ≤ ∫⁻ p, F (dg p.1 * p.2.1) ∂(((volume : Measure (Fin n → ℝ)).withDensity w).prod (hm (MaximalCompactGL 𝕜 n))) :=
        lintegral_map_le _ mc.measurable.aemeasurable
    _ ≤ ∫⁻ p, H p.1 ∂(((volume : Measure (Fin n → ℝ)).withDensity w).prod (hm (MaximalCompactGL 𝕜 n))) :=
        lintegral_mono fun p => hb p.1 p.2.1 p.2.2
    _ = ∫⁻ t, H t ∂((volume : Measure (Fin n → ℝ)).withDensity w) := by
        rw [lintegral_prod (fun p : (Fin n → ℝ) × MaximalCompactGL 𝕜 n => H p.1) (Hm.comp measurable_fst).aemeasurable]
        simp
    _ = ∫⁻ t : Fin n → ℝ, w t * H t := lintegral_withDensity_eq_lintegral_mul _ wm Hm
    _ = ∫⁻ t : Fin n → ℝ, ENNReal.ofReal (c * ∏ i, f (t i)) := by
        refine lintegral_congr fun t => ?_
        simp only [hw, hH]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        rw [mul_comm, mul_assoc, ← Real.exp_add]
        simp
    _ = ENNReal.ofReal (∫ t : Fin n → ℝ, c * ∏ i, f (t i)) :=
        (ofReal_integral_eq_lintegral_ofReal (hp.const_mul c)
          (Eventually.of_forall fun t => mul_nonneg hc (Finset.prod_nonneg fun i _ => h0 _))).symm
    _ = _ := by
        rw [integral_const_mul, integral_fintype_prod_volume_eq_pow f]
        simp
end ArchimedeanWhittakerTheory.GaugeIntegrability₃
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeIntegrability₃
open ArchimedeanWhittakerTheory.GodementSections AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr Real
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem em_eq (h : G 𝕜 n) : em h = L.emb 1 h := Units.ext (Matrix.ext fun a c => by
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
  rw [show (em h).val = LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (n + 1) h.val from rfl, show (L.emb 1 h).val = L.bm h.val 1 from rfl, L.bm_apply_eq_fromBlocks,
    LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  rcases a with a | a <;> rcases c with c | c
  · simp
  · simp [Matrix.one_apply, Fin.ext_iff]
    exact a.isLt.ne
  · simp [Matrix.one_apply, Fin.ext_iff]
    exact c.isLt.ne'
  · simp [Matrix.one_apply, Subsingleton.elim a c])
theorem em_cont : Continuous (em : G 𝕜 n → G 𝕜 (n + 1)) := by
  have : (em : G 𝕜 n → G 𝕜 (n + 1)) = L.emb 1 := funext em_eq
  rw [this]; exact L.emb_cont
theorem iwasawaDiagonal_blockEmbed_expDiagonal_mul (t : Fin n → ℝ) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) :
    (∀ a : Fin n, dI (em (dg t * k)) a.castSucc = exp (t a)) ∧ dI (em (dg t * k)) (Fin.last n) = 1 := by
  have e : em (dg t * k) = L.emb 1 (dg t) * L.emb 1 k := by rw [em_eq, map_mul]
  have hb := L.emb_tri (l := 1) (expDiagonal_blockTriangular (𝕜 := 𝕜) t)
  have hk' := (L.emb_K (l := 1) hk).1
  have e2 : (L.emb 1 (dg (𝕜 := 𝕜) t)).val = LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (n + 1) (dg (𝕜 := 𝕜) t).val := by
    rw [← em_eq]; rfl
  rw [e]
  refine ⟨fun a => ?_, ?_⟩
  · rw [B.dI_triangular_mul_compact hb hk', e2, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
    simp [expDiagonal_val, abs_of_pos (Real.exp_pos _)]
  · rw [B.dI_triangular_mul_compact hb hk', e2, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
    simp
def mx (s : ℝ) : ℝ := max (exp s) (exp s)⁻¹
theorem maxExp_pos (s : ℝ) : 0 < mx s := lt_max_of_lt_left (Real.exp_pos s)
theorem gauge_dg (β : ℝ) (N : ℕ) (t : Fin n → ℝ) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) :
    gg β N (dg t * k) = (∏ a, exp (dk 𝕜 * (rhoB n a).re * t a) * mx (t a) ^ (dk 𝕜 * β)) *
      ∏ p : NP n, ((1 + exp (t p.1.1) / exp (t p.1.2)) ^ N)⁻¹ := by
  simp only [gg, dI_dg_mul_eq_exp t hk, mx, ← Real.exp_mul, mul_comm (t _)]
theorem rho_succ (a : Fin n) : (rhoB (n + 1) a.castSucc).re = (rhoB n a).re + 1 / 2 := by
  simp [rhoB]; ring
theorem gauge_blockEmbed_expDiagonal_mul_le (β : ℝ) (N : ℕ) (t : Fin n → ℝ) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) :
    gg β N (em (dg t * k)) ≤ (∏ a, exp (dk 𝕜 * ((rhoB n a).re + 1 / 2) * t a) * mx (t a) ^ (dk 𝕜 * β)) *
      ∏ a, ((1 + exp (t a)) ^ N)⁻¹ := by
  obtain ⟨h1, h2⟩ := iwasawaDiagonal_blockEmbed_expDiagonal_mul t hk
  have p := fun a => F.iwasawaDiag_pos (em (dg (𝕜 := 𝕜) t * k)) a
  unfold gg
  rw [Fin.prod_univ_castSucc, h2]
  simp only [h1, rho_succ]
  simp only [inv_one, max_self, Real.one_rpow, mul_one, mx, ← Real.exp_mul, mul_comm (t _)]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun a _ => by positivity)
  refine (prod_inj_le (fun q : NP (n + 1) => ((1 + dI (em (dg (𝕜 := 𝕜) t * k)) q.1.1 / dI (em (dg t * k)) q.1.2) ^ N)⁻¹)
    (fun q => by have := div_pos (p q.1.1) (p q.1.2); positivity)
    (fun q => inv_le_one_of_one_le₀ (one_le_pow₀ (by have := div_pos (p q.1.1) (p q.1.2); linarith)))
    (fun a : Fin n => (⟨(a.castSucc, Fin.last n), Fin.castSucc_lt_last a⟩ : NP (n + 1))) ?_).trans ?_
  · intro a b e
    simpa using congrArg (fun p : NP (n + 1) => p.1.1) e
  · simp [h1, h2]
theorem norm_det_expDiagonal_mul_rpow (t : Fin n → ℝ) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (r : ℝ) :
    ‖dt (dg t * k)‖ ^ r = ∏ a, exp (t a * r) := by
  rw [norm_dt_dg_mul_eq_prod_exp t hk, ← Real.finsetProd_rpow _ _ fun a _ => (Real.exp_pos _).le]
  simp only [← Real.exp_mul]
theorem exp_rho (t : Fin n → ℝ) (d : ℝ) : exp (2 * d * ∑ i, (rhoB n i).re * t i) = ∏ a, exp (2 * d * (rhoB n a).re * t a) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun a _ => by ring_nf
theorem continuous_norm_glDet : Continuous fun h : G 𝕜 n => ‖dt h‖ := (Continuous.matrix_det Units.continuous_val).norm
theorem norm_glDet_ne_zero (h : G 𝕜 n) : ‖dt h‖ ≠ 0 :=
  norm_ne_zero_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero
theorem lr_cont : Continuous fun h : G 𝕜 n => lr h := continuous_const.matrix_vecMul Units.continuous_val
theorem lr_ap (h : G 𝕜 n) (l : Fin n) (hl : l.val + 1 = n) (c) : lr h c = h.val l c := by
  rw [lr, Matrix.vecMul, dotProduct, Finset.sum_eq_single l]
  · simp [SymplecticTransfer.eA, hl]
  · intro b _ hb
    have : ¬ b.val + 1 = n := fun e => hb (Fin.ext (by omega))
    simp [SymplecticTransfer.eA, this]
  · simp
theorem lr_bd (t : Fin n → ℝ) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (l : Fin n) (hl : l.val + 1 = n) :
    exp (t l) ≤ n * ‖lr (dg t * k)‖ := by
  have e : ∀ c, ‖k.val l c‖ * exp (t l) ≤ ‖lr (dg t * k)‖ := fun c => by
    have := norm_le_pi_norm (lr (dg t * k)) c
    rwa [lr_ap _ l hl, Units.val_mul, expDiagonal_val, diagonal_mul, norm_mul, RCLike.norm_ofReal,
      abs_of_pos (Real.exp_pos _), mul_comm] at this
  have r := ArchimedeanWhittakerTheory.Jac.K_row hk l
  have u : ∀ c, ‖k.val l c‖ ≤ 1 := fun c => by
    have := Finset.single_le_sum (f := fun c => ‖k.val l c‖ ^ 2) (fun c _ => by positivity) (Finset.mem_univ c)
    rw [r] at this
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
  calc exp (t l) = (∑ c, ‖k.val l c‖ ^ 2) * exp (t l) := by rw [r, one_mul]
    _ ≤ (∑ c, ‖k.val l c‖) * exp (t l) := by
        gcongr with c
        nlinarith [u c, norm_nonneg (k.val l c)]
    _ = ∑ c, ‖k.val l c‖ * exp (t l) := Finset.sum_mul _ _ _
    _ ≤ ∑ c : Fin n, ‖lr (dg t * k)‖ := Finset.sum_le_sum fun c _ => e c
    _ = _ := by simp
end ArchimedeanWhittakerTheory.GaugeIntegrability₃
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeIntegrability₃
open ArchimedeanWhittakerTheory.GodementSections AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr Real
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem realDegree_pos : 0 < (dk 𝕜 : ℝ) := by
  have : 0 < dk 𝕜 := Module.finrank_pos
  exact_mod_cast this
theorem coord1 (d ρ σ β β' t R : ℝ) : exp (d * (ρ + 1 / 2) * t) * mx t ^ (d * β) * R * (exp (d * ρ * t) * mx t ^ (d * β')) *
    exp (t * (d * (σ - 1 / 2))) = exp (d * σ * t) * mx t ^ (d * (β + β')) * R * exp (2 * d * ρ * t) := by
  have e : exp (d * (ρ + 1 / 2) * t) * exp (d * ρ * t) * exp (t * (d * (σ - 1 / 2))) = exp (d * σ * t) * exp (2 * d * ρ * t) := by
    simp only [← Real.exp_add]; congr 1; ring
  rw [show d * (β + β') = d * β + d * β' by ring, Real.rpow_add (maxExp_pos t)]
  linear_combination (mx t ^ (d * β) * mx t ^ (d * β') * R) * e
theorem coord2 (d ρ σ β β' t R : ℝ) : exp (d * ρ * t) * mx t ^ (d * β) * (exp (d * ρ * t) * mx t ^ (d * β')) *
    exp (t * (d * σ)) * R = exp (d * σ * t) * mx t ^ (d * (β + β')) * R * exp (2 * d * ρ * t) := by
  have e : exp (d * ρ * t) * exp (d * ρ * t) * exp (t * (d * σ)) = exp (d * σ * t) * exp (2 * d * ρ * t) := by
    simp only [← Real.exp_add]; congr 1; ring
  rw [show d * (β + β') = d * β + d * β' by ring, Real.rpow_add (maxExp_pos t)]
  linear_combination (mx t ^ (d * β) * mx t ^ (d * β') * R) * e
theorem int_of {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f) (h0 : ∀ s, 0 ≤ f s) {c : ℝ} (hc : 0 ≤ c)
    {Fn : G 𝕜 n → ℝ} (fc : Continuous Fn) (nn : ∀ g, 0 ≤ Fn g)
    (hb : ∀ t : Fin n → ℝ, ∀ k ∈ MaximalCompactGL 𝕜 n, Fn (dg t * k) ≤
      c * (∏ i, f (t i)) * exp (2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i)) : Integrable Fn (νS 𝕜 n) := by
  refine ⟨fc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ nn)]
  exact (nu_le hf hi h0 hc (F := fun g => ENNReal.ofReal (Fn g))
    fun t k hk => ENNReal.ofReal_le_ofReal (hb t k hk)).trans_lt ENNReal.ofReal_lt_top
theorem gauge_nonneg_gl₂ (β : ℝ) (N : ℕ) (g : G 𝕜 n) : 0 ≤ gg β N g := by
  have p := fun a => F.iwasawaDiag_pos g a
  unfold gg
  refine mul_nonneg (Finset.prod_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (p a).le _)
    (Real.rpow_nonneg (le_max_of_le_left (p a).le) _)) (Finset.prod_nonneg fun q _ => ?_)
  have := div_pos (p q.1.1) (p q.1.2)
  positivity
theorem fcont (δ : ℝ) : Continuous fun s : ℝ => exp (-δ * |s|) := by fun_prop
theorem prod_f {d σ B : ℝ} {M : ℕ} (hd : 0 < d) (hB : 0 ≤ B) (hσ : B < σ) (hM : Fin n → 2 * d * σ ≤ M) (t : Fin n → ℝ) :
    ∏ a, exp (d * σ * t a) * mx (t a) ^ (d * B) * ((1 + exp (t a)) ^ M)⁻¹ ≤ ∏ a, exp (-(d * (σ - B)) * |t a|) :=
  Finset.prod_le_prod₀ (fun a _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (maxExp_pos _).le _)) (by positivity))
    fun a _ => one_var hd hB hσ (hM a) (t a)
theorem part1a (β β' σ : ℝ) (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hσ : β + β' < σ) {N : ℕ} (hN : Fin n → 2 * dk 𝕜 * σ ≤ N) :
    Integrable (fun h => gg β N (em h) * gg β' 0 h * ‖dt h‖ ^ (dk 𝕜 * (σ - 1 / 2))) (νS 𝕜 n) := by
  have d0 := realDegree_pos (𝕜 := 𝕜)
  have δ0 : 0 < (dk 𝕜 : ℝ) * (σ - (β + β')) := mul_pos d0 (by linarith)
  refine int_of (fcont _) (int_f δ0) (fun _ => (Real.exp_pos _).le) zero_le_one
    (((continuous_gauge_gl β N).comp em_cont).mul (continuous_gauge_gl β' 0) |>.mul (continuous_norm_glDet.rpow_const fun h => .inl (norm_glDet_ne_zero h)))
    (fun h => mul_nonneg (mul_nonneg (gauge_nonneg_gl₂ _ _ _) (gauge_nonneg_gl₂ _ _ _)) (Real.rpow_nonneg (norm_nonneg _) _)) fun t k hk => ?_
  have q := prod_f d0 (add_nonneg hβ hβ') hσ hN t
  rw [one_mul]
  calc _ ≤ ((∏ a, exp (dk 𝕜 * ((rhoB n a).re + 1 / 2) * t a) * mx (t a) ^ (dk 𝕜 * β)) * ∏ a, ((1 + exp (t a)) ^ N)⁻¹) *
        (∏ a, exp (dk 𝕜 * (rhoB n a).re * t a) * mx (t a) ^ (dk 𝕜 * β')) * ∏ a, exp (t a * (dk 𝕜 * (σ - 1 / 2))) := by
        rw [gauge_dg β' 0 t hk, norm_det_expDiagonal_mul_rpow t hk]
        simp only [pow_zero, inv_one, Finset.prod_const_one, mul_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (gauge_blockEmbed_expDiagonal_mul_le β N t hk)
          (Finset.prod_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (maxExp_pos _).le _)))
          (Finset.prod_nonneg fun a _ => (Real.exp_pos _).le)
    _ = (∏ a, exp (dk 𝕜 * σ * t a) * mx (t a) ^ (dk 𝕜 * (β + β')) * ((1 + exp (t a)) ^ N)⁻¹) *
        exp (2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i) := by
        rw [exp_rho, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ => coord1 _ _ _ _ _ _ _
    _ ≤ _ := by gcongr
theorem part1b (β β' σ : ℝ) (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hσ : β + β' < σ) {M : ℕ} (hM : 2 * dk 𝕜 * σ ≤ M) :
    Integrable (fun h => gg β (n * M) h * gg β' 0 h * ((1 + ‖lr h‖) ^ (n * M))⁻¹ * ‖dt h‖ ^ (dk 𝕜 * σ)) (νS 𝕜 n) := by
  have d0 := realDegree_pos (𝕜 := 𝕜)
  have δ0 : 0 < (dk 𝕜 : ℝ) * (σ - (β + β')) := mul_pos d0 (by linarith)
  have c1 : Continuous fun h : G 𝕜 n => ((1 + ‖lr h‖) ^ (n * M))⁻¹ :=
    Continuous.inv₀ ((continuous_const.add lr_cont.norm).pow _) fun h => by positivity
  refine int_of (c := (n : ℝ) ^ (n * M)) (fcont _) (int_f δ0) (fun _ => (Real.exp_pos _).le) (by positivity)
    ((((continuous_gauge_gl β _).mul (continuous_gauge_gl β' 0)).mul c1).mul (continuous_norm_glDet.rpow_const fun h => .inl (norm_glDet_ne_zero h)))
    (fun h => mul_nonneg (mul_nonneg (mul_nonneg (gauge_nonneg_gl₂ _ _ _) (gauge_nonneg_gl₂ _ _ _)) (by positivity))
      (Real.rpow_nonneg (norm_nonneg _) _)) fun t k hk => ?_
  have q := prod_f (n := n) d0 (add_nonneg hβ hβ') hσ (fun _ => hM) t
  have r := root_le M t (norm_nonneg (lr (dg (𝕜 := 𝕜) t * k))) (lr_bd t hk)
  have A1 : 0 ≤ ∏ a, exp (dk 𝕜 * (rhoB n a).re * t a) * mx (t a) ^ (dk 𝕜 * β) :=
    Finset.prod_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (maxExp_pos _).le _)
  have A2 : 0 ≤ ∏ a, exp (dk 𝕜 * (rhoB n a).re * t a) * mx (t a) ^ (dk 𝕜 * β') :=
    Finset.prod_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (maxExp_pos _).le _)
  have A3 : 0 ≤ ∏ a, exp (t a * (dk 𝕜 * σ)) := Finset.prod_nonneg fun a _ => (Real.exp_pos _).le
  calc _ = (∏ a, exp (dk 𝕜 * (rhoB n a).re * t a) * mx (t a) ^ (dk 𝕜 * β)) *
        (∏ a, exp (dk 𝕜 * (rhoB n a).re * t a) * mx (t a) ^ (dk 𝕜 * β')) * (∏ a, exp (t a * (dk 𝕜 * σ))) *
        ((∏ p : NP n, ((1 + exp (t p.1.1) / exp (t p.1.2)) ^ (n * M))⁻¹) * ((1 + ‖lr (dg (𝕜 := 𝕜) t * k)‖) ^ (n * M))⁻¹) := by
        rw [gauge_dg _ _ t hk, gauge_dg β' 0 t hk, norm_det_expDiagonal_mul_rpow t hk]
        simp only [pow_zero, inv_one, Finset.prod_const_one, mul_one]
        ring
    _ ≤ (∏ a, exp (dk 𝕜 * (rhoB n a).re * t a) * mx (t a) ^ (dk 𝕜 * β)) *
        (∏ a, exp (dk 𝕜 * (rhoB n a).re * t a) * mx (t a) ^ (dk 𝕜 * β')) * (∏ a, exp (t a * (dk 𝕜 * σ))) *
        ((n : ℝ) ^ (n * M) * ∏ a, ((1 + exp (t a)) ^ M)⁻¹) := by gcongr
    _ = (n : ℝ) ^ (n * M) * (∏ a, exp (dk 𝕜 * σ * t a) * mx (t a) ^ (dk 𝕜 * (β + β')) * ((1 + exp (t a)) ^ M)⁻¹) *
        exp (2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i) := by
        rw [exp_rho, mul_assoc ((n : ℝ) ^ (n * M)), mul_left_comm _ ((n : ℝ) ^ (n * M))]
        congr 1
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ => coord2 _ _ _ _ _ _ _
    _ ≤ _ := by gcongr
end ArchimedeanWhittakerTheory.GaugeIntegrability₃
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeIntegrability₃
open ArchimedeanWhittakerTheory.GodementSections AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr Real
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem K_ent {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (a c) : ‖k.val a c‖ ≤ 1 := by
  have := Finset.single_le_sum (f := fun c => ‖k.val a c‖ ^ 2) (fun c _ => by positivity) (Finset.mem_univ c)
  rw [ArchimedeanWhittakerTheory.Jac.K_row hk a] at this
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
theorem ent_bd (A B X : Matrix (Fin n) (Fin n) 𝕜) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) (i j) :
    ‖(A * X * B) i j‖ ≤ (n : ℝ) ^ 2 * ‖fun a b => X a b‖ := by
  set S := ‖fun a b => X a b‖
  have S0 : 0 ≤ S := norm_nonneg _
  have hX : ∀ a b, ‖X a b‖ ≤ S := fun a b =>
    (norm_le_pi_norm (X a) b).trans (norm_le_pi_norm (fun a b => X a b) a)
  have h1 : ∀ b, ‖(A * X) i b‖ ≤ n * S := fun b => by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ a : Fin n, S := Finset.sum_le_sum fun a _ => by
          rw [norm_mul]
          exact (mul_le_mul (hA i a) (hX a b) (norm_nonneg _) zero_le_one).trans (by simp)
      _ = _ := by simp
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ b : Fin n, n * S := Finset.sum_le_sum fun b _ => by
        rw [norm_mul]
        exact (mul_le_mul (h1 b) (hB b j) (norm_nonneg _) (by positivity)).trans (by simp)
    _ = _ := by simp; ring
theorem inv_bd {ι : Type} [Fintype ι] (q : ι → ℝ) {S D : ℝ} (S0 : 0 ≤ S) (D1 : 1 ≤ D) (hq : ∀ i, 0 ≤ q i)
    (h : ∀ i, 1 + q i ≤ D * (1 + S)) (M : ℕ) :
    ((1 + S) ^ (Fintype.card ι * M))⁻¹ ≤ D ^ (Fintype.card ι * M) * ∏ i, ((1 + q i) ^ M)⁻¹ := by
  have A0 : 0 < ∏ i, (1 + q i) ^ M := Finset.prod_pos fun i _ => pow_pos (by linarith [hq i]) _
  have hA : ∏ i, (1 + q i) ^ M ≤ D ^ (Fintype.card ι * M) * (1 + S) ^ (Fintype.card ι * M) := by
    calc _ ≤ ∏ i : ι, (D * (1 + S)) ^ M := Finset.prod_le_prod₀ (fun i _ => pow_nonneg (by linarith [hq i]) _)
          fun i _ => pow_le_pow_left₀ (by linarith [hq i]) (h i) _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_pow, mul_comm M]
  have Dp : 0 < D ^ (Fintype.card ι * M) := by positivity
  have Sp : 0 < (1 + S) ^ (Fintype.card ι * M) := by positivity
  rw [Finset.prod_inv_distrib]
  calc ((1 + S) ^ (Fintype.card ι * M))⁻¹
      = D ^ (Fintype.card ι * M) * (D ^ (Fintype.card ι * M) * (1 + S) ^ (Fintype.card ι * M))⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ A0 hA) Dp.le
theorem max_mul_inv_le_mul_max_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    max (x * y) (x * y)⁻¹ ≤ max x x⁻¹ * max y y⁻¹ := by
  refine max_le (mul_le_mul (le_max_left _ _) (le_max_left _ _) hy.le (lt_max_of_lt_left hx).le) ?_
  rw [mul_inv]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (lt_max_of_lt_left hx).le
variable {b v k₀ k : G 𝕜 n}
theorem gauge_mul_triangular_le {β : ℝ} (hβ : 0 ≤ β) (hb : b.val.BlockTriangular id) (hv : v.val.BlockTriangular id)
    (h0 : k₀ ∈ MaximalCompactGL 𝕜 n) (hk : k ∈ MaximalCompactGL 𝕜 n) {s : Fin n → ℝ} (hd : ∀ a, v.val a a = ((exp (s a) : ℝ) : 𝕜)) :
    gg β 0 (b * k₀ * (k₀⁻¹ * (v * k))) ≤ gg β 0 (b * k₀) * ∏ a, exp (dk 𝕜 * (rhoB n a).re * s a) * mx (s a) ^ (dk 𝕜 * β) := by
  have e : b * k₀ * (k₀⁻¹ * (v * k)) = b * v * k := by group
  have p := F.iwasawaDiag_pos (b * k₀)
  have hA : ∀ a, dI (b * k₀) a = ‖b.val a a‖ := fun a => B.dI_triangular_mul_compact hb h0 a
  have hB : ∀ a, dI (b * v * k) a = dI (b * k₀) a * exp (s a) := fun a => by
    rw [B.dI_triangular_mul_compact (by rw [Units.val_mul]; exact hb.mul hv) hk a, Units.val_mul, F.tri_diag hb hv, hd, norm_mul,
      RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _), hA]
  rw [e]
  simp only [gg, hB, pow_zero, inv_one, Finset.prod_const_one, mul_one]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun a _ => mul_nonneg (Real.rpow_nonneg (mul_pos (p a) (Real.exp_pos _)).le _)
    (Real.rpow_nonneg (lt_max_of_lt_left (mul_pos (p a) (Real.exp_pos _))).le _)) fun a _ => ?_
  have dβ : 0 ≤ (dk 𝕜 : ℝ) * β := mul_nonneg (Nat.cast_nonneg _) hβ
  have m0 : 0 < max (dI (b * k₀) a) (dI (b * k₀) a)⁻¹ := lt_max_of_lt_left (p a)
  have q := Real.rpow_le_rpow (lt_max_of_lt_left (mul_pos (p a) (Real.exp_pos (s a)))).le (max_mul_inv_le_mul_max_inv (p a) (Real.exp_pos (s a))) dβ
  rw [Real.mul_rpow m0.le (lt_max_of_lt_left (Real.exp_pos _)).le] at q
  rw [Real.mul_rpow (p a).le (Real.exp_pos _).le, ← Real.exp_mul]
  calc _ ≤ dI (b * k₀) a ^ ((dk 𝕜 : ℝ) * (rhoB n a).re) * exp (s a * (dk 𝕜 * (rhoB n a).re)) *
        (max (dI (b * k₀) a) (dI (b * k₀) a)⁻¹ ^ ((dk 𝕜 : ℝ) * β) * max (exp (s a)) (exp (s a))⁻¹ ^ ((dk 𝕜 : ℝ) * β)) :=
        mul_le_mul_of_nonneg_left q (mul_nonneg (Real.rpow_nonneg (p a).le _) (Real.exp_pos _).le)
    _ = _ := by
        rw [mul_comm (s a), mx]; ring
theorem norm_det_inv_mul_triangular_rpow (hv : v.val.BlockTriangular id) (h0 : k₀ ∈ MaximalCompactGL 𝕜 n) (hk : k ∈ MaximalCompactGL 𝕜 n) {s : Fin n → ℝ}
    (hd : ∀ a, v.val a a = ((exp (s a) : ℝ) : 𝕜)) (r : ℝ) :
    ‖dt (k₀⁻¹ * (v * k))‖ ^ r = ∏ a, exp (s a * r) := by
  have e : ‖dt (k₀⁻¹ * (v * k))‖ = ∏ a, exp (s a) := by
    rw [dt, Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, ArchimedeanWhittakerTheory.Jac.K_det (inv_mem h0), ArchimedeanWhittakerTheory.Jac.K_det hk,
      ArchimedeanWhittakerTheory.Jac.tri_det' hv, norm_prod, one_mul, mul_one]
    exact Finset.prod_congr rfl fun a _ => by rw [hd, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  rw [e, ← Real.finsetProd_rpow _ _ fun a _ => (Real.exp_pos _).le]
  simp only [← Real.exp_mul]
theorem ent_step (h0 : k₀ ∈ MaximalCompactGL 𝕜 n) (hk : k ∈ MaximalCompactGL 𝕜 n) (i j) :
    ‖v.val i j‖ ≤ (n : ℝ) ^ 2 * ‖fun a c => (k₀⁻¹ * (v * k)).val a c‖ := by
  have e : v = k₀ * (k₀⁻¹ * (v * k)) * k⁻¹ := by group
  have := ent_bd k₀.val (k⁻¹).val (k₀⁻¹ * (v * k)).val (K_ent h0) (K_ent (inv_mem hk)) i j
  rwa [← Units.val_mul, ← Units.val_mul, ← e] at this
def uMat (Y : NP n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := of fun a c => if h : a < c then Y ⟨(a, c), h⟩ else if a = c then 1 else 0
theorem uMat_tri (Y : NP n → 𝕜) : (uMat Y).BlockTriangular id := fun a c h => by
  have h' : a < c ↔ False := ⟨fun e => lt_asymm e h, False.elim⟩
  have h2 : a ≠ c := fun e => lt_irrefl c (e ▸ h)
  simp [uMat, h', h2]
theorem val_uN_eq_uMat (Y : NP n → 𝕜) : (uN Y).val = uMat Y := by
  refine toGL_val ?_
  rw [Matrix.isUnit_iff_isUnit_det, show (of fun a c => if h : a < c then Y ⟨(a, c), h⟩ else if a = c then 1 else 0 : Matrix (Fin n) (Fin n) 𝕜) = uMat Y from rfl,
    ArchimedeanWhittakerTheory.Jac.tri_det' (uMat_tri Y)]
  simp [uMat]
theorem blockTriangular_uN (Y : NP n → 𝕜) : (uN Y).val.BlockTriangular id := by rw [val_uN_eq_uMat]; exact uMat_tri Y
theorem v_tri (Y : NP n → 𝕜) (s : Fin n → ℝ) : (uN Y * dg s).val.BlockTriangular id := by
  rw [Units.val_mul]; exact (blockTriangular_uN Y).mul (expDiagonal_blockTriangular s)
theorem v_ent (Y : NP n → 𝕜) (s : Fin n → ℝ) (a c) : (uN Y * dg s).val a c = uMat Y a c * ((exp (s c) : ℝ) : 𝕜) := by
  rw [Units.val_mul, val_uN_eq_uMat, expDiagonal_val, mul_diagonal]
theorem v_diag (Y : NP n → 𝕜) (s : Fin n → ℝ) (a) : (uN Y * dg s).val a a = ((exp (s a) : ℝ) : 𝕜) := by
  rw [v_ent]; simp [uMat]
theorem v_up (Y : NP n → 𝕜) (s : Fin n → ℝ) (p : NP n) : ‖(uN Y * dg s).val p.1.1 p.1.2‖ = ‖Y p‖ * exp (s p.1.2) := by
  rw [v_ent, norm_mul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  simp [uMat, p.2]
end ArchimedeanWhittakerTheory.GaugeIntegrability₃
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeIntegrability₃
open ArchimedeanWhittakerTheory.GodementSections AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr Real
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable (𝕜) in
def I0 (M : ℕ) : ℝ := ∫ y : 𝕜, ((1 + ‖y‖) ^ M)⁻¹
theorem I0_nn (M : ℕ) : 0 ≤ I0 𝕜 M := integral_nonneg fun y => by positivity
theorem g_int {M : ℕ} (hM : (dk 𝕜 : ℝ) < M) : Integrable fun y : 𝕜 => ((1 + ‖y‖) ^ M)⁻¹ := by
  have := integrable_one_add_norm (E := 𝕜) (μ := volume) hM
  refine this.congr (ae_of_all _ fun y => ?_)
  simp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
theorem one_y {M : ℕ} (hM : (dk 𝕜 : ℝ) < M) {b : ℝ} (hb : 0 < b) : Integrable (fun y : 𝕜 => ((1 + ‖y‖ * b) ^ M)⁻¹) ∧
    ∫ y : 𝕜, ((1 + ‖y‖ * b) ^ M)⁻¹ = (b ^ dk 𝕜)⁻¹ * I0 𝕜 M := by
  have e : (fun y : 𝕜 => ((1 + ‖y‖ * b) ^ M)⁻¹) = fun y => (fun z : 𝕜 => ((1 + ‖z‖) ^ M)⁻¹) (b • y) := funext fun y => by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hb, mul_comm]
  rw [e]
  refine ⟨(g_int hM).comp_smul hb.ne', ?_⟩
  refine (Measure.integral_comp_smul volume (fun z : 𝕜 => ((1 + ‖z‖) ^ M)⁻¹) b).trans ?_
  rw [abs_of_pos (by positivity), smul_eq_mul, I0]
theorem lint_Y {M : ℕ} (hM : (dk 𝕜 : ℝ) < M) (s : Fin n → ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ∫⁻ Y : NP n → 𝕜, ENNReal.ofReal (A * ∏ p, ((1 + ‖Y p‖ * exp (s p.1.2)) ^ M)⁻¹) =
      ENNReal.ofReal (A * (I0 𝕜 M ^ Fintype.card (NP n) * ∏ a, ((exp (s a) ^ dk 𝕜)⁻¹) ^ (a : ℕ))) := by
  have ip : Integrable fun Y : NP n → 𝕜 => ∏ p, ((1 + ‖Y p‖ * exp (s p.1.2)) ^ M)⁻¹ :=
    Integrable.fintype_prod (f := fun (p : NP n) (y : 𝕜) => ((1 + ‖y‖ * exp (s p.1.2)) ^ M)⁻¹)
      fun p => (one_y hM (Real.exp_pos _)).1
  have sf : ∀ i : NP n, SigmaFinite ((fun _ => (volume : Measure 𝕜)) i) := fun _ => inferInstance
  have hv : ∫ Y : NP n → 𝕜, ∏ p, ((1 + ‖Y p‖ * exp (s p.1.2)) ^ M)⁻¹ = ∏ p : NP n, ∫ y : 𝕜, ((1 + ‖y‖ * exp (s p.1.2)) ^ M)⁻¹ := by
    exact integral_fintype_prod_eq_prod (E := fun _ : NP n => 𝕜) (μ := fun _ => volume)
      (fun (p : NP n) (y : 𝕜) => ((1 + ‖y‖ * exp (s p.1.2)) ^ M)⁻¹)
  rw [← ofReal_integral_eq_lintegral_ofReal (ip.const_mul A)
    (ae_of_all _ fun Y => mul_nonneg hA (Finset.prod_nonneg fun p _ => by positivity)), integral_const_mul, hv]
  congr 2
  simp only [(one_y hM (Real.exp_pos _)).2]
  rw [Finset.prod_mul_distrib, prod_indexPairs_eq_prod_pow (fun a => (exp (s a) ^ dk 𝕜)⁻¹), Finset.prod_const, Finset.card_univ, mul_comm]
def GaugeIntegrand (β σ : ℝ) (N : ℕ) (t x : G 𝕜 n) : ℝ :=
  ((1 + ‖fun a b => x.val a b‖) ^ N)⁻¹ * gg β 0 (t * x) * ‖dt x‖ ^ (dk 𝕜 * (σ + (n - 1) / 2))
theorem continuous_gaugeIntegrand (β σ : ℝ) (N : ℕ) (t : G 𝕜 n) : Continuous (GaugeIntegrand β σ N t) := by
  have c : Continuous fun x : G 𝕜 n => (fun a b => x.val a b : Fin n → Fin n → 𝕜) :=
    continuous_pi fun a => continuous_pi fun b => Units.continuous_val.matrix_elem a b
  refine ((Continuous.inv₀ ((continuous_const.add c.norm).pow _) fun x => (pow_pos (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)) _).ne').mul
    ((continuous_gauge_gl β 0).comp (continuous_const.mul continuous_id))).mul (continuous_norm_glDet.rpow_const fun h => .inl (norm_glDet_ne_zero h))
theorem Fx_nonneg₂ (β σ : ℝ) (N : ℕ) (t x : G 𝕜 n) : 0 ≤ GaugeIntegrand β σ N t x :=
  mul_nonneg (mul_nonneg (by positivity) (gauge_nonneg_gl₂ _ _ _)) (Real.rpow_nonneg (norm_nonneg _) _)
def UnipotentIndependentBound (β σ : ℝ) (M : ℕ) (g : ℝ) (s : Fin n → ℝ) : ℝ := ((1 + (n : ℝ) ^ 2) ^ (Fintype.card (Fin n ⊕ NP n) * M) * g) *
  ∏ a, ((1 + exp (s a)) ^ M)⁻¹ * (exp (dk 𝕜 * (rhoB n a).re * s a) * mx (s a) ^ (dk 𝕜 * β)) *
    exp (s a * (dk 𝕜 * (σ + (n - 1) / 2)))
theorem gaugeIntegrand_iwasawa_le {β : ℝ} (σ : ℝ) (hβ : 0 ≤ β) {b k₀ k : G 𝕜 n} (hb : b.val.BlockTriangular id) (h0 : k₀ ∈ MaximalCompactGL 𝕜 n) (hk : k ∈ MaximalCompactGL 𝕜 n)
    (s : Fin n → ℝ) (Y : NP n → 𝕜) (M : ℕ) :
    GaugeIntegrand β σ (Fintype.card (Fin n ⊕ NP n) * M) (b * k₀) (k₀⁻¹ * (uN Y * (dg s * k))) ≤
      UnipotentIndependentBound (𝕜 := 𝕜) β σ M (gg β 0 (b * k₀)) s * ∏ p, ((1 + ‖Y p‖ * exp (s p.1.2)) ^ M)⁻¹ := by
  rw [← mul_assoc (uN Y)]
  set v := uN Y * dg (𝕜 := 𝕜) s with hv
  have ht := v_tri (𝕜 := 𝕜) Y s
  have hd := v_diag (𝕜 := 𝕜) Y s
  set S := ‖fun a c => (k₀⁻¹ * (v * k)).val a c‖ with hS
  have S0 : 0 ≤ S := norm_nonneg _
  set D : ℝ := 1 + (n : ℝ) ^ 2
  have D1 : 1 ≤ D := by simp [D]
  have en : ∀ i j, 1 + ‖v.val i j‖ ≤ D * (1 + S) := fun i j => by
    have := ent_step (v := v) h0 hk i j
    simp only [D]
    nlinarith [sq_nonneg (n : ℝ)]
  have ib := inv_bd (ι := Fin n ⊕ NP n) (Sum.elim (fun a => exp (s a)) fun p => ‖Y p‖ * exp (s p.1.2)) S0 D1
    (by rintro (a | p) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity) (by
      rintro (a | p)
      · have := en a a
        rwa [hd, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)] at this
      · have := en p.1.1 p.1.2
        rwa [hv, v_up] at this) M
  rw [Fintype.prod_sum_type] at ib
  simp only [Sum.elim_inl, Sum.elim_inr] at ib
  have gs := gauge_mul_triangular_le hβ hb ht h0 hk hd
  have ns := norm_det_inv_mul_triangular_rpow (𝕜 := 𝕜) ht h0 hk hd (dk 𝕜 * (σ + (n - 1) / 2))
  rw [GaugeIntegrand, ns, UnipotentIndependentBound, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  set P1 := ∏ a, ((1 + exp (s a)) ^ M)⁻¹
  set P2 := ∏ p : NP n, ((1 + ‖Y p‖ * exp (s p.1.2)) ^ M)⁻¹
  set P3 := ∏ a, exp (dk 𝕜 * (rhoB n a).re * s a) * mx (s a) ^ (dk 𝕜 * β)
  set P4 := ∏ a, exp (s a * (dk 𝕜 * (σ + (n - 1) / 2)))
  have p4 : 0 ≤ P4 := Finset.prod_nonneg fun a _ => (Real.exp_pos _).le
  have p3 : 0 ≤ P3 := Finset.prod_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (maxExp_pos _).le _)
  have p12 : 0 ≤ P1 * P2 := mul_nonneg (Finset.prod_nonneg fun a _ => by positivity) (Finset.prod_nonneg fun a _ => by positivity)
  calc _ ≤ (D ^ (Fintype.card (Fin n ⊕ NP n) * M) * (P1 * P2)) * (gg β 0 (b * k₀) * P3) * P4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul ib gs (gauge_nonneg_gl₂ _ _ _) (by positivity)) p4
    _ = _ := by ring
theorem coord3 {d ρ σ m a : ℝ} {Kn an : ℕ} (s R nn : ℝ) (hK : (Kn : ℝ) = d) (ha : (an : ℝ) = a) (hρ : ρ = (nn - 1) / 2 - a) :
    R * (exp (d * ρ * s) * m) * exp (s * (d * (σ + (nn - 1) / 2))) * ((exp s ^ Kn)⁻¹) ^ an =
      exp (d * σ * s) * m * R * exp (2 * d * ρ * s) := by
  have e : exp (d * ρ * s) * exp (s * (d * (σ + (nn - 1) / 2))) * ((exp s ^ Kn)⁻¹) ^ an = exp (d * σ * s) * exp (2 * d * ρ * s) := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_nat_mul]
    simp only [← Real.exp_add]; congr 1
    rw [ha, hK, hρ]; ring
  linear_combination (R * m) * e
end ArchimedeanWhittakerTheory.GaugeIntegrability₃
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeIntegrability₃
open ArchimedeanWhittakerTheory.GodementSections AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr Real
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem rho_re (a : Fin n) : (rhoB n a).re = ((n : ℝ) - 1) / 2 - (a : ℕ) := by simp [rhoB]
theorem gaugeIntegrand_unipotent_integral_le {β σ : ℝ} (hβ : 0 ≤ β) (hσ : β < σ) {M : ℕ} (hM1 : 2 * dk 𝕜 * σ ≤ M) (hM2 : (dk 𝕜 : ℝ) < M)
    {b k₀ k : G 𝕜 n} (hb : b.val.BlockTriangular id) (h0 : k₀ ∈ MaximalCompactGL 𝕜 n) (hk : k ∈ MaximalCompactGL 𝕜 n) (s : Fin n → ℝ) :
    ∫⁻ Y : NP n → 𝕜, ENNReal.ofReal (GaugeIntegrand β σ (Fintype.card (Fin n ⊕ NP n) * M) (b * k₀) (k₀⁻¹ * (uN Y * (dg s * k)))) ≤
      ENNReal.ofReal (((1 + (n : ℝ) ^ 2) ^ (Fintype.card (Fin n ⊕ NP n) * M) * gg β 0 (b * k₀) * I0 𝕜 M ^ Fintype.card (NP n)) *
        (∏ a, exp (-(dk 𝕜 * (σ - β)) * |s a|)) * exp (2 * dk 𝕜 * ∑ i, (rhoB n i).re * s i)) := by
  set g := gg β 0 (b * k₀)
  have g0 : 0 ≤ g := gauge_nonneg_gl₂ _ _ _
  have A0 : 0 ≤ UnipotentIndependentBound (𝕜 := 𝕜) (n := n) β σ M g s := mul_nonneg (by positivity) (Finset.prod_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (maxExp_pos _).le _))) (Real.exp_pos _).le)
  calc _ ≤ ∫⁻ Y : NP n → 𝕜, ENNReal.ofReal (UnipotentIndependentBound (𝕜 := 𝕜) β σ M g s * ∏ p, ((1 + ‖Y p‖ * exp (s p.1.2)) ^ M)⁻¹) :=
        lintegral_mono fun Y => ENNReal.ofReal_le_ofReal (gaugeIntegrand_iwasawa_le σ hβ hb h0 hk s Y M)
    _ = _ := lint_Y hM2 s A0
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have q := prod_f (n := n) (realDegree_pos (𝕜 := 𝕜)) hβ hσ (fun _ => hM1) s
        have e : UnipotentIndependentBound (𝕜 := 𝕜) β σ M g s * (I0 𝕜 M ^ Fintype.card (NP n) * ∏ a, ((exp (s a) ^ dk 𝕜)⁻¹) ^ (a : ℕ)) =
            ((1 + (n : ℝ) ^ 2) ^ (Fintype.card (Fin n ⊕ NP n) * M) * g * I0 𝕜 M ^ Fintype.card (NP n)) *
              (∏ a, exp (dk 𝕜 * σ * s a) * mx (s a) ^ (dk 𝕜 * β) * ((1 + exp (s a)) ^ M)⁻¹) *
              exp (2 * dk 𝕜 * ∑ i, (rhoB n i).re * s i) := by
          have e2 : (∏ a, ((1 + exp (s a)) ^ M)⁻¹ * (exp (dk 𝕜 * (rhoB n a).re * s a) * mx (s a) ^ (dk 𝕜 * β)) *
              exp (s a * (dk 𝕜 * (σ + (n - 1) / 2)))) * ∏ a, ((exp (s a) ^ dk 𝕜)⁻¹) ^ (a : ℕ) =
              (∏ a, exp (dk 𝕜 * σ * s a) * mx (s a) ^ (dk 𝕜 * β) * ((1 + exp (s a)) ^ M)⁻¹) *
              exp (2 * dk 𝕜 * ∑ i, (rhoB n i).re * s i) := by
            rw [exp_rho, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun a _ => coord3 (s a) _ _ rfl rfl (rho_re a)
          rw [UnipotentIndependentBound]
          linear_combination ((1 + (n : ℝ) ^ 2) ^ (Fintype.card (Fin n ⊕ NP n) * M) * g * I0 𝕜 M ^ Fintype.card (NP n)) * e2
        rw [e]
        have c0 : 0 ≤ (1 + (n : ℝ) ^ 2) ^ (Fintype.card (Fin n ⊕ NP n) * M) * g * I0 𝕜 M ^ Fintype.card (NP n) :=
          mul_nonneg (by positivity) (pow_nonneg (I0_nn M) _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q c0) (Real.exp_pos _).le
theorem part2 (hI : IwasawaMeasureFormula) (β σ : ℝ) (hβ : 0 ≤ β) (hσ : β < σ) : ∃ (N : ℕ) (C : ℝ), ∀ t : G 𝕜 n,
    Integrable (fun x : G 𝕜 n => ((1 + ‖fun a b => x.val a b‖) ^ N)⁻¹ * gg β 0 (t * x) * ‖dt x‖ ^ (dk 𝕜 * (σ + (n - 1) / 2))) (μG 𝕜 n) ∧
    ∫ x, ((1 + ‖fun a b => x.val a b‖) ^ N)⁻¹ * gg β 0 (t * x) * ‖dt x‖ ^ (dk 𝕜 * (σ + (n - 1) / 2)) ∂μG 𝕜 n ≤ C * gg β 0 t := by
  obtain ⟨-, ⟨c, c0, ct, hc⟩, -⟩ := hI 𝕜 n
  have : (μG 𝕜 n).IsMulLeftInvariant := by unfold μG; infer_instance
  have d0 := realDegree_pos (𝕜 := 𝕜)
  have σ0 : 0 < σ := by linarith
  set M : ℕ := ⌈2 * (dk 𝕜 : ℝ) * σ⌉₊ + dk 𝕜 + 1 with hM
  have hM1 : 2 * dk 𝕜 * σ ≤ M := by
    have := Nat.le_ceil (2 * (dk 𝕜 : ℝ) * σ)
    rw [hM]; push_cast; linarith [d0]
  have hM2 : (dk 𝕜 : ℝ) < M := by
    rw [hM]; push_cast
    have : (0 : ℝ) ≤ ⌈2 * (dk 𝕜 : ℝ) * σ⌉₊ := Nat.cast_nonneg _
    linarith
  set N := Fintype.card (Fin n ⊕ NP n) * M
  have δ0 : 0 < (dk 𝕜 : ℝ) * (σ - β) := mul_pos d0 (by linarith)
  set If := ∫ s : ℝ, exp (-(dk 𝕜 * (σ - β)) * |s|)
  have If0 : 0 ≤ If := integral_nonneg fun s => (Real.exp_pos _).le
  set D : ℝ := (1 + (n : ℝ) ^ 2) ^ N * I0 𝕜 M ^ Fintype.card (NP n) * If ^ n
  have D0 : 0 ≤ D := mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (I0_nn M) _)) (pow_nonneg If0 _)
  refine ⟨N, c.toReal * D, fun t => ?_⟩
  obtain ⟨b, k₀, h0, hb, rfl⟩ := iwasawa_decomposition₂ t
  have fc := continuous_gaugeIntegrand (𝕜 := 𝕜) (n := n) β σ N (b * k₀)
  have nn := Fx_nonneg₂ (𝕜 := 𝕜) (n := n) β σ N (b * k₀)
  set g := gg β 0 (b * k₀) with hg
  have g0 : 0 ≤ g := gauge_nonneg_gl₂ _ _ _
  set H : G 𝕜 n → ℝ≥0∞ := fun x => ENNReal.ofReal (GaugeIntegrand β σ N (b * k₀) x) with hH
  have Hm : Measurable H := ENNReal.measurable_ofReal.comp fc.measurable
  have key : ∫⁻ x, H x ∂μG 𝕜 n ≤ ENNReal.ofReal (c.toReal * D * g) := by
    rw [← lintegral_mul_left_eq_self H k₀⁻¹, hc (fun x => H (k₀⁻¹ * x)) (Hm.comp (continuous_const.mul continuous_id).measurable)]
    have := nu_le (𝕜 := 𝕜) (n := n) (fcont _) (int_f δ0) (fun _ => (Real.exp_pos _).le)
      (c := (1 + (n : ℝ) ^ 2) ^ N * g * I0 𝕜 M ^ Fintype.card (NP n))
      (mul_nonneg (by positivity) (pow_nonneg (I0_nn M) _))
      (F := fun x => ∫⁻ Y : NP n → 𝕜, H (k₀⁻¹ * (uN Y * x))) fun s k hk => gaugeIntegrand_unipotent_integral_le hβ hσ hM1 hM2 hb h0 hk s
    calc _ ≤ c * ENNReal.ofReal ((1 + (n : ℝ) ^ 2) ^ N * g * I0 𝕜 M ^ Fintype.card (NP n) * If ^ n) := by gcongr
      _ = _ := by
        rw [show c.toReal * D * g = c.toReal * ((1 + (n : ℝ) ^ 2) ^ N * g * I0 𝕜 M ^ Fintype.card (NP n) * If ^ n) by simp only [D]; ring,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ct]
  have int : Integrable (GaugeIntegrand β σ N (b * k₀)) (μG 𝕜 n) :=
    ⟨fc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ nn)).2 (key.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨int, ?_⟩
  change ∫ x, GaugeIntegrand β σ N (b * k₀) x ∂μG 𝕜 n ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ nn) fc.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg D0) g0) key
end ArchimedeanWhittakerTheory.GaugeIntegrability₃
namespace ArchimedeanWhittakerTheory.GodementSections
theorem gauge_integrable_of_iwasawaMeasureFormula (h : IwasawaMeasureFormula) : GaugeIntegrability₂ := fun 𝕜 _ n β β' σ hβ hβ' => by
  refine ⟨fun hσ => ?_, fun hσ => ArchimedeanWhittakerTheory.GaugeIntegrability₃.part2 h β σ hβ hσ⟩
  have σ0 : 0 < σ := by linarith
  have d0 := ArchimedeanWhittakerTheory.GaugeIntegrability₃.realDegree_pos (𝕜 := 𝕜)
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * (LocalHarmonicAnalysis.Lr.dk 𝕜 : ℝ) * σ)
  refine ⟨n * M, ArchimedeanWhittakerTheory.GaugeIntegrability₃.part1a β β' σ hβ hβ' hσ fun a => hM.trans ?_, ArchimedeanWhittakerTheory.GaugeIntegrability₃.part1b β β' σ hβ hβ' hσ hM⟩
  have : 1 ≤ n := by have := a.pos; omega
  exact_mod_cast Nat.le_mul_of_pos_left M this
end ArchimedeanWhittakerTheory.GodementSections
end
end
