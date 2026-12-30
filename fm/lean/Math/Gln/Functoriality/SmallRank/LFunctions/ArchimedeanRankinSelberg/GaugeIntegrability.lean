import Gln.Functoriality.SmallRank.Parts.Part04
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaIntegral
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.FiniteDifferences
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GaugeIntegrability
open ArchimedeanWhittakerTheory.GodementSections AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr Real ArchimedeanWhittakerTheory.GaugeIntegrability₃
variable {𝕜 : Type} [RCLike 𝕜] {m d n : ℕ}
theorem emb_eq (h : m ≤ m + d) (g : G 𝕜 m) : LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h g = L.emb d g := Units.ext (Matrix.ext fun a c => by
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, show (L.emb d g).val = L.bm g.val 1 from rfl, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  rcases a with a | a <;> rcases c with c | c
  · simp [L.bm]
  · simp [L.bm, Matrix.one_apply, Fin.ext_iff]
    omega
  · simp [L.bm, Matrix.one_apply, Fin.ext_iff]
    omega
  · simp [L.bm, Matrix.one_apply, Fin.ext_iff])
theorem dI_emb_castAdd_natAdd (t : Fin m → ℝ) {k : G 𝕜 m} (hk : k ∈ MaximalCompactGL 𝕜 m) :
    (∀ a : Fin m, dI (L.emb d (dg t * k)) (Fin.castAdd d a) = exp (t a)) ∧
      ∀ b : Fin d, dI (L.emb d (dg t * k)) (Fin.natAdd m b) = 1 := by
  have e : L.emb d (dg t * k) = L.emb d (dg t) * L.emb d k := by rw [map_mul]
  have hb := L.emb_tri (l := d) (expDiagonal_blockTriangular (𝕜 := 𝕜) t)
  have hk' := (L.emb_K (l := d) hk).1
  have e2 : (L.emb d (dg (𝕜 := 𝕜) t)).val = L.bm (dg (𝕜 := 𝕜) t).val 1 := rfl
  rw [e]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [B.dI_triangular_mul_compact hb hk', e2]
    simp [L.bm, expDiagonal_val, abs_of_pos (Real.exp_pos _)]
  · rw [B.dI_triangular_mul_compact hb hk', e2]
    simp [L.bm]
theorem rho_add (a : Fin m) : (rhoB (m + d) (Fin.castAdd d a)).re = (rhoB m a).re + d / 2 := by
  simp [rhoB]; ring
theorem whittakerGauge_embedding_le (hd : 0 < d) (β : ℝ) (N : ℕ) (t : Fin m → ℝ) {k : G 𝕜 m} (hk : k ∈ MaximalCompactGL 𝕜 m) :
    gg β N (L.emb d (dg t * k)) ≤ (∏ a, exp (dk 𝕜 * ((rhoB m a).re + d / 2) * t a) * mx (t a) ^ (dk 𝕜 * β)) *
      ∏ a, ((1 + exp (t a)) ^ N)⁻¹ := by
  obtain ⟨h1, h2⟩ := dI_emb_castAdd_natAdd (d := d) t hk
  have p := fun a => F.iwasawaDiag_pos (L.emb d (dg (𝕜 := 𝕜) t * k)) a
  unfold gg
  rw [Fin.prod_univ_add]
  simp only [h1, h2, rho_add]
  simp only [inv_one, max_self, Real.one_rpow, mul_one, mx, ← Real.exp_mul, mul_comm (t _), Finset.prod_const_one]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun a _ => by positivity)
  refine (prod_inj_le (fun q : NP (m + d) => ((1 + dI (L.emb d (dg (𝕜 := 𝕜) t * k)) q.1.1 / dI (L.emb d (dg t * k)) q.1.2) ^ N)⁻¹)
    (fun q => by have := div_pos (p q.1.1) (p q.1.2); positivity)
    (fun q => inv_le_one_of_one_le₀ (one_le_pow₀ (by have := div_pos (p q.1.1) (p q.1.2); linarith)))
    (fun a : Fin m => (⟨(Fin.castAdd d a, Fin.natAdd m ⟨0, hd⟩), by simp [Fin.lt_def]⟩ : NP (m + d))) ?_).trans ?_
  · intro a b e
    have := congrArg (fun p : NP (m + d) => p.1.1) e
    simpa [Fin.ext_iff] using this
  · refine le_of_eq ?_
    refine Finset.prod_congr rfl fun a _ => ?_
    dsimp only
    rw [h1, h2 ⟨0, hd⟩, div_one]
theorem coordA (d ρ σ β β' t R D : ℝ) : exp (d * (ρ + D / 2) * t) * mx t ^ (d * β) * R * (exp (d * ρ * t) * mx t ^ (d * β')) *
    exp (t * (d * (σ - D / 2))) = exp (d * σ * t) * mx t ^ (d * (β + β')) * R * exp (2 * d * ρ * t) := by
  have e : exp (d * (ρ + D / 2) * t) * exp (d * ρ * t) * exp (t * (d * (σ - D / 2))) = exp (d * σ * t) * exp (2 * d * ρ * t) := by
    simp only [← Real.exp_add]; congr 1; ring
  rw [show d * (β + β') = d * β + d * β' by ring, Real.rpow_add (maxExp_pos t)]
  linear_combination (mx t ^ (d * β) * mx t ^ (d * β') * R) * e
theorem coordB (d ρ σ β β' t R D : ℝ) : exp (d * (ρ + D / 2) * t) * mx t ^ (d * β) * R * (exp (d * (ρ + D / 2) * t) * mx t ^ (d * β')) *
    exp (t * (d * (σ - D))) = exp (d * σ * t) * mx t ^ (d * (β + β')) * R * exp (2 * d * ρ * t) := by
  have e : exp (d * (ρ + D / 2) * t) * exp (d * (ρ + D / 2) * t) * exp (t * (d * (σ - D))) = exp (d * σ * t) * exp (2 * d * ρ * t) := by
    simp only [← Real.exp_add]; congr 1; ring
  rw [show d * (β + β') = d * β + d * β' by ring, Real.rpow_add (maxExp_pos t)]
  linear_combination (mx t ^ (d * β) * mx t ^ (d * β') * R) * e
theorem part2a (hd : 0 < d) (β β' σ : ℝ) (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hσ : β + β' < σ) {N : ℕ} (hN : Fin m → 2 * dk 𝕜 * σ ≤ N) :
    Integrable (fun h => gg β N (L.emb d h) * gg β' 0 h * ‖dt h‖ ^ (dk 𝕜 * (σ - d / 2))) (νS 𝕜 m) := by
  have d0 := realDegree_pos (𝕜 := 𝕜)
  have δ0 : 0 < (dk 𝕜 : ℝ) * (σ - (β + β')) := mul_pos d0 (by linarith)
  refine int_of (fcont _) (int_f δ0) (fun _ => (Real.exp_pos _).le) zero_le_one
    (((ArchimedeanWhittakerTheory.GaugeIntegrability₃.continuous_gauge_gl β N).comp L.emb_cont).mul (ArchimedeanWhittakerTheory.GaugeIntegrability₃.continuous_gauge_gl β' 0) |>.mul (continuous_norm_glDet.rpow_const fun h => .inl (ArchimedeanWhittakerTheory.GaugeIntegrability₃.norm_glDet_ne_zero h)))
    (fun h => mul_nonneg (mul_nonneg (gauge_nonneg_gl₂ _ _ _) (gauge_nonneg_gl₂ _ _ _)) (Real.rpow_nonneg (norm_nonneg _) _)) fun t k hk => ?_
  have q := prod_f d0 (add_nonneg hβ hβ') hσ hN t
  rw [one_mul]
  calc _ ≤ ((∏ a, exp (dk 𝕜 * ((rhoB m a).re + d / 2) * t a) * mx (t a) ^ (dk 𝕜 * β)) * ∏ a, ((1 + exp (t a)) ^ N)⁻¹) *
        (∏ a, exp (dk 𝕜 * (rhoB m a).re * t a) * mx (t a) ^ (dk 𝕜 * β')) * ∏ a, exp (t a * (dk 𝕜 * (σ - d / 2))) := by
        rw [gauge_dg β' 0 t hk, norm_det_expDiagonal_mul_rpow t hk]
        simp only [pow_zero, inv_one, Finset.prod_const_one, mul_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (whittakerGauge_embedding_le hd β N t hk)
          (Finset.prod_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (maxExp_pos _).le _)))
          (Finset.prod_nonneg fun a _ => (Real.exp_pos _).le)
    _ = (∏ a, exp (dk 𝕜 * σ * t a) * mx (t a) ^ (dk 𝕜 * (β + β')) * ((1 + exp (t a)) ^ N)⁻¹) *
        exp (2 * dk 𝕜 * ∑ i, (rhoB m i).re * t i) := by
        rw [exp_rho, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ => coordA _ _ _ _ _ _ _ _
    _ ≤ _ := by gcongr
theorem part2b (hd : 0 < d) (β β' σ : ℝ) (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hσ : β + β' < σ) {N : ℕ} (hN : Fin m → 2 * dk 𝕜 * σ ≤ N) :
    Integrable (fun h => gg β N (L.emb d h) * gg β' 0 (L.emb d h) * ‖dt h‖ ^ (dk 𝕜 * (σ - d))) (νS 𝕜 m) := by
  have d0 := realDegree_pos (𝕜 := 𝕜)
  have δ0 : 0 < (dk 𝕜 : ℝ) * (σ - (β + β')) := mul_pos d0 (by linarith)
  refine int_of (fcont _) (int_f δ0) (fun _ => (Real.exp_pos _).le) zero_le_one
    (((ArchimedeanWhittakerTheory.GaugeIntegrability₃.continuous_gauge_gl β N).comp L.emb_cont).mul ((ArchimedeanWhittakerTheory.GaugeIntegrability₃.continuous_gauge_gl β' 0).comp L.emb_cont) |>.mul (continuous_norm_glDet.rpow_const fun h => .inl (ArchimedeanWhittakerTheory.GaugeIntegrability₃.norm_glDet_ne_zero h)))
    (fun h => mul_nonneg (mul_nonneg (gauge_nonneg_gl₂ _ _ _) (gauge_nonneg_gl₂ _ _ _)) (Real.rpow_nonneg (norm_nonneg _) _)) fun t k hk => ?_
  have q := prod_f d0 (add_nonneg hβ hβ') hσ hN t
  have g2 := whittakerGauge_embedding_le hd β' 0 t hk
  simp only [pow_zero, inv_one, Finset.prod_const_one, mul_one] at g2
  rw [one_mul]
  calc _ ≤ ((∏ a, exp (dk 𝕜 * ((rhoB m a).re + d / 2) * t a) * mx (t a) ^ (dk 𝕜 * β)) * ∏ a, ((1 + exp (t a)) ^ N)⁻¹) *
        (∏ a, exp (dk 𝕜 * ((rhoB m a).re + d / 2) * t a) * mx (t a) ^ (dk 𝕜 * β')) * ∏ a, exp (t a * (dk 𝕜 * (σ - d))) := by
        rw [norm_det_expDiagonal_mul_rpow t hk]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (whittakerGauge_embedding_le hd β N t hk) g2 (gauge_nonneg_gl₂ _ _ _)
          (mul_nonneg (Finset.prod_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (maxExp_pos _).le _))
            (Finset.prod_nonneg fun a _ => by positivity)))
          (Finset.prod_nonneg fun a _ => (Real.exp_pos _).le)
    _ = (∏ a, exp (dk 𝕜 * σ * t a) * mx (t a) ^ (dk 𝕜 * (β + β')) * ((1 + exp (t a)) ^ N)⁻¹) *
        exp (2 * dk 𝕜 * ∑ i, (rhoB m i).re * t i) := by
        rw [exp_rho, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ => coordB _ _ _ _ _ _ _ _
    _ ≤ _ := by gcongr
theorem op_le (x : Matrix (Fin n) (Fin n) ℂ) : ‖x‖ ≤ ∑ i, ∑ j, ‖x i j‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h : (Finset.univ.sup fun i => ∑ j, ‖x i j‖₊) ≤ ∑ i, ∑ j, ‖x i j‖₊ :=
    Finset.sup_le fun i _ => Finset.single_le_sum (f := fun i => ∑ j, ‖x i j‖₊) (fun _ _ => by positivity) (Finset.mem_univ i)
  simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.2 h
theorem hM_ge (x : Gc n) : 1 ≤ hM x := by
  unfold hM
  have a := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (x.val i j)
  have b := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg ((x⁻¹).val i j)
  linarith
theorem Bd_le (x : Gc n) : ArchimedeanWhittakerTheory.Jac.Bd x ≤ ((1 + (n : ℝ)) * hM x) ^ n := by
  show ((1 + (n : ℝ)) * (1 + ‖x.val‖ + ‖(x⁻¹).val‖)) ^ n ≤ _
  have := op_le x.val
  have := op_le (x⁻¹).val
  have h : 1 + ‖x.val‖ + ‖(x⁻¹).val‖ ≤ hM x := by unfold hM; linarith
  have : 0 ≤ ‖x.val‖ := norm_nonneg _
  have : 0 ≤ ‖(x⁻¹).val‖ := norm_nonneg _
  gcongr
theorem gt1 (β : ℝ) (N : ℕ) (hβ : 0 ≤ β) : ∃ (C : ℝ) (r : ℕ), ∀ g x : Gc n, gg β N (g * x) ≤ C * hM x ^ r * gg β N g := by
  set A : ℝ := ∑ a : Fin n, (|dk ℂ * (rhoB n a).re| + dk ℂ * β) with hA
  set M : ℕ := ⌈A⌉₊ + 2 * N * Fintype.card (NP n) with hMM
  refine ⟨(((1 + (n : ℝ)) ^ n) ^ 2) ^ M, 2 * n * M, fun g x => ?_⟩
  have B1 : 1 ≤ ArchimedeanWhittakerTheory.Jac.Bd x := ArchimedeanWhittakerTheory.Jac.Bd_ge x
  have T1 : 1 ≤ ArchimedeanWhittakerTheory.Jac.Bd x ^ 2 := one_le_pow₀ B1
  have T0 : 0 < ArchimedeanWhittakerTheory.Jac.Bd x ^ 2 := by linarith
  refine (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_le_of_iwasawaDiagonal_comparable N T1 hβ (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.dI_mul_le_Bd_sq_mul g x) (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.dI_le_Bd_sq_mul_dI_mul g x)).trans
    (mul_le_mul_of_nonneg_right ?_ (gauge_nonneg_gl₂ _ _ _))
  have e1 : (∏ a : Fin n, (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ |dk ℂ * (rhoB n a).re| * (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ (dk ℂ * β)) = (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ A := by
    rw [hA, Real.rpow_sum_of_pos T0]
    exact Finset.prod_congr rfl fun a _ => (Real.rpow_add T0 _ _).symm
  have e2 : (∏ p : NP n, ((ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ 2) ^ N) = (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ (2 * N * Fintype.card (NP n)) := by
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul, ← pow_mul]
    congr 1; ring
  rw [e1, e2]
  have e3 : (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ A ≤ (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ ⌈A⌉₊ := by
    have := Real.rpow_le_rpow_of_exponent_le T1 (Nat.le_ceil A)
    rwa [Real.rpow_natCast] at this
  have e4 : ArchimedeanWhittakerTheory.Jac.Bd x ^ 2 ≤ ((1 + (n : ℝ)) ^ n) ^ 2 * hM x ^ (2 * n) := by
    have := pow_le_pow_left₀ (by linarith) (Bd_le x) 2
    refine this.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow]; ring
  calc _ ≤ (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ ⌈A⌉₊ * (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ (2 * N * Fintype.card (NP n)) := by gcongr
    _ = (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ M := by rw [hMM, pow_add]
    _ ≤ (((1 + (n : ℝ)) ^ n) ^ 2 * hM x ^ (2 * n)) ^ M := pow_le_pow_left₀ T0.le e4 _
    _ = _ := by rw [mul_pow, ← pow_mul (hM x)]
theorem gt2 : GT2 := by
  refine ⟨fun n β N hβ => gt1 β N hβ, fun m n h β β' σ hβ hβ' hσ => ?_⟩
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_lt h
  set N := ⌈2 * (dk ℂ : ℝ) * σ⌉₊ with hN
  have hN' : Fin m → 2 * (dk ℂ : ℝ) * σ ≤ N := fun _ => Nat.le_ceil _
  have a := part2a (𝕜 := ℂ) (d := D + 1) (by omega) β β' σ hβ hβ' hσ hN'
  have b := part2b (𝕜 := ℂ) (d := D + 1) (by omega) β β' σ hβ hβ' hσ hN'
  have e2 : (dk ℂ : ℝ) = 2 := by simp [dk]
  refine ⟨N, ?_, ?_⟩
  · refine a.congr (.of_forall fun t => ?_)
    simp only
    rw [emb_eq (d := D + 1) h.le t, e2]
    congr 3
    push_cast; ring
  · refine b.congr (.of_forall fun t => ?_)
    simp only
    rw [emb_eq (d := D + 1) h.le t, e2]
    congr 3
    push_cast; ring
end CyclicBaseChange.I.GaugeIntegrability
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GaugeIntegrability
open ArchimedeanWhittakerTheory.GodementSections AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr Real ArchimedeanWhittakerTheory.GaugeIntegrability₃
variable {M j r : ℕ}
def wt (M : ℕ) {j : ℕ} (t : Gc j) : ℝ := ‖dt t‖ ^ (2 * (1 - ((M : ℝ) - j)))
def WhittakerProductIntegrand (W W' : Fin r → Fn M) (h : j ≤ M) (y x : Gc M) (t : Gc j) : ℂ :=
  (∑ i, W i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * y) * W' i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * x)) * (wt M t : ℂ)
def WhittakerProductIntegral (W W' : Fin r → Fn M) (h : j ≤ M) (y x : Gc M) : ℂ := ∫ t, WhittakerProductIntegrand W W' h y x t ∂νS ℂ j
structure Hy (b : Bool) (α : ℝ) (W W' : Fin r → Fn M) : Prop where
  a0 : 0 ≤ α
  a1 : α < 1 / 2
  w : ∀ i, Wh0 b α (W i)
  w' : ∀ i, WhittakerWithSharpGauge (!b) α (W' i)
theorem E_cont (h : j ≤ M) : Continuous (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h : Gc j → Gc M) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have : (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h : Gc j → Gc (j + d)) = L.emb d := funext (emb_eq h)
  rw [this]; exact L.emb_cont
theorem wt_cont : Continuous (wt M : Gc j → ℝ) := continuous_norm_glDet.rpow_const fun h => .inl (ArchimedeanWhittakerTheory.GaugeIntegrability₃.norm_glDet_ne_zero h)
theorem wt_nn (t : Gc j) : 0 ≤ wt M t := Real.rpow_nonneg (norm_nonneg _) _
theorem continuous_matrixHeight_complexGL : Continuous (hM : Gc M → ℝ) := by
  unfold hM
  refine (continuous_const.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ => ?_)).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ => ?_)
  · exact (Continuous.matrix_elem Units.continuous_val i c).norm
  · exact (Continuous.matrix_elem (Units.continuous_val.comp continuous_inv) i c).norm
variable {b : Bool} {α : ℝ} {W W' : Fin r → Fn M}
theorem continuous_whittakerProductIntegrand (H : Hy b α W W') (h : j ≤ M) (y x : Gc M) : Continuous (WhittakerProductIntegrand W W' h y x) := by
  unfold WhittakerProductIntegrand
  refine Continuous.mul (continuous_finsetSum _ fun i _ => ?_) (Complex.continuous_ofReal.comp wt_cont)
  exact ((H.w i).1.comp ((E_cont h).mul continuous_const)).mul ((H.w' i).cont.comp ((E_cont h).mul continuous_const))
theorem dom (g2 : GT2) (H : Hy b α W W') (h : j < M) : ∃ (Φ : Gc j → ℝ) (A : ℝ) (q : ℕ), Integrable Φ (νS ℂ j) ∧ 0 ≤ A ∧ (∀ t, 0 ≤ Φ t) ∧
    ∀ y x t, ‖WhittakerProductIntegrand W W' h.le y x t‖ ≤ A * hM y ^ q * hM x ^ q * Φ t := by
  have ε0 : 0 < (1 / 2 - α) / 2 := by linarith [H.a1]
  set ε := (1 / 2 - α) / 2 with hε
  set β := α + ε with hβ
  have β0 : 0 ≤ β := by linarith [H.a0]
  obtain ⟨N, -, hint⟩ := g2.2 j M h β β 1 β0 β0 (by linarith [H.a1])
  obtain ⟨C1, r1, h1⟩ := g2.1 M β 0 β0
  obtain ⟨C2, r2, h2⟩ := g2.1 M β N β0
  choose c hc using fun i => (H.w i).2.2 ε ε0
  choose c' hc' using fun i => (H.w' i).bd ε ε0 N
  refine ⟨fun t => gg β N (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t) * gg β 0 (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t) * wt M t, (∑ i, |c i| * |c' i|) * (|C1| * |C2|), r1 + r2, hint,
    by positivity, fun t => mul_nonneg (mul_nonneg (gauge_nonneg_gl₂ _ _ _) (gauge_nonneg_gl₂ _ _ _)) (wt_nn _), fun y x t => ?_⟩
  set g := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t
  have u1 : ∀ y : Gc M, gg β 0 (g * y) ≤ |C1| * hM y ^ (r1 + r2) * gg β 0 g := fun y => by
    have hy : hM y ^ r1 ≤ hM y ^ (r1 + r2) := pow_le_pow_right₀ (hM_ge y) (by omega)
    have := gauge_nonneg_gl₂ (𝕜 := ℂ) β 0 g
    have : 0 ≤ hM y ^ r1 := pow_nonneg (by linarith [hM_ge y]) _
    refine (h1 g y).trans (mul_le_mul_of_nonneg_right ?_ (gauge_nonneg_gl₂ _ _ _))
    exact mul_le_mul (le_abs_self _) hy this (abs_nonneg _)
  have u2 : ∀ y : Gc M, gg β N (g * y) ≤ |C2| * hM y ^ (r1 + r2) * gg β N g := fun y => by
    have hy : hM y ^ r2 ≤ hM y ^ (r1 + r2) := pow_le_pow_right₀ (hM_ge y) (by omega)
    have : 0 ≤ hM y ^ r2 := pow_nonneg (by linarith [hM_ge y]) _
    refine (h2 g y).trans (mul_le_mul_of_nonneg_right ?_ (gauge_nonneg_gl₂ _ _ _))
    exact mul_le_mul (le_abs_self _) hy this (abs_nonneg _)
  have my : 0 ≤ hM y ^ (r1 + r2) := pow_nonneg (by linarith [hM_ge y]) _
  have mx' : 0 ≤ hM x ^ (r1 + r2) := pow_nonneg (by linarith [hM_ge x]) _
  have n1 := gauge_nonneg_gl₂ (𝕜 := ℂ) β 0 g
  have n2 := gauge_nonneg_gl₂ (𝕜 := ℂ) β N g
  have w0 := wt_nn (M := M) t
  have e1 : ∀ i, ‖W i (g * y) * W' i (g * x)‖ ≤ (|c i| * |c' i|) * (|C1| * |C2|) * hM y ^ (r1 + r2) * hM x ^ (r1 + r2) * (gg β N g * gg β 0 g) := fun i => by
    have a1 : ‖W i (g * y)‖ ≤ |c i| * (|C1| * hM y ^ (r1 + r2) * gg β 0 g) :=
      (hc i _).trans (mul_le_mul (le_abs_self _) (u1 y) (gauge_nonneg_gl₂ _ _ _) (abs_nonneg _))
    have a2 : ‖W' i (g * x)‖ ≤ |c' i| * (|C2| * hM x ^ (r1 + r2) * gg β N g) :=
      (hc' i _).trans (mul_le_mul (le_abs_self _) (u2 x) (gauge_nonneg_gl₂ _ _ _) (abs_nonneg _))
    rw [norm_mul]
    refine (mul_le_mul a1 a2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  have e2 : ‖∑ i, W i (g * y) * W' i (g * x)‖ ≤ (∑ i, |c i| * |c' i|) * (|C1| * |C2|) * hM y ^ (r1 + r2) * hM x ^ (r1 + r2) * (gg β N g * gg β 0 g) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => e1 i).trans (le_of_eq (by
      simp only [Finset.sum_mul])))
  unfold WhittakerProductIntegrand
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg w0]
  refine (mul_le_mul_of_nonneg_right e2 w0).trans (le_of_eq ?_)
  ring
theorem integrable_whittakerProductIntegrand (g2 : GT2) (H : Hy b α W W') (h : j < M) (y x : Gc M) : Integrable (WhittakerProductIntegrand W W' h.le y x) (νS ℂ j) := by
  obtain ⟨Φ, A, q, hΦ, A0, p0, hb⟩ := dom g2 H h
  exact Integrable.mono' (hΦ.const_mul (A * hM y ^ q * hM x ^ q)) (continuous_whittakerProductIntegrand H h.le y x).aestronglyMeasurable
    (.of_forall fun t => hb y x t)
theorem continuous_whittakerProductIntegral (g2 : GT2) (H : Hy b α W W') (h : j < M) (y x : Gc M) :
    Continuous fun g : Gc M => WhittakerProductIntegral W W' h.le (g * y) (g * x) := by
  obtain ⟨Φ, A, q, hΦ, A0, p0, hb⟩ := dom g2 H h
  refine continuous_iff_continuousAt.2 fun g0 => ?_
  have cy : Continuous fun g : Gc M => hM (g * y) := continuous_matrixHeight_complexGL.comp (continuous_id.mul continuous_const)
  have cx : Continuous fun g : Gc M => hM (g * x) := continuous_matrixHeight_complexGL.comp (continuous_id.mul continuous_const)
  have ey : ∀ᶠ g in 𝓝 g0, hM (g * y) < hM (g0 * y) + 1 := cy.continuousAt.eventually_lt continuousAt_const (by simp) |>.mono fun _ h => h
  have ex : ∀ᶠ g in 𝓝 g0, hM (g * x) < hM (g0 * x) + 1 := cx.continuousAt.eventually_lt continuousAt_const (by simp) |>.mono fun _ h => h
  refine continuousAt_of_dominated (bound := fun t => A * (hM (g0 * y) + 1) ^ q * (hM (g0 * x) + 1) ^ q * Φ t)
    (.of_forall fun g => (continuous_whittakerProductIntegrand H h.le _ _).aestronglyMeasurable) ?_ (hΦ.const_mul _) (.of_forall fun t => ?_)
  · filter_upwards [ey, ex] with g h1 h2
    refine .of_forall fun t => (hb _ _ t).trans ?_
    have := p0 t
    have a1 := hM_ge (g * y)
    have a2 := hM_ge (g * x)
    have b1 : 0 ≤ hM (g * y) := by linarith
    have b2 : 0 ≤ hM (g * x) := by linarith
    have b3 := hM_ge (g0 * y)
    have b4 : 0 ≤ A * (hM (g0 * y) + 1) ^ q := mul_nonneg A0 (pow_nonneg (by linarith) _)
    gcongr
  · refine Continuous.continuousAt (f := fun g : Gc M => WhittakerProductIntegrand W W' h.le (g * y) (g * x) t) ?_
    unfold WhittakerProductIntegrand
    refine Continuous.mul (continuous_finsetSum _ fun i _ => ?_) continuous_const
    exact ((H.w i).1.comp (continuous_const.mul (continuous_id.mul continuous_const))).mul
      ((H.w' i).cont.comp (continuous_const.mul (continuous_id.mul continuous_const)))
theorem ps_mul (b : Bool) (a : ℂ) : ps b a * ps (!b) a = 1 := by
  cases b <;> simp [ps, ← Complex.exp_add]
theorem whittakerProductIntegrand_unipotent_mul (H : Hy b α W W') (h : j ≤ M) (y x : Gc M) {u : Gc j} (hu : SymplecticTransfer.UniT u) (t : Gc j) :
    WhittakerProductIntegrand W W' h y x (u * t) = WhittakerProductIntegrand W W' h y x t := by
  have e1 : ∀ i, W i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h (u * t) * y) = ps b (SymplecticTransfer.supA (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h u).val) * W i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * y) := fun i => by
    rw [map_mul, mul_assoc]; exact (H.w i).2.1 _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni h hu) _
  have e2 : ∀ i, W' i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h (u * t) * x) = ps (!b) (SymplecticTransfer.supA (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h u).val) * W' i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * x) := fun i => by
    rw [map_mul, mul_assoc]; exact (H.w' i).ne _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni h hu) _
  have d1 : dt u = 1 := by
    rw [dt, Matrix.det_of_isUpperTriangular (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.uni_tri hu)]
    exact Finset.prod_eq_one fun a _ => by rw [hu a a le_rfl]; simp
  have e3 : wt M (u * t) = wt M t := by
    unfold wt
    rw [show dt (u * t) = dt u * dt t by simp [dt, Matrix.det_mul], d1, one_mul]
  unfold WhittakerProductIntegrand
  rw [e3]
  simp only [e1, e2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (W i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * y) * W' i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * x)) * ps_mul b (SymplecticTransfer.supA (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h u).val)
theorem whittakerProductIntegral_unitary_mul (hI : IwasawaMeasureFormula) (H : Hy b α W W') (h : j ≤ M) {k : Gc j} (hk : k ∈ MaximalCompactGL ℂ j) (y x : Gc M) :
    WhittakerProductIntegral W W' h (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h k * y) (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h k * x) = WhittakerProductIntegral W W' h y x := by
  obtain ⟨-, -, -, -, -, -, -, last⟩ := hI ℂ j
  have := (last (WhittakerProductIntegrand W W' h y x) (continuous_whittakerProductIntegrand H h y x).measurable (fun u hu g => whittakerProductIntegrand_unipotent_mul H h y x hu g)).1 k
  unfold WhittakerProductIntegral
  rw [← this]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have d1 : ‖dt k‖ = 1 := ArchimedeanWhittakerTheory.Jac.K_det hk
  have e3 : wt M (t * k) = wt M t := by
    unfold wt
    rw [show dt (t * k) = dt t * dt k by simp [dt, Matrix.det_mul], norm_mul, d1, mul_one]
  simp only [WhittakerProductIntegrand, e3, map_mul, mul_assoc]
end CyclicBaseChange.I.GaugeIntegrability
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GaugeIntegrability
open ArchimedeanWhittakerTheory.GodementSections AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr Real ArchimedeanWhittakerTheory.GaugeIntegrability₃
section gen
variable {X V : Type} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
theorem wd_int' {u : X → ℝ} (hu : Integrable u ν) {φ : X → ℂ} :
    ∫ x, φ x ∂(ν.withDensity fun y => ENNReal.ofReal (u y)) = ∫ y, (max (u y) 0 : ℝ) * φ y ∂ν := by
  exact integral_withDensity_eq_integral_smul₀ hu.1.aemeasurable.real_toNNReal _
theorem wd_sub' {u : X → ℝ} (hu : Integrable u ν) {φ : X → ℂ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) :
    ∫ y, (u y : ℂ) * φ y ∂ν = ∫ x, φ x ∂(ν.withDensity fun y => ENNReal.ofReal (u y)) -
      ∫ x, φ x ∂(ν.withDensity fun y => ENNReal.ofReal ((-u) y)) := by
  have hb : ∀ w : X → ℝ, Integrable w ν → Integrable (fun y => (max (w y) 0 : ℝ) * φ y) ν := fun w hw =>
    hw.pos_part.ofReal.mul_bdd hφ.aestronglyMeasurable (.of_forall fun y => hC _)
  rw [wd_int' hu, wd_int' hu.neg, ← integral_sub (hb _ hu) (hb _ hu.neg)]
  congr 1; ext y
  rw [← sub_mul, ← Complex.ofReal_sub, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
theorem push_real {u : X → ℝ} (hu : Integrable u ν) {Q : X → V} (hQ : Measurable Q)
    (h : ∀ L : StrongDual ℝ V, ∫ z, (u z : ℂ) * Complex.exp (L (Q z) * Complex.I) ∂ν = 0)
    {ψ : V → ℂ} (hψ : Measurable ψ) {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) : ∫ z, (u z : ℂ) * ψ (Q z) ∂ν = 0 := by
  have := FiniteDimensional.complete ℝ V
  have fin : ∀ w : X → ℝ, Integrable w ν → IsFiniteMeasure (ν.withDensity fun y => ENNReal.ofReal (w y)) :=
    fun w hw => isFiniteMeasure_withDensity_ofReal hw.2
  have f1 := fin _ hu
  have f2 := fin _ hu.neg
  have e : (ν.withDensity fun y => ENNReal.ofReal (u y)).map Q = (ν.withDensity fun y => ENNReal.ofReal ((-u) y)).map Q :=
    Measure.ext_of_charFunDual (funext fun L => by
      have m : Measurable fun v : V => Complex.exp (L v * Complex.I) := by fun_prop
      rw [charFunDual_apply, charFunDual_apply, integral_map hQ.aemeasurable m.aestronglyMeasurable,
        integral_map hQ.aemeasurable m.aestronglyMeasurable, ← sub_eq_zero,
        ← wd_sub' hu (C := 1) (by fun_prop) fun x => (Complex.norm_exp_ofReal_mul_I _).le, h])
  rw [wd_sub' hu (φ := fun z => ψ (Q z)) (hψ.comp hQ) (fun x => hC _), sub_eq_zero,
    ← integral_map hQ.aemeasurable hψ.aestronglyMeasurable, ← integral_map hQ.aemeasurable hψ.aestronglyMeasurable, e]
theorem push {φ : X → ℂ} (hi : Integrable φ ν) {Q : X → V} (hQ : Measurable Q)
    (h : ∀ L : StrongDual ℝ V, ∫ z, φ z * Complex.exp (L (Q z) * Complex.I) ∂ν = 0)
    {ψ : V → ℂ} (hψ : Measurable ψ) {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) : ∫ z, φ z * ψ (Q z) ∂ν = 0 := by
  have mE : ∀ L : StrongDual ℝ V, AEStronglyMeasurable (fun z => Complex.exp (L (Q z) * Complex.I)) ν := fun L =>
    (by fun_prop : Measurable fun v : V => Complex.exp (L v * Complex.I)).comp hQ |>.aestronglyMeasurable
  have hm : ∀ L : StrongDual ℝ V, Integrable (fun z => φ z * Complex.exp (L (Q z) * Complex.I)) ν := fun L =>
    hi.mul_bdd (mE L) (.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have hci : Integrable (fun z => conj (φ z)) ν :=
    hi.mono (Complex.continuous_conj.comp_aestronglyMeasurable hi.1) (.of_forall fun z => by simp)
  have hmc : ∀ L : StrongDual ℝ V, Integrable (fun z => conj (φ z) * Complex.exp (L (Q z) * Complex.I)) ν := fun L =>
    hci.mul_bdd (mE L) (.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have hc : ∀ L : StrongDual ℝ V, ∫ z, conj (φ z) * Complex.exp (L (Q z) * Complex.I) ∂ν = 0 := fun L => by
    have e : ∀ z, conj (φ z) * Complex.exp (L (Q z) * Complex.I) = conj (φ z * Complex.exp ((-L) (Q z) * Complex.I)) := fun z => by
      rw [map_mul, ← Complex.exp_conj]; congr 2; simp [Complex.conj_ofReal]
    simp_rw [e, integral_conj, h (-L), map_zero]
  have hre := push_real (ν := ν) hi.re hQ (fun L => by
    have e : ∀ z, ((RCLike.re (φ z) : ℝ) : ℂ) * Complex.exp (L (Q z) * Complex.I) =
        (φ z * Complex.exp (L (Q z) * Complex.I) + conj (φ z) * Complex.exp (L (Q z) * Complex.I)) / 2 := fun z => by
      rw [← add_mul, show RCLike.re (φ z) = (φ z).re from rfl, Complex.add_conj]; push_cast; ring
    simp_rw [e, integral_div, integral_add (hm L) (hmc L), h L, hc L]; simp) hψ hC
  have him := push_real (ν := ν) hi.im hQ (fun L => by
    have e : ∀ z, ((RCLike.im (φ z) : ℝ) : ℂ) * Complex.exp (L (Q z) * Complex.I) =
        (φ z * Complex.exp (L (Q z) * Complex.I) - conj (φ z) * Complex.exp (L (Q z) * Complex.I)) / (2 * Complex.I) := fun z => by
      rw [← sub_mul, show RCLike.im (φ z) = (φ z).im from rfl, Complex.sub_conj]; push_cast
      field_simp
    simp_rw [e, integral_div, integral_sub (hm L) (hmc L), h L, hc L]; simp) hψ hC
  have hψi : ∀ {w : X → ℝ}, Integrable w ν → Integrable (fun z => (w z : ℂ) * ψ (Q z)) ν := fun hw =>
    hw.ofReal.mul_bdd (hψ.comp hQ).aestronglyMeasurable (.of_forall fun z => hC _)
  have : ∀ z, φ z * ψ (Q z) = ((RCLike.re (φ z) : ℝ) : ℂ) * ψ (Q z) + Complex.I * (((RCLike.im (φ z) : ℝ) : ℂ) * ψ (Q z)) := fun z => by
    conv_lhs => rw [← Complex.re_add_im (φ z)]
    simp only [show ∀ w : ℂ, RCLike.re w = w.re from fun _ => rfl, show ∀ w : ℂ, RCLike.im w = w.im from fun _ => rfl]
    ring
  simp_rw [this]
  rw [integral_add (hψi hi.re) ((hψi hi.im).const_mul _), integral_const_mul, hre, him]
  simp
end gen
theorem dual_xi {q : ℕ} (b : Bool) (L : StrongDual ℝ (Fin q → ℂ)) :
    ∃ ξ : Fin q → ℂ, ∀ v, ps b (ξ ⬝ᵥ v) = Complex.exp (L v * Complex.I) := by
  set e : ℝ := if b then 1 else -1 with he
  have e2 : e * e = 1 := by rw [he]; split_ifs <;> norm_num
  set c : Fin q → ℝ := fun i => L (Pi.single i 1) with hc
  set c' : Fin q → ℝ := fun i => L (Pi.single i Complex.I) with hc'
  refine ⟨fun i => ((e / (4 * π) : ℝ) : ℂ) * ((c i : ℂ) - (c' i : ℂ) * Complex.I), fun v => ?_⟩
  have hL : L v = ∑ i, ((v i).re * c i + (v i).im * c' i) := by
    have : v = ∑ i, ((v i).re • (Pi.single i 1 : Fin q → ℂ) + (v i).im • (Pi.single i Complex.I : Fin q → ℂ)) := by
      funext a
      rw [Finset.sum_apply, Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_apply, hi.symm]) (by simp)]
      simp [Complex.re_add_im]
    conv_lhs => rw [this, map_sum]
    simp [hc, hc']
  have hr : RCLike.re (((fun i => ((e / (4 * π) : ℝ) : ℂ) * ((c i : ℂ) - (c' i : ℂ) * Complex.I)) ⬝ᵥ v)) = e / (4 * π) * L v := by
    have key : ∀ (u c c' : ℝ) (w : ℂ), ((u : ℂ) * ((c : ℂ) - (c' : ℂ) * Complex.I) * w).re = u * (w.re * c + w.im * c') := fun u c c' w => by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hL, dotProduct, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => key _ _ _ _
  have hd : (dk ℂ : ℝ) = 2 := by simp [dk]
  have : (if b then (1 : ℂ) else -1) = (e : ℂ) := by rw [he]; split_ifs <;> simp
  rw [ps, hr, hd, this]
  congr 1
  have p0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e2' : (e : ℂ) * e = 1 := by exact_mod_cast e2
  rw [← one_mul ((L v : ℂ) * Complex.I), ← e2']
  push_cast
  field_simp
  ring
variable {M j r : ℕ} {b : Bool} {α : ℝ} {W W' : Fin r → Fn M}
theorem Fq_xk_mul (H : Hy b α W W') (h : j < M) (y x : Gc M) (ξ : Fin j → ℂ) (t : Gc j) :
    WhittakerProductIntegrand W W' h.le y (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk h ξ * x) t = WhittakerProductIntegrand W W' h.le y x t * ps (!b) (ξ ⬝ᵥ lr t) := by
  have e : ∀ i, W' i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t * (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk h ξ * x)) = ps (!b) (ξ ⬝ᵥ lr t) * W' i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t * x) := fun i => by
    rw [← mul_assoc, LocalHarmonicAnalysis.MirabolicRankinSelberg.embed_mul_columnUnipotent, mul_assoc, (H.w' i).ne _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk h _), LocalHarmonicAnalysis.MirabolicRankinSelberg.supA_xk_eq_dotProduct, lr,
      dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  unfold WhittakerProductIntegrand
  simp only [e]
  have : ∑ i, W i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t * y) * (ps (!b) (ξ ⬝ᵥ lr t) * W' i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t * x)) =
      (∑ i, W i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t * y) * W' i (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h.le t * x)) * ps (!b) (ξ ⬝ᵥ lr t) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring
theorem fourier (g2 : GT2) (H : Hy b α W W') (h : j < M) (hS : ∀ y x, WhittakerProductIntegral W W' h.le y x = 0) (y x : Gc M)
    {ψ : (Fin j → ℂ) → ℂ} (hψ : Measurable ψ) {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) :
    ∫ t, WhittakerProductIntegrand W W' h.le y x t * ψ (lr t) ∂νS ℂ j = 0 := by
  refine push (integrable_whittakerProductIntegrand g2 H h y x) lr_cont.measurable (fun L => ?_) hψ hC
  obtain ⟨ξ, hξ⟩ := dual_xi (!b) L
  have := hS y (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk h ξ * x)
  unfold WhittakerProductIntegral at this
  simp only [Fq_xk_mul H h, hξ] at this
  exact this
theorem pos_contr {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [μ.IsOpenPosMeasure]
    {D : Set Y} (hD : IsOpen D) (hn : D.Nonempty) {Φ : Y → ℂ} {ω : Y → ℝ} (hω : ∀ p, 0 < ω p) (hi : IntegrableOn (fun p => (ω p : ℂ) * Φ p) D μ)
    (hz : ∫ p in D, (ω p : ℂ) * Φ p ∂μ = 0) {c : ℂ} (hc : ∀ p ∈ D, ‖Φ p - c‖ ≤ ‖c‖ / 2) : c = 0 := by
  by_contra c0
  have n0 : 0 < ‖c‖ := norm_pos_iff.2 c0
  set R : Y → ℝ := fun p => (conj c * ((ω p : ℂ) * Φ p)).re with hR
  have hRi : IntegrableOn R D μ := (hi.const_mul (conj c)).re
  have hz' : ∫ p in D, R p ∂μ = 0 := by
    have := integral_re (hi.const_mul (conj c))
    simp only [RCLike.re_to_complex] at this
    rw [hR, this, integral_const_mul, hz]; simp
  have hpos : ∀ p ∈ D, 0 < R p := fun p hp => by
    have h1 : R p = ω p * (conj c * Φ p).re := by
      simp only [hR]
      rw [mul_left_comm, Complex.re_ofReal_mul]
    have h2 : (conj c * (Φ p - c)).re ≥ -(‖c‖ * (‖c‖ / 2)) := by
      have := Complex.abs_re_le_norm (conj c * (Φ p - c))
      rw [norm_mul, Complex.norm_conj] at this
      have h3 := mul_le_mul_of_nonneg_left (hc p hp) (norm_nonneg c)
      have := neg_abs_le (conj c * (Φ p - c)).re
      linarith
    have h4 : (conj c * c).re = ‖c‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h5 : (conj c * Φ p).re = (conj c * (Φ p - c)).re + (conj c * c).re := by
      rw [← Complex.add_re]; congr 1; ring
    rw [h1]
    refine mul_pos (hω p) ?_
    nlinarith
  have h0 : 0 < ∫ p in D, R p ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' hD.measurableSet).2 (.of_forall fun p hp => (hpos p hp).le)) hRi]
    refine (hD.measure_pos μ hn).trans_le (measure_mono fun p hp => ⟨?_, hp⟩)
    exact (hpos p hp).ne'
  linarith
end CyclicBaseChange.I.GaugeIntegrability
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GaugeIntegrability
open ArchimedeanWhittakerTheory.GodementSections AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr Real ArchimedeanWhittakerTheory.GaugeIntegrability₃
variable {q j : ℕ}
theorem continuous_expDiagonal_complex : Continuous (dg : (Fin j → ℝ) → Gc j) := by
  have inv : ∀ t : Fin j → ℝ, (dg t : Gc j)⁻¹ = dg (-t) := fun t => inv_eq_of_mul_eq_one_right (Units.ext (by
    rw [Units.val_mul, expDiagonal_val, expDiagonal_val, diagonal_mul_diagonal, Units.val_one, ← diagonal_one]
    congr 1; funext i
    rw [← RCLike.ofReal_mul, ← Real.exp_add]; simp))
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : ((↑) ∘ (dg : (Fin j → ℝ) → Gc j)) = fun t => diagonal fun i => ((exp (t i) : ℝ) : ℂ) := funext fun t => expDiagonal_val t
    rw [this]
    exact Continuous.matrix_diagonal (by fun_prop)
  · have : (fun t : Fin j → ℝ => (((dg t : Gc j)⁻¹ : Gc j) : Matrix (Fin j) (Fin j) ℂ)) = fun t => diagonal fun i => ((exp (-t i) : ℝ) : ℂ) :=
      funext fun t => by rw [inv, expDiagonal_val]; rfl
    rw [this]
    exact Continuous.matrix_diagonal (by fun_prop)
def rh (j : ℕ) (τ : Fin j → ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp (-(2 * dk ℂ * ∑ i, (rhoB j i).re * τ i)))
theorem measurable_rh : Measurable (rh j) := ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
theorem nu_eval {f : Gc j → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂νS ℂ j = ∫⁻ τ, rh j τ * ∫⁻ k, f (dg τ * k.1) ∂hm (MaximalCompactGL ℂ j) := by
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ j)
  have m : Continuous fun p : (Fin j → ℝ) × MaximalCompactGL ℂ j => (dg p.1 : Gc j) * p.2.1 :=
    (continuous_expDiagonal_complex.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have m2 : Measurable fun p : (Fin j → ℝ) × MaximalCompactGL ℂ j => f (dg p.1 * p.2.1) := hf.comp m.measurable
  unfold νS
  rw [lintegral_map hf m.measurable, lintegral_prod _ m2.aemeasurable]
  change ∫⁻ x, (∫⁻ y, f (dg x * y.1) ∂hm (MaximalCompactGL ℂ j)) ∂(volume.withDensity (rh j)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_rh m2.lintegral_prod_right']
  rfl
def sn (τ : Fin q → ℝ) (s : ℝ) : Fin (q + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun i => τ i + s) s
theorem shift {H : (Fin (q + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) : ∫⁻ τ, H τ = ∫⁻ s : ℝ, ∫⁻ τ : Fin q → ℝ, H (sn τ s) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) (Fin.last q)).symm
  have e : ∫⁻ τ, H τ = ∫⁻ p : ℝ × (Fin q → ℝ), H ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last q)).symm p) ∂(volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (mp.lintegral_comp hH).symm
  have hm2 : Measurable fun p : ℝ × (Fin q → ℝ) => H ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last q)).symm p) :=
    hH.comp (MeasurableEquiv.measurable _)
  rw [e, lintegral_prod _ hm2.aemeasurable]
  refine lintegral_congr fun s => ?_
  have : ∀ τ : Fin q → ℝ, (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last q)).symm (s, τ) = Fin.snoc (α := fun _ => ℝ) τ s := fun τ => by
    simp [MeasurableEquiv.piFinSuccAbove]
    rfl
  simp only [this]
  have h2 := lintegral_add_right_eq_self (μ := (volume : Measure (Fin q → ℝ))) (fun τ => H (Fin.snoc (α := fun _ => ℝ) τ s)) (fun _ => s)
  rw [← h2]
  rfl
theorem rho_sum (q : ℕ) : ∑ i : Fin q, (rhoB q i).re = 0 := by
  have h : ∀ q : ℕ, ∑ i ∈ Finset.range q, (i : ℝ) = (q : ℝ) * (q - 1) / 2 := fun q => by
    induction q with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have e : ∀ i : Fin q, (rhoB q i).re = ((q : ℝ) - 1) / 2 - i := fun i => by simp [rhoB]
  simp only [e]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) q, h]
  simp
  ring
theorem rh_succ_sn (τ : Fin q → ℝ) (s : ℝ) : rh (q + 1) (sn τ s) = rh q τ * ENNReal.ofReal (∏ a, exp (τ a * -2)) := by
  have hd : (dk ℂ : ℝ) = 2 := by simp [dk]
  unfold rh
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add]
  congr 2
  rw [Fin.sum_univ_castSucc]
  have e1 : (rhoB (q + 1) (Fin.last q)).re = -((q : ℝ) / 2) := by simp [rhoB]; ring
  have e2 : ∑ i : Fin q, (rhoB (q + 1) i.castSucc).re * sn τ s i.castSucc =
      ∑ i : Fin q, (rhoB q i).re * τ i + s * ∑ i : Fin q, (rhoB q i).re + 1 / 2 * ∑ i : Fin q, τ i + (q : ℝ) / 2 * s := by
    have : ∀ i : Fin q, (rhoB (q + 1) i.castSucc).re * sn τ s i.castSucc = (rhoB q i).re * τ i + s * (rhoB q i).re + 1 / 2 * τ i + 1 / 2 * s := fun i => by
      rw [rho_succ, sn, Fin.snoc_castSucc]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
    ring
  rw [e2, e1, rho_sum, sn, Fin.snoc_last, hd, ← Finset.sum_mul]
  ring
def sc (s : ℝ) : Gc (q + 1) := dg fun _ => s
theorem sc_comm (s : ℝ) (g : Gc (q + 1)) : g * sc s = sc s * g := Units.ext (by
  rw [Units.val_mul, Units.val_mul, sc, expDiagonal_val]
  ext a c
  rw [mul_diagonal, diagonal_mul, mul_comm])
theorem dg_sn_eq_em_mul_sc (τ : Fin q → ℝ) (s : ℝ) : (dg (sn τ s) : Gc (q + 1)) = ArchimedeanWhittakerTheory.GodementSections.em (dg τ) * sc s := Units.ext (by
  rw [Units.val_mul, expDiagonal_val, sc, expDiagonal_val, show (ArchimedeanWhittakerTheory.GodementSections.em (dg τ : Gc q)).val = LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (q + 1) (dg τ : Gc q).val from rfl]
  ext a c
  rw [mul_diagonal, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, expDiagonal_val]
  induction a using Fin.lastCases with
  | last =>
    rw [dif_neg (by simp)]
    induction c using Fin.lastCases with
    | last => simp [sn]
    | cast c => simp [diagonal_apply, Matrix.one_apply, Fin.ext_iff, (Fin.castSucc_lt_last c).ne']
  | cast a =>
    induction c using Fin.lastCases with
    | last =>
      rw [dif_neg (by simp)]
      simp [diagonal_apply, Matrix.one_apply, Fin.ext_iff, (Fin.castSucc_lt_last a).ne]
    | cast c =>
      rw [dif_pos (by simp)]
      by_cases h : a = c
      · subst h
        simp [sn, Complex.exp_add]
      · simp [diagonal_apply, h, Fin.ext_iff]
        intro e; exact absurd (Fin.ext e) h)
theorem sc_cont : Continuous (sc : ℝ → Gc (q + 1)) := continuous_expDiagonal_complex.comp (by fun_prop)
abbrev ScalarCompactMeasure (q : ℕ) : Measure (ℝ × MaximalCompactGL ℂ (q + 1)) := volume.prod (hm (MaximalCompactGL ℂ (q + 1)))
def ScalarCompactParametrization (p : ℝ × MaximalCompactGL ℂ (q + 1)) (t : Gc q) : Gc (q + 1) := ArchimedeanWhittakerTheory.GodementSections.em t * (sc p.1 * p.2.1)
def nw (t : Gc q) : ℝ := ‖dt t‖ ^ (-2 : ℝ)
theorem Ps_cont : Continuous fun z : (ℝ × MaximalCompactGL ℂ (q + 1)) × Gc q => ScalarCompactParametrization z.1 z.2 :=
  (em_cont.comp continuous_snd).mul ((sc_cont.comp (continuous_fst.comp continuous_fst)).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
theorem continuous_gaugeWeight : Continuous (nw : Gc q → ℝ) := continuous_norm_glDet.rpow_const fun h => .inl (ArchimedeanWhittakerTheory.GaugeIntegrability₃.norm_glDet_ne_zero h)
theorem fib_step {f : Gc (q + 1) → ℝ≥0∞} (hf : Measurable f) (s : ℝ) (τ : Fin q → ℝ) :
    rh (q + 1) (sn τ s) * ∫⁻ k, f (dg (sn τ s) * k.1) ∂hm (MaximalCompactGL ℂ (q + 1)) =
      rh q τ * ∫⁻ k' : MaximalCompactGL ℂ q, ∫⁻ k : MaximalCompactGL ℂ (q + 1), f (ScalarCompactParametrization (s, k) (dg τ * k'.1)) * ENNReal.ofReal (nw (dg τ * k'.1 : Gc q)) ∂hm (MaximalCompactGL ℂ (q + 1)) ∂hm (MaximalCompactGL ℂ q) := by
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ q)
  have := hm_isHaarMeasure (MaximalCompactGL ℂ (q + 1))
  have mD : Measurable fun k : MaximalCompactGL ℂ (q + 1) => f (ArchimedeanWhittakerTheory.GodementSections.em (dg τ) * (sc s * k.1)) :=
    hf.comp (continuous_const.mul (continuous_const.mul continuous_subtype_val)).measurable
  set c : ℝ≥0∞ := ENNReal.ofReal (∏ a, exp (τ a * -2)) with hc
  have hn : ∀ k' : MaximalCompactGL ℂ q, nw (dg τ * k'.1 : Gc q) = ∏ a, exp (τ a * -2) := fun k' => norm_det_expDiagonal_mul_rpow τ k'.2 (-2)
  have h2 : ∀ k' : MaximalCompactGL ℂ q, ∫⁻ k : MaximalCompactGL ℂ (q + 1), f (ScalarCompactParametrization (s, k) (dg τ * k'.1)) * ENNReal.ofReal (nw (dg τ * k'.1 : Gc q)) ∂hm (MaximalCompactGL ℂ (q + 1)) =
      (∫⁻ k : MaximalCompactGL ℂ (q + 1), f (ArchimedeanWhittakerTheory.GodementSections.em (dg τ) * (sc s * k.1)) ∂hm (MaximalCompactGL ℂ (q + 1))) * c := fun k' => by
    have mem : ArchimedeanWhittakerTheory.GodementSections.em k'.1 ∈ MaximalCompactGL ℂ (q + 1) := by rw [em_eq]; exact (L.emb_K (l := 1) k'.2).1
    set κ : MaximalCompactGL ℂ (q + 1) := ⟨_, mem⟩ with hκ
    have e : ∀ k : MaximalCompactGL ℂ (q + 1), ScalarCompactParametrization (s, k) (dg τ * k'.1) = ArchimedeanWhittakerTheory.GodementSections.em (dg τ) * (sc s * (κ * k).1) := fun k => by
      simp only [ScalarCompactParametrization, Subgroup.coe_mul, hκ]
      rw [show ArchimedeanWhittakerTheory.GodementSections.em (dg τ * k'.1 : Gc q) = ArchimedeanWhittakerTheory.GodementSections.em (dg τ) * ArchimedeanWhittakerTheory.GodementSections.em k'.1 by simp only [ArchimedeanWhittakerTheory.GodementSections.em, map_mul]]
      rw [mul_assoc, ← mul_assoc _ (sc s), sc_comm, mul_assoc]
    simp only [e, hn]
    have m3 : Measurable fun k : MaximalCompactGL ℂ (q + 1) => f (ArchimedeanWhittakerTheory.GodementSections.em (dg τ) * (sc s * (κ * k).1)) := mD.comp (measurable_const_mul κ)
    rw [lintegral_mul_const _ m3]
    exact congrArg (· * c) (lintegral_mul_left_eq_self (fun k : MaximalCompactGL ℂ (q + 1) => f (ArchimedeanWhittakerTheory.GodementSections.em (dg τ) * (sc s * k.1))) κ)
  simp only [h2]
  rw [lintegral_const, measure_univ, mul_one, rh_succ_sn, dg_sn_eq_em_mul_sc]
  simp only [mul_assoc]
  rw [mul_comm c]
theorem nu_lint (hI : IwasawaMeasureFormula) {f : Gc (q + 1) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂νS ℂ (q + 1) = ∫⁻ p, ∫⁻ t, f (ScalarCompactParametrization p t) * ENNReal.ofReal (nw t) ∂νS ℂ q ∂ScalarCompactMeasure q := by
  have := (hI ℂ q).1
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ (q + 1))
  have mB : Measurable fun z : (ℝ × MaximalCompactGL ℂ (q + 1)) × Gc q => f (ScalarCompactParametrization z.1 z.2) * ENNReal.ofReal (nw z.2) :=
    (hf.comp Ps_cont.measurable).mul (ENNReal.measurable_ofReal.comp (continuous_gaugeWeight.measurable.comp measurable_snd))
  have mG : Measurable fun p : ℝ × MaximalCompactGL ℂ (q + 1) => ∫⁻ t, f (ScalarCompactParametrization p t) * ENNReal.ofReal (nw t) ∂νS ℂ q := mB.lintegral_prod_right'
  have mH : Measurable fun τ : Fin (q + 1) → ℝ => rh (q + 1) τ * ∫⁻ k, f (dg τ * k.1) ∂hm (MaximalCompactGL ℂ (q + 1)) := by
    refine measurable_rh.mul (Measurable.lintegral_prod_right' (f := fun p : (Fin (q + 1) → ℝ) × MaximalCompactGL ℂ (q + 1) => f (dg p.1 * p.2.1)) ?_)
    exact hf.comp ((continuous_expDiagonal_complex.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  rw [nu_eval hf, shift mH, lintegral_prod _ mG.aemeasurable]
  refine lintegral_congr fun s => ?_
  have cP : Continuous fun z : MaximalCompactGL ℂ (q + 1) × Gc q => ScalarCompactParametrization (s, z.1) z.2 := by
    show Continuous fun z : MaximalCompactGL ℂ (q + 1) × Gc q => ArchimedeanWhittakerTheory.GodementSections.em z.2 * (sc s * z.1.1)
    exact (em_cont.comp continuous_snd).mul (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
  have mS : Measurable fun z : MaximalCompactGL ℂ (q + 1) × Gc q => f (ScalarCompactParametrization (s, z.1) z.2) * ENNReal.ofReal (nw z.2) :=
    (hf.comp cP.measurable).mul (ENNReal.measurable_ofReal.comp (continuous_gaugeWeight.measurable.comp measurable_snd))
  rw [lintegral_lintegral_swap (f := fun k t => f (ScalarCompactParametrization (s, k) t) * ENNReal.ofReal (nw t)) mS.aemeasurable]
  have mT : Measurable fun t : Gc q => ∫⁻ k : MaximalCompactGL ℂ (q + 1), f (ScalarCompactParametrization (s, k) t) * ENNReal.ofReal (nw t) ∂hm (MaximalCompactGL ℂ (q + 1)) := mS.lintegral_prod_left'
  rw [nu_eval mT]
  exact lintegral_congr fun τ => fib_step hf s τ
theorem nu_int (hI : IwasawaMeasureFormula) {f : Gc (q + 1) → ℂ} (hf : Integrable f (νS ℂ (q + 1))) :
    Integrable (fun p => ∫ t, f (ScalarCompactParametrization p t) * (nw t : ℂ) ∂νS ℂ q) (ScalarCompactMeasure q) ∧
      ∫ g, f g ∂νS ℂ (q + 1) = ∫ p, ∫ t, f (ScalarCompactParametrization p t) * (nw t : ℂ) ∂νS ℂ q ∂ScalarCompactMeasure q := by
  have := (hI ℂ q).1
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ (q + 1))
  set wN : Gc q → NNReal := fun t => (nw t).toNNReal with hw
  have mw : Measurable wN := continuous_gaugeWeight.measurable.real_toNNReal
  set Mq := (νS ℂ q).withDensity fun t => (wN t : ℝ≥0∞) with hMq
  have e : νS ℂ (q + 1) = ((ScalarCompactMeasure q).prod Mq).map (fun z => ScalarCompactParametrization z.1 z.2) := Measure.ext_of_lintegral _ fun g hg => by
    have m1 : Measurable fun z : (ℝ × MaximalCompactGL ℂ (q + 1)) × Gc q => g (ScalarCompactParametrization z.1 z.2) := hg.comp Ps_cont.measurable
    rw [lintegral_map hg Ps_cont.measurable, lintegral_prod _ m1.aemeasurable, nu_lint hI hg]
    refine lintegral_congr fun p => ?_
    have c2 : Continuous fun t : Gc q => ScalarCompactParametrization p t := by
      show Continuous fun t : Gc q => ArchimedeanWhittakerTheory.GodementSections.em t * (sc p.1 * p.2.1)
      exact em_cont.mul continuous_const
    have m2 : Measurable fun t => g (ScalarCompactParametrization p t) := hg.comp c2.measurable
    show _ = ∫⁻ y, g (ScalarCompactParametrization p y) ∂Mq
    rw [hMq, lintegral_withDensity_eq_lintegral_mul _ mw.coe_nnreal_ennreal m2]
    refine lintegral_congr fun t => ?_
    simp only [Pi.mul_apply]
    rw [mul_comm]; rfl
  have inner : ∀ p, ∫ t, f (ScalarCompactParametrization p t) ∂Mq = ∫ t, f (ScalarCompactParametrization p t) * (nw t : ℂ) ∂νS ℂ q := fun p => by
    rw [hMq, integral_withDensity_eq_integral_smul mw]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have n0 : 0 ≤ nw t := Real.rpow_nonneg (norm_nonneg _) _
    simp only [NNReal.smul_def, hw, Real.coe_toNNReal _ n0]
    rw [Complex.real_smul, mul_comm]
  rw [e] at hf
  have hi : Integrable (fun z => f (ScalarCompactParametrization z.1 z.2)) ((ScalarCompactMeasure q).prod Mq) := (integrable_map_measure hf.aestronglyMeasurable Ps_cont.measurable.aemeasurable).1 hf
  refine ⟨?_, ?_⟩
  · have := hi.integral_prod_left
    simpa only [inner] using this
  · rw [e, integral_map Ps_cont.measurable.aemeasurable hf.aestronglyMeasurable, integral_prod _ hi]
    simp only [inner]
theorem nu_zero (f : Gc 0 → ℂ) : ∫ t, f t ∂νS ℂ 0 = f 1 := by
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ 0)
  have c : ∀ t : Gc 0, t = 1 := fun t => Units.ext (Subsingleton.elim _ _)
  have mu : νS ℂ 0 univ = 1 := by
    have := nu_eval (j := 0) (f := fun _ => 1) measurable_const
    simp only [lintegral_one, rh] at this
    rw [this]
    simp [volume_pi, Measure.pi_of_empty]
  have : f = fun _ => f 1 := funext fun t => by rw [c t]
  rw [this]
  simp [Measure.real, mu]
end CyclicBaseChange.I.GaugeIntegrability
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GaugeIntegrability
open ArchimedeanWhittakerTheory.GodementSections AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr Real ArchimedeanWhittakerTheory.GaugeIntegrability₃
variable {M q r : ℕ} {b : Bool} {α : ℝ} {W W' : Fin r → Fn M}
def ell (p : ℝ × MaximalCompactGL ℂ (q + 1)) : Fin (q + 1) → ℂ := lr (sc p.1 * p.2.1 : Gc (q + 1))
def th (h : q + 1 ≤ M) (p : ℝ × MaximalCompactGL ℂ (q + 1)) : Gc M := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h (sc p.1 * p.2.1)
theorem z_cont : Continuous fun p : ℝ × MaximalCompactGL ℂ (q + 1) => (sc p.1 * p.2.1 : Gc (q + 1)) :=
  (sc_cont.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
theorem ell_cont : Continuous (ell : ℝ × MaximalCompactGL ℂ (q + 1) → _) := lr_cont.comp z_cont
theorem th_cont (h : q + 1 ≤ M) : Continuous (th h) := (E_cont h).comp z_cont
theorem ell_ap (p : ℝ × MaximalCompactGL ℂ (q + 1)) (c) : ell p c = ((exp p.1 : ℝ) : ℂ) * p.2.1.val (Fin.last q) c := by
  rw [ell, lr_ap _ (Fin.last q) (by simp), Units.val_mul, sc, expDiagonal_val, diagonal_mul]
  rfl
theorem lr_em (t : Gc q) (z : Gc (q + 1)) : lr (ArchimedeanWhittakerTheory.GodementSections.em t * z) = lr z := funext fun c => by
  rw [lr_ap _ (Fin.last q) (by simp), lr_ap _ (Fin.last q) (by simp), Units.val_mul, Matrix.mul_apply,
    Finset.sum_eq_single (Fin.last q)]
  · rw [show (ArchimedeanWhittakerTheory.GodementSections.em t).val = LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (q + 1) t.val from rfl, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_neg (by simp)]
    simp
  · intro d _ hd
    rw [show (ArchimedeanWhittakerTheory.GodementSections.em t).val = LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (q + 1) t.val from rfl, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_neg (by simp)]
    simp [Matrix.one_apply, hd.symm]
  · simp
theorem ent_le (k : MaximalCompactGL ℂ (q + 1)) (c) : ‖k.1.val (Fin.last q) c‖ ≤ 1 := by
  have r := ArchimedeanWhittakerTheory.Jac.K_row k.2 (Fin.last q)
  have := Finset.single_le_sum (f := fun c => ‖k.1.val (Fin.last q) c‖ ^ 2) (fun c _ => by positivity) (Finset.mem_univ c)
  rw [r] at this
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
theorem lastBasisVector_last₂ : SymplecticTransfer.eA (q + 1) ℂ (Fin.last q) = 1 := by simp [SymplecticTransfer.eA]
theorem lastBasisVector_of_ne {c : Fin (q + 1)} (h : c ≠ Fin.last q) : SymplecticTransfer.eA (q + 1) ℂ c = 0 := by
  simp only [SymplecticTransfer.eA]
  rw [if_neg]
  intro e; exact h (Fin.ext (by simpa using e))
theorem norm_eA_le_one : ‖SymplecticTransfer.eA (q + 1) ℂ‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c => by
  by_cases h : c = Fin.last q
  · subst h; rw [lastBasisVector_last₂]; simp
  · rw [lastBasisVector_of_ne h]; simp
theorem ell_bd (p : ℝ × MaximalCompactGL ℂ (q + 1)) (h : ‖ell p - SymplecticTransfer.eA (q + 1) ℂ‖ < 1 / 2) :
    p.1 ∈ Icc (log (1 / 2)) (log (3 * (q + 1))) := by
  obtain ⟨s, k⟩ := p
  have e1 : exp s ≤ ((q + 1 : ℕ) : ℝ) * ‖ell (s, k)‖ := lr_bd (𝕜 := ℂ) (fun _ => s) k.2 (Fin.last q) (by simp)
  have e2 : ‖ell (s, k)‖ ≤ 3 / 2 := by
    have := norm_add_le (ell (s, k) - SymplecticTransfer.eA (q + 1) ℂ) (SymplecticTransfer.eA (q + 1) ℂ)
    rw [sub_add_cancel] at this
    linarith [norm_eA_le_one (q := q)]
  have e3 : 1 / 2 ≤ exp s := by
    have a := norm_le_pi_norm (ell (s, k) - SymplecticTransfer.eA (q + 1) ℂ) (Fin.last q)
    rw [Pi.sub_apply, lastBasisVector_last₂, ell_ap] at a
    have a2 : (1 : ℝ) ≤ ‖((exp s : ℝ) : ℂ) * k.1.val (Fin.last q) (Fin.last q) - 1‖ + ‖((exp s : ℝ) : ℂ) * k.1.val (Fin.last q) (Fin.last q)‖ := by
      have := norm_sub_le (((exp s : ℝ) : ℂ) * k.1.val (Fin.last q) (Fin.last q)) (((exp s : ℝ) : ℂ) * k.1.val (Fin.last q) (Fin.last q) - 1)
      simpa [add_comm] using this
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at a2
    have a3 := mul_le_mul_of_nonneg_left (ent_le k (Fin.last q)) (Real.exp_pos s).le
    simp only [Prod.fst, Prod.snd] at a
    linarith
  refine ⟨(Real.log_le_iff_le_exp (by norm_num)).2 e3, (Real.le_log_iff_exp_le (by positivity)).2 ?_⟩
  have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  push_cast at e1
  nlinarith [norm_nonneg (ell (s, k))]
theorem ell_stab (p : ℝ × MaximalCompactGL ℂ (q + 1)) (h : ell p = SymplecticTransfer.eA (q + 1) ℂ) :
    p.1 = 0 ∧ ∀ c, p.2.1.val (Fin.last q) c = if c = Fin.last q then 1 else 0 := by
  obtain ⟨s, k⟩ := p
  have e0 : ∀ c, c ≠ Fin.last q → k.1.val (Fin.last q) c = 0 := fun c hc => by
    have := congrFun h c
    rw [ell_ap, lastBasisVector_of_ne hc] at this
    simpa [(Real.exp_pos s).ne'] using this
  have e1 : ((exp s : ℝ) : ℂ) * k.1.val (Fin.last q) (Fin.last q) = 1 := by
    have := congrFun h (Fin.last q)
    rwa [ell_ap, lastBasisVector_last₂] at this
  have r := ArchimedeanWhittakerTheory.Jac.K_row k.2 (Fin.last q)
  rw [Finset.sum_eq_single (Fin.last q) (fun c _ hc => by rw [e0 c hc]; simp) (by simp)] at r
  have n1 : ‖k.1.val (Fin.last q) (Fin.last q)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 r
  have e2 : exp s = 1 := by
    have := congrArg Norm.norm e1
    rwa [norm_mul, n1, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one] at this
  have s0 : s = 0 := by simpa using e2
  refine ⟨s0, fun c => ?_⟩
  by_cases hc : c = Fin.last q
  · subst hc
    rw [e2] at e1
    simpa using e1
  · rw [e0 c hc, if_neg hc]
theorem stab {k : Gc (q + 1)} (hk : k ∈ MaximalCompactGL ℂ (q + 1)) (hl : ∀ c, k.val (Fin.last q) c = if c = Fin.last q then 1 else 0) :
    ∃ k' ∈ MaximalCompactGL ℂ q, ArchimedeanWhittakerTheory.GodementSections.em k' = k := by
  have hm : k ∈ MaximalCompactInterLevi ℂ (q + 1) q := ⟨hk, fun a c h1 h2 => by
    have ha : a = Fin.last q := Fin.ext (by have := a.2; simp; omega)
    subst ha
    rw [hl, if_neg]
    intro e; subst e; simp at h1⟩
  refine ⟨L.kap ⟨k, hm⟩, AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 (L.tl_conjTranspose_mul_self hm), ?_⟩
  rw [em_eq]
  refine Units.ext ?_
  show L.bm (L.tl k) 1 = k.val
  rw [L.val_eq_bm_of_mem_KM hm]
  congr 1
  ext a c
  have := hl (Fin.last q)
  simp only [if_true] at this
  rw [Subsingleton.elim a 0, Subsingleton.elim c 0]
  simp only [L.br, submatrix_apply, Matrix.one_apply_eq]
  rw [show Fin.natAdd q (0 : Fin 1) = Fin.last q from Fin.ext (by simp)]
  exact this.symm
theorem near {Φ : ℝ × MaximalCompactGL ℂ (q + 1) → ℂ} (hΦ : Continuous Φ) {c : ℂ} (h1 : ∀ p, ell p = SymplecticTransfer.eA (q + 1) ℂ → Φ p = c)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ p, ‖ell p - SymplecticTransfer.eA (q + 1) ℂ‖ < δ → ‖Φ p - c‖ ≤ ε := by
  set φ : ℝ × MaximalCompactGL ℂ (q + 1) → ℝ := fun p => ‖ell p - SymplecticTransfer.eA (q + 1) ℂ‖ with hφ
  have φc : Continuous φ := (ell_cont.sub continuous_const).norm
  set U : Set (ℝ × MaximalCompactGL ℂ (q + 1)) := {p | ‖Φ p - c‖ < ε} with hU
  have Uo : IsOpen U := isOpen_lt (hΦ.sub continuous_const).norm continuous_const
  set Z : Set (ℝ × MaximalCompactGL ℂ (q + 1)) := Icc (log (1 / 2)) (log (3 * (q + 1))) ×ˢ univ with hZ
  have Zc : IsCompact Z := isCompact_Icc.prod isCompact_univ
  have Cc : IsCompact (Z \ U) := Zc.diff Uo
  have key : ∀ δ > (0 : ℝ), δ ≤ 1 / 2 → (∀ p ∈ Z \ U, δ ≤ φ p) → ∃ δ > (0 : ℝ), ∀ p, ‖ell p - SymplecticTransfer.eA (q + 1) ℂ‖ < δ → ‖Φ p - c‖ ≤ ε :=
    fun δ d0 d1 hd => ⟨δ, d0, fun p hp => by
      by_contra hc
      have pZ : p ∈ Z := ⟨ell_bd p (hp.trans_le d1), mem_univ _⟩
      have pU : p ∉ U := fun hu => hc (le_of_lt hu)
      exact absurd (hd p ⟨pZ, pU⟩) (not_le.2 hp)⟩
  rcases (Z \ U).eq_empty_or_nonempty with he | hn
  · exact key (1 / 2) (by norm_num) le_rfl (by simp [he])
  · obtain ⟨p0, hp0, hmin⟩ := Cc.exists_isMinOn hn φc.continuousOn
    have pos : 0 < φ p0 := by
      refine lt_of_le_of_ne (norm_nonneg _) fun e => ?_
      have : ell p0 = SymplecticTransfer.eA (q + 1) ℂ := sub_eq_zero.1 (norm_eq_zero.1 e.symm)
      exact hp0.2 (by simp [hU, h1 p0 this, hε])
    exact key (min (1 / 2) (φ p0)) (lt_min (by norm_num) pos) (min_le_left _ _)
      fun p hp => (min_le_right _ _).trans (hmin hp)
theorem wt_Ps (t : Gc q) (z : Gc (q + 1)) : wt M (ArchimedeanWhittakerTheory.GodementSections.em t * z) * nw t = wt M z * wt M t := by
  have a0 : 0 < ‖dt t‖ := norm_pos_iff.2 (fun e => ArchimedeanWhittakerTheory.GaugeIntegrability₃.norm_glDet_ne_zero t (by rw [e, norm_zero]))
  have e : ‖dt (ArchimedeanWhittakerTheory.GodementSections.em t * z)‖ = ‖dt t‖ * ‖dt z‖ := by
    rw [dt, Units.val_mul, det_mul, norm_mul]
    congr 2
    exact LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det _ _
  unfold wt nw
  rw [e, Real.mul_rpow a0.le (norm_nonneg _)]
  have : ‖dt t‖ ^ (2 * (1 - ((M : ℝ) - (q : ℕ)))) = ‖dt t‖ ^ (2 * (1 - ((M : ℝ) - ((q + 1 : ℕ) : ℝ)))) * ‖dt t‖ ^ (-2 : ℝ) := by
    rw [← Real.rpow_add a0]; congr 1; push_cast; ring
  rw [this]; ring
theorem whittakerProductIntegrand_change_of_variables (h : q + 1 ≤ M) (y x : Gc M) (p : ℝ × MaximalCompactGL ℂ (q + 1)) (t : Gc q) :
    WhittakerProductIntegrand W W' h y x (ScalarCompactParametrization p t) * (nw t : ℂ) =
      (wt M (sc p.1 * p.2.1 : Gc (q + 1)) : ℂ) * WhittakerProductIntegrand W W' (Nat.le_of_succ_le h) (th h p * y) (th h p * x) t := by
  have e : LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h (ScalarCompactParametrization p t) = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_of_succ_le h) t * th h p := by
    unfold ScalarCompactParametrization th ArchimedeanWhittakerTheory.GodementSections.em
    rw [map_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb]
  have w := wt_Ps (M := M) t (sc p.1 * p.2.1 : Gc (q + 1))
  have w' : ((wt M (ScalarCompactParametrization p t) : ℝ) : ℂ) * (nw t : ℂ) = (wt M (sc p.1 * p.2.1 : Gc (q + 1)) : ℂ) * (wt M t : ℂ) := by
    exact_mod_cast w
  unfold WhittakerProductIntegrand
  simp only [e, mul_assoc]
  rw [w']
  ring
theorem step (hI : IwasawaMeasureFormula) (g2 : GT2) (H : Hy b α W W') (h1 : q + 1 < M) (hS : ∀ y x, WhittakerProductIntegral W W' h1.le y x = 0) (y x : Gc M) :
    WhittakerProductIntegral W W' (Nat.le_of_succ_le h1.le) y x = 0 := by
  have hq : q < M := by omega
  have := hm_isHaarMeasure (MaximalCompactGL ℂ (q + 1))
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ (q + 1))
  by_contra c0
  set c := WhittakerProductIntegral W W' (Nat.le_of_succ_le h1.le) y x with hc
  set Φ : ℝ × MaximalCompactGL ℂ (q + 1) → ℂ := fun p => WhittakerProductIntegral W W' hq.le (th h1.le p * y) (th h1.le p * x) with hΦ
  have Φc : Continuous Φ := (continuous_whittakerProductIntegral g2 H hq y x).comp (th_cont h1.le)
  have Φ1 : ∀ p, ell p = SymplecticTransfer.eA (q + 1) ℂ → Φ p = c := fun p hp => by
    obtain ⟨s0, row⟩ := ell_stab p hp
    obtain ⟨k', hk', e⟩ := stab p.2.2 row
    have z1 : (sc p.1 : Gc (q + 1)) = 1 := Units.ext (by
      rw [sc, expDiagonal_val, s0]; simp)
    have t1 : th h1.le p = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hq.le k' := by
      unfold th
      rw [z1, one_mul, ← e]
      exact LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb _ _ _
    simp only [hΦ, t1]
    exact whittakerProductIntegral_unitary_mul hI H hq.le hk' y x
  obtain ⟨δ, δ0, hδ⟩ := near Φc Φ1 (ε := ‖c‖ / 2) (by have := norm_pos_iff.2 c0; linarith)
  set B : Set (Fin (q + 1) → ℂ) := Metric.ball (SymplecticTransfer.eA (q + 1) ℂ) δ with hB
  set ψ : (Fin (q + 1) → ℂ) → ℂ := B.indicator fun _ => 1 with hψ
  have ψm : Measurable ψ := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have ψb : ∀ v, ‖ψ v‖ ≤ 1 := fun v => by
    by_cases hv : v ∈ B <;> simp [hψ, hv]
  have F := fourier g2 H h1 hS y x ψm ψb
  have hf : Integrable (fun g => WhittakerProductIntegrand W W' h1.le y x g * ψ (lr g)) (νS ℂ (q + 1)) :=
    (integrable_whittakerProductIntegrand g2 H h1 y x).mul_bdd (ψm.comp lr_cont.measurable).aestronglyMeasurable (.of_forall fun g => ψb _)
  obtain ⟨hi, he⟩ := nu_int hI hf
  set D : Set (ℝ × MaximalCompactGL ℂ (q + 1)) := ell ⁻¹' B with hD
  have Do : IsOpen D := Metric.isOpen_ball.preimage ell_cont
  set ω : ℝ × MaximalCompactGL ℂ (q + 1) → ℝ := fun p => wt M (sc p.1 * p.2.1 : Gc (q + 1)) with hω
  have inner : ∀ p, ∫ t, WhittakerProductIntegrand W W' h1.le y x (ScalarCompactParametrization p t) * ψ (lr (ScalarCompactParametrization p t)) * (nw t : ℂ) ∂νS ℂ q =
      D.indicator (fun p => (ω p : ℂ) * Φ p) p := fun p => by
    have e1 : ∀ t, WhittakerProductIntegrand W W' h1.le y x (ScalarCompactParametrization p t) * ψ (lr (ScalarCompactParametrization p t)) * (nw t : ℂ) =
        ψ (ell p) * ((ω p : ℂ) * WhittakerProductIntegrand W W' hq.le (th h1.le p * y) (th h1.le p * x) t) := fun t => by
      have l1 : lr (ScalarCompactParametrization p t) = ell p := lr_em _ _
      have := whittakerProductIntegrand_change_of_variables (W := W) (W' := W') h1.le y x p t
      rw [l1, mul_right_comm, this]
      ring
    simp only [e1]
    rw [integral_const_mul, integral_const_mul]
    by_cases hp : p ∈ D
    · rw [indicator_of_mem hp, show ψ (ell p) = 1 from indicator_of_mem (show ell p ∈ B from hp) _, one_mul]
      rfl
    · rw [indicator_of_notMem hp, show ψ (ell p) = 0 from indicator_of_notMem (show ell p ∉ B from hp) _, zero_mul]
  simp only [inner] at hi he
  refine c0 (pos_contr (ScalarCompactMeasure q) Do ⟨(0, 1), ?_⟩ (ω := ω) (Φ := Φ) (fun p => ?_) ((integrable_indicator_iff Do.measurableSet).1 hi) ?_ fun p hp => ?_)
  · have : ell ((0, 1) : ℝ × MaximalCompactGL ℂ (q + 1)) = SymplecticTransfer.eA (q + 1) ℂ := by
      funext a
      rw [ell_ap]
      by_cases h : a = Fin.last q
      · subst h; simp [lastBasisVector_last₂]
      · rw [lastBasisVector_of_ne h]; simp [Matrix.one_apply, Ne.symm h]
    show ell _ ∈ B
    rw [this]; exact Metric.mem_ball_self δ0
  · exact Real.rpow_pos_of_pos (norm_pos_iff.2 fun e => ArchimedeanWhittakerTheory.GaugeIntegrability₃.norm_glDet_ne_zero _ (by rw [e, norm_zero])) _
  · rw [← integral_indicator Do.measurableSet, ← he, F]
  · exact hδ p (mem_ball_iff_norm.1 hp)
end CyclicBaseChange.I.GaugeIntegrability
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I
namespace GaugeIntegrability
open ArchimedeanWhittakerTheory.GodementSections AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr Real ArchimedeanWhittakerTheory.GaugeIntegrability₃
variable {p r : ℕ} {b : Bool} {α : ℝ} {W W' : Fin r → Fn (p + 1)}
theorem wt_top (t : Gc p) : wt (p + 1) t = 1 := by
  unfold wt
  have : 2 * (1 - (((p + 1 : ℕ) : ℝ) - (p : ℕ))) = 0 := by push_cast; ring
  rw [this, Real.rpow_zero]
theorem top (g2 : GT2) (a0 : 0 ≤ α) (a1 : α < 1 / 2) (hW : ∀ i, Wh0 b α (W i) ∧ WhittakerWithSharpGauge (!b) α (W' i))
    (hS : ∀ x y, ∑ i, bt (SymplecticTransfer.rt y (W i)) (SymplecticTransfer.rt x (W' i)) = 0) (y x : Gc (p + 1)) : WhittakerProductIntegral W W' (Nat.le_succ p) y x = 0 := by
  have single : ∀ i, Integrable (fun t : Gc p => W i (ArchimedeanWhittakerTheory.GodementSections.em t * y) * W' i (ArchimedeanWhittakerTheory.GodementSections.em t * x)) (νS ℂ p) := fun i => by
    have Hi : Hy b α (fun _ : Fin 1 => W i) (fun _ : Fin 1 => W' i) := ⟨a0, a1, fun _ => (hW i).1, fun _ => (hW i).2⟩
    refine (integrable_whittakerProductIntegrand g2 Hi (Nat.lt_succ_self p) y x).congr (.of_forall fun t => ?_)
    simp only [WhittakerProductIntegrand, wt_top, Fin.sum_univ_one (M := ℂ)]
    simp [ArchimedeanWhittakerTheory.GodementSections.em]
  have e : WhittakerProductIntegral W W' (Nat.le_succ p) y x = ∑ i, bt (SymplecticTransfer.rt y (W i)) (SymplecticTransfer.rt x (W' i)) := by
    unfold WhittakerProductIntegral
    have e1 : ∀ t : Gc p, WhittakerProductIntegrand W W' (Nat.le_succ p) y x t = ∑ i, W i (ArchimedeanWhittakerTheory.GodementSections.em t * y) * W' i (ArchimedeanWhittakerTheory.GodementSections.em t * x) := fun t => by
      simp only [WhittakerProductIntegrand, wt_top]
      simp [ArchimedeanWhittakerTheory.GodementSections.em]
    simp only [e1]
    rw [integral_finsetSum _ fun i _ => single i]
    rfl
  rw [e]; exact hS x y
theorem down (hI : IwasawaMeasureFormula) (g2 : GT2) (H : Hy b α W W') (hT : ∀ y x, WhittakerProductIntegral W W' (Nat.le_succ p) y x = 0) (d : ℕ) :
    ∀ j, j + d = p → ∀ (h : j ≤ p + 1) y x, WhittakerProductIntegral W W' h y x = 0 := by
  induction d with
  | zero =>
    intro j hj h y x
    obtain rfl : j = p := by omega
    exact hT y x
  | succ d ih =>
    intro j hj h y x
    have h1 : j + 1 < p + 1 := by omega
    exact step hI g2 H h1 (ih (j + 1) (by omega) _) y x
theorem bottom (W W' : Fin r → Fn (p + 1)) (y x : Gc (p + 1)) : WhittakerProductIntegral W W' (Nat.zero_le (p + 1)) y x = ∑ i, W i y * W' i x := by
  unfold WhittakerProductIntegral
  rw [nu_zero]
  have d1 : ‖dt (1 : Gc 0)‖ = 1 := by simp [dt]
  simp [WhittakerProductIntegrand, wt, d1]
end GaugeIntegrability
open GaugeIntegrability
theorem gT2 (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) : GT2 := GaugeIntegrability.gt2
theorem van (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (g2 : GT2) : Van := by
  intro n r b α W W' a0 a1 hW hS x y
  cases n with
  | zero =>
    have := hS x y
    have c : ∀ t : Gc 0, t = 1 := fun t => Units.ext (Subsingleton.elim _ _)
    simpa [bt, SymplecticTransfer.rt, c x, c y] using this
  | succ p =>
    have H : Hy b α W W' := ⟨a0, a1, fun i => (hW i).1, fun i => (hW i).2⟩
    have := down hI g2 H (top g2 a0 a1 hW hS) p 0 (by omega) (Nat.zero_le _) y x
    rwa [bottom] at this
end CyclicBaseChange.I
end
end
