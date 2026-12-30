import Gln.Functoriality.SmallRank.RealGroups.GodementSections.FiniteDifferences
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.ArchimedeanHeight
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaIntegral
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeTorusIntegral
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def nm (h : G 𝕜 n) : ℝ := ‖fun a b => h.val a b‖
theorem matrixSize_nonneg (h : G 𝕜 n) : 0 ≤ nm h := norm_nonneg _
theorem norm_entry_le_matrixSize (h : G 𝕜 n) (a b) : ‖h.val a b‖ ≤ nm h :=
  (norm_le_pi_norm (fun b => h.val a b) b).trans (norm_le_pi_norm (fun a b => h.val a b) a)
theorem dI_le_of_norm_row_le (g : G 𝕜 n) (a) {B : ℝ} (h : ∀ c, ‖g.val a c‖ ≤ B) : dI g a ≤ n * B := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (h a)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast a.pos
  have h2 : ∑ c, ‖g.val a c‖ ^ 2 ≤ n * B ^ 2 := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun c => ‖g.val a c‖ ^ 2) (B ^ 2) fun c _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h c) 2
  refine (abs_le_of_sq_le_sq' ((dI_sq_le_sum_norm_sq g a).trans (h2.trans ?_)) (by positivity)).2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
theorem inv_dI_inv_le_mul_nm (h : G 𝕜 n) (a) : (dI h⁻¹ a)⁻¹ ≤ n * nm h := by
  have := SchwartzFiniteDifferences.dI_Jn_mul_tr h⁻¹ a.rev
  rw [Fin.rev_rev] at this
  rw [← this]
  refine dI_le_of_norm_row_le _ _ fun c => ?_
  rw [ArchimedeanWhittakerTheory.Jac.J_mul _ (fun r c => Jn_val r c), SchwartzFiniteDifferences.tr_val, inv_inv]
  exact norm_entry_le_matrixSize _ _ _
theorem lr_last (t : G 𝕜 n) (l : Fin n) (hl : l.val + 1 = n) (c) : lr t c = t.val l c := by
  simp only [lr, vecMul, dotProduct, SymplecticTransfer.eA]
  rw [Finset.sum_eq_single l]
  · simp [hl]
  · intro d _ h
    have : d.val + 1 ≠ n := fun e => h (Fin.ext (by omega))
    simp [this]
  · simp
theorem dI_le_norm_lr_mul_prod (t : G 𝕜 n) (a) : dI t a ≤ n * (1 + ‖lr t‖) * ∏ p : NP n, (1 + dI t p.1.1 / dI t p.1.2) := by
  have p := fun a => F.iwasawaDiag_pos t a
  let l : Fin n := ⟨n - 1, by have := a.pos; omega⟩
  have hl : l.val + 1 = n := by have := a.pos; simp only [l]; omega
  have h1 : dI t l ≤ n * (1 + ‖lr t‖) := dI_le_of_norm_row_le _ _ fun c => by
    rw [← lr_last t l hl]
    linarith [norm_le_pi_norm (lr t) c]
  have o : ∀ q : NP n, 1 ≤ 1 + dI t q.1.1 / dI t q.1.2 := fun q => by
    have := div_pos (p q.1.1) (p q.1.2); linarith
  by_cases h : a < l
  · have h2 : 1 + dI t a / dI t l ≤ ∏ p : NP n, (1 + dI t p.1.1 / dI t p.1.2) :=
by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨(a, l), h⟩ : NP n))]
      exact le_mul_of_one_le_right (by linarith [o ⟨(a, l), h⟩]) (Finset.one_le_prod₀ fun q _ => o q)
    calc dI t a = dI t l * (dI t a / dI t l) := by field_simp [(p l).ne']
      _ ≤ _ := mul_le_mul h1 (by linarith) (div_pos (p a) (p l)).le (by positivity)
  · have : a = l := Fin.ext (by have := a.2; have := Fin.not_lt.1 h; rw [Fin.le_def] at this; omega)
    rw [this]
    exact h1.trans (le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun q _ => o q))
theorem norm_dt_eq_prod_dI (t : G 𝕜 n) : ‖dt t‖ = ∏ a, dI t a := by
  rw [dt, ← minorBound_zero_eq_norm_det, RowExteriorNorm]; simp
theorem glDet_inv₂ (t : G 𝕜 n) : dt t⁻¹ = (dt t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← SchwartzFiniteDifferences.determinant_mul_eq_mul, inv_mul_cancel]; simp [dt])
theorem exists_gg_inv_mul_norm_dt_pow_le (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (β e : ℝ) : ∃ q : ℕ, ∀ h : G 𝕜 n, gg β q h⁻¹ * ‖dt h‖ ^ e ≤
    (n + 1) ^ q * (1 + nm h) ^ q * (1 + ‖lr h⁻¹‖) ^ q := by
  obtain ⟨m, hm⟩ := exists_nat_ge (|e| + |dk 𝕜 * β| + ∑ a : Fin n, |dk 𝕜 * (rhoB n a).re|)
  have s0 : 0 ≤ ∑ a : Fin n, |dk 𝕜 * (rhoB n a).re| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have m1 : |-e| ≤ m := by rw [abs_neg]; linarith [abs_nonneg (dk 𝕜 * β)]
  have m2 : |dk 𝕜 * β| ≤ m := by linarith [abs_nonneg e]
  have m3 : ∀ a, |dk 𝕜 * (rhoB n a).re| ≤ m := fun a => by
    have := Finset.single_le_sum (f := fun a : Fin n => |dk 𝕜 * (rhoB n a).re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    linarith [abs_nonneg e, abs_nonneg (dk 𝕜 * β)]
  refine ⟨3 * m * n, fun h => ?_⟩
  have p := fun a => F.iwasawaDiag_pos h⁻¹ a
  set P := ∏ p : NP n, (1 + dI h⁻¹ p.1.1 / dI h⁻¹ p.1.2) with hP
  have P1 : 1 ≤ P := Finset.one_le_prod₀ fun q _ => by have := div_pos (p q.1.1) (p q.1.2); linarith
  have X0 := matrixSize_nonneg h
  have Z0 := norm_nonneg (lr h⁻¹)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  set T := (n + 1) * (1 + nm h) * (1 + ‖lr h⁻¹‖) * P with hT
  have T1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith)) P1
  have a1 : ∀ a, dI h⁻¹ a ≤ T := fun a => (dI_le_norm_lr_mul_prod _ a).trans (by
    rw [hT]; gcongr; nlinarith)
  have a2 : ∀ a, (dI h⁻¹ a)⁻¹ ≤ T := fun a => (inv_dI_inv_le_mul_nm _ a).trans (by
    have : (n : ℝ) * nm h ≤ (n + 1) * (1 + nm h) := by gcongr <;> linarith
    rw [hT, mul_assoc]
    exact this.trans (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (by linarith) P1)))
  have e1 : ‖dt h‖ ^ e = ∏ a, dI h⁻¹ a ^ (-e) := by
    rw [Real.finsetProd_rpow _ _ fun a _ => (p a).le, ← norm_dt_eq_prod_dI, glDet_inv₂, norm_inv, Real.inv_rpow (norm_nonneg _),
      Real.rpow_neg (norm_nonneg _), inv_inv]
  have e2 : ∏ p : NP n, ((1 + dI h⁻¹ p.1.1 / dI h⁻¹ p.1.2) ^ (3 * m * n))⁻¹ = (P ^ (3 * m * n))⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_pow]
  rw [gg, e1, e2, mul_right_comm, ← Finset.prod_mul_distrib, mul_inv_le_iff₀ (by positivity), ← mul_pow, ← mul_pow, ← mul_pow]
  calc _ ≤ ∏ a : Fin n, T ^ (3 * m) := Finset.prod_le_prod₀ (fun a _ => by have := p a; positivity) fun a _ => by
        have q := p a
        have b1 := ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals.rpow_le_pow_of_abs_le q (a1 a) (a2 a) T1 (m3 a)
        have b2 := ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals.rpow_le_pow_of_abs_le q (a1 a) (a2 a) T1 m1
        have b3 := ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals.rpow_le_pow_of_abs_le (lt_max_of_lt_left q) (max_le (a1 a) (a2 a))
          ((inv_anti₀ q (le_max_left _ _)).trans (a2 a)) T1 m2
        rw [show T ^ (3 * m) = T ^ m * T ^ m * T ^ m by ring]
        gcongr
    _ = _ := by simp [pow_mul, hT]
end ArchimedeanWhittakerTheory.GaugeTorusIntegral
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeTorusIntegral
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem ps_norm (b : Bool) (x : 𝕜) : ‖ps b x‖ = 1 := by
  unfold ps
  rw [Complex.norm_exp]
  cases b <;> simp
theorem ps_cont (b : Bool) : Continuous (ps b : 𝕜 → ℂ) := by
  unfold ps; fun_prop
theorem ps_add (b : Bool) (x y : 𝕜) : ps b (x + y) = ps b x * ps b y := by
  unfold ps
  rw [← Complex.exp_add, map_add]; congr 1; push_cast; ring
theorem udP {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] (b : Bool) (Φ : SchwartzMap V ℂ) (R : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : (ι → 𝕜) →L[ℝ] V) (x : V) (r : ℝ) (η : ι → 𝕜), 0 ≤ r → ‖B‖ ≤ R → (∀ y, r + ‖y‖ ≤ R * ‖x + B y‖) →
    ‖∫ y, Φ (x + B y) * ps b (η ⬝ᵥ y)‖ ≤ C * (((1 + r) ^ N)⁻¹ * ((1 + ‖η‖) ^ N)⁻¹) := by
  obtain ⟨C, hC⟩ := ArchimedeanWhittakerTheory.GodementGaugeCalculus.ud V (ι → 𝕜) volume Φ R N
  refine ⟨max C 0, le_max_right _ _, fun B x r η r0 h1 h2 => ?_⟩
  let l : (ι → 𝕜) →ₗ[ℝ] ℝ :=
    { toFun := fun y => (if b then 1 else -1) * (dk 𝕜 * RCLike.re (η ⬝ᵥ y))
      map_add' := fun y z => by rw [dotProduct_add, map_add]; ring
      map_smul' := fun c y => by rw [dotProduct_smul, RCLike.smul_re]; simp only [RingHom.id_apply, smul_eq_mul]; ring }
  have := hC B x r l.toContinuousLinearMap r0 h1 h2
  have e : ∀ y, Complex.exp (2 * Real.pi * Complex.I * (l.toContinuousLinearMap y : ℝ)) = ps b (η ⬝ᵥ y) := fun y => by
    unfold ps
    congr 1
    cases b <;> simp [l]
  simp only [e] at this
  refine this.trans ?_
  have d1 : (1 : ℝ) ≤ dk 𝕜 := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := 𝕜))
  have le : ‖η‖ ≤ ‖l.toContinuousLinearMap‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    have h := l.toContinuousLinearMap.le_opNorm (Pi.single i (star (η i)))
    have e2 : ‖l.toContinuousLinearMap (Pi.single i (star (η i)))‖ = dk 𝕜 * ‖η i‖ ^ 2 := by
      have e3 : RCLike.re (η i * star (η i)) = ‖η i‖ ^ 2 := by
        rw [RCLike.star_def, RCLike.mul_conj]; norm_cast
      cases b <;> simp [l, -RCLike.star_def, -RCLike.mul_re] <;> left <;> rw [e3, abs_of_nonneg (sq_nonneg _)]
    rw [e2, Pi.norm_single, norm_star] at h
    rcases (norm_nonneg (η i)).eq_or_lt with z | z
    · rw [← z]; exact norm_nonneg _
    · refine le_of_mul_le_mul_right (le_trans ?_ h) z
      nlinarith
  calc _ ≤ max C 0 * (((1 + r) ^ N)⁻¹ * ((1 + ‖l.toContinuousLinearMap‖) ^ N)⁻¹) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ _ := by gcongr
theorem norm_rM_le (g : G 𝕜 (n + 1)) (ξ : Fin n → Fin (n + 1) → 𝕜) : ‖SchwartzFiniteDifferences.rM g ξ‖ ≤ (n + 1) * nm g * ‖ξ‖ := by
  have := matrixSize_nonneg g
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
  rw [SchwartzFiniteDifferences.rightMatrixMul_apply, mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (nm g * ‖ξ‖) fun d _ => ?_).trans (by simp [mul_assoc]))
  rw [norm_mul, mul_comm]
  exact mul_le_mul (norm_entry_le_matrixSize g d c) ((norm_le_pi_norm (ξ a) d).trans (norm_le_pi_norm ξ a)) (norm_nonneg _) this
theorem hy_eq_rM_hy_one (h : G 𝕜 n) (y) (g : G 𝕜 (n + 1)) : hy h y g = SchwartzFiniteDifferences.rM g (hy h y 1) := by rw [← SchwartzFiniteDifferences.augmentedRows_mul_right, one_mul]
theorem hy_one_eq_snoc (h : G 𝕜 n) (y) (r) : hy h y 1 r = Fin.snoc (h.val r) (y r) := by
  unfold hy; rw [Units.val_one, Matrix.mul_one]; rfl
def ContinuousMatrixHeight (g : G 𝕜 (n + 1)) : ℝ := 2 * (n + 1) * (nm g + nm g⁻¹)
theorem continuous_matrixSize₂ : Continuous (nm : G 𝕜 n → ℝ) :=
  continuous_norm.comp (continuous_pi fun a => continuous_pi fun b => Units.continuous_val.matrix_elem a b)
theorem continuous_Rg : Continuous (ContinuousMatrixHeight : G 𝕜 (n + 1) → ℝ) := continuous_const.mul (continuous_matrixSize₂.add (continuous_matrixSize₂.comp continuous_inv))
theorem nm_add_norm_le_Rg_mul_norm_hy (h : G 𝕜 n) (y) (g : G 𝕜 (n + 1)) : nm h + ‖y‖ ≤ ContinuousMatrixHeight g * ‖hy h y g‖ := by
  have e : hy h y 1 = SchwartzFiniteDifferences.rM g⁻¹ (hy h y g) := by rw [← SchwartzFiniteDifferences.augmentedRows_mul_right, mul_inv_cancel]
  have h1 := norm_rM_le g⁻¹ (hy h y g)
  rw [← e] at h1
  have b : ∀ r c, ‖hy h y 1 r c‖ ≤ ‖hy h y 1‖ := fun r c => (norm_le_pi_norm _ c).trans (norm_le_pi_norm _ r)
  have h2 : nm h ≤ ‖hy h y 1‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun r =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => by simpa [hy_one_eq_snoc] using b r c.castSucc
  have h3 : ‖y‖ ≤ ‖hy h y 1‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun r => by
    simpa [hy_one_eq_snoc] using b r (Fin.last n)
  have : 0 ≤ (n + 1) * nm g * ‖hy h y g‖ := by have := matrixSize_nonneg g; positivity
  unfold ContinuousMatrixHeight; nlinarith
def cL : (Fin n → 𝕜) →ₗ[ℝ] (Fin n → Fin (n + 1) → 𝕜) where
  toFun y r := Fin.snoc (0 : Fin n → 𝕜) (y r)
  map_add' y z := by ext r c; refine Fin.lastCases ?_ (fun c => ?_) c <;> simp
  map_smul' y z := by ext r c; refine Fin.lastCases ?_ (fun c => ?_) c <;> simp
theorem cL_le (y : Fin n → 𝕜) : ‖cL y‖ ≤ ‖y‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun r =>
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => by
    refine Fin.lastCases ?_ (fun c => ?_) c
    · simpa [cL] using norm_le_pi_norm y r
    · simp [cL]
theorem hy_eq_hy_zero_add_rM (h : G 𝕜 n) (y) (g : G 𝕜 (n + 1)) : hy h y g = hy h 0 g + SchwartzFiniteDifferences.rM g (cL y) := by
  rw [hy_eq_rM_hy_one, hy_eq_rM_hy_one h 0, ← map_add]
  congr 1
  ext r c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [hy_one_eq_snoc, cL]
theorem continuous_augmentedRows_uncurry : Continuous fun p : G 𝕜 n × (Fin n → 𝕜) × G 𝕜 (n + 1) => hy p.1 p.2.1 p.2.2 := by
  refine continuous_pi fun r => continuous_pi fun c => ?_
  simp only [hy, mul_apply, of_apply]
  refine continuous_finsetSum _ fun d _ => Continuous.mul ?_
    ((Units.continuous_val.comp (continuous_snd.comp continuous_snd)).matrix_elem d c)
  refine Fin.lastCases ?_ (fun d => ?_) d
  · simp only [Fin.snoc_last]; fun_prop
  · simp only [Fin.snoc_castSucc]; exact (Units.continuous_val.comp continuous_fst).matrix_elem r d
theorem lr_cont : Continuous (lr : G 𝕜 n → Fin n → 𝕜) := continuous_const.matrix_vecMul Units.continuous_val
def GodementInnerIntegral (b : Bool) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (h : G 𝕜 n) (g : G 𝕜 (n + 1)) : ℂ :=
  ∫ y, Φ (hy h y g) * ps (!b) (lr h⁻¹ ⬝ᵥ y)
theorem exists_norm_Fy_le_inv_pow (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (R : ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h g, ContinuousMatrixHeight g ≤ R →
    ‖GodementInnerIntegral b Φ h g‖ ≤ C * (((1 + nm h) ^ N)⁻¹ * ((1 + ‖lr h⁻¹‖) ^ N)⁻¹) := by
  obtain ⟨C, C0, hC⟩ := udP (𝕜 := 𝕜) (ι := Fin n) (!b) Φ R N
  refine ⟨C, C0, fun h g hg => ?_⟩
  have := hC ((SchwartzFiniteDifferences.rM g).toContinuousLinearMap.comp cL.toContinuousLinearMap) (hy h 0 g) (nm h) (lr h⁻¹) (matrixSize_nonneg h) ?_ ?_
  · refine le_trans (le_of_eq ?_) this
    congr 1
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only
    rw [hy_eq_hy_zero_add_rM h y g]; rfl
  · have p := matrixSize_nonneg g
    have q := matrixSize_nonneg g⁻¹
    have : (n + 1) * nm g ≤ R := le_trans (by unfold ContinuousMatrixHeight; nlinarith [n.cast_nonneg (α := ℝ)]) hg
    refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (by positivity) this) fun y => (norm_rM_le g _).trans ?_
    exact mul_le_mul this (cL_le y) (norm_nonneg _) (le_trans (by positivity) this)
  · intro y
    refine (nm_add_norm_le_Rg_mul_norm_hy h y g).trans ?_
    rw [hy_eq_hy_zero_add_rM h y g]
    exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)
theorem integrable_inv_one_add_norm_pow_finrank_succ {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (μ : Measure L) [μ.IsAddHaarMeasure] : Integrable (fun y : L => ((1 + ‖y‖) ^ (Module.finrank ℝ L + 1))⁻¹) μ := by
  have := integrable_one_add_norm (E := L) (μ := μ) (r := (Module.finrank ℝ L + 1 : ℕ)) (by simp)
  refine this.congr (.of_forall fun y => ?_)
  simp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
theorem schwartz_norm_le_of_le_mul_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : SchwartzMap V ℂ) (R : ℝ) (N : ℕ) :
    ∃ C : ℝ, ∀ (v : V) (r : ℝ), 0 ≤ r → r ≤ R * ‖v‖ → ‖Φ v‖ ≤ C * ((1 + r) ^ N)⁻¹ := by
  obtain ⟨C, C0, hC⟩ := ArchimedeanWhittakerTheory.GodementGaugeCalculus.schwartz_iteratedFDeriv_decay Φ N 0
  refine ⟨(1 + |R|) ^ N * C, fun v r r0 h => ?_⟩
  have h1 := hC v
  rw [norm_iteratedFDeriv_zero] at h1
  have h2 : 1 + r ≤ (1 + |R|) * (1 + ‖v‖) := by
    nlinarith [abs_nonneg R, norm_nonneg v, mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg v)]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖Φ v‖ * ((1 + |R|) * (1 + ‖v‖)) ^ N := by gcongr
    _ = (1 + |R|) ^ N * ((1 + ‖v‖) ^ N * ‖Φ v‖) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr
theorem continuous_Fy (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) : Continuous fun p : G 𝕜 n × G 𝕜 (n + 1) => GodementInnerIntegral b Φ p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨C, hC⟩ := schwartz_norm_le_of_le_mul_norm Φ (ContinuousMatrixHeight p₀.2 + 1) (Module.finrank ℝ (Fin n → 𝕜) + 1)
  have c : Continuous fun q : (G 𝕜 n × G 𝕜 (n + 1)) × (Fin n → 𝕜) => Φ (hy q.1.1 q.2 q.1.2) * ps (!b) (lr q.1.1⁻¹ ⬝ᵥ q.2) :=
    (Φ.continuous.comp (continuous_augmentedRows_uncurry.comp (f := fun q : (G 𝕜 n × G 𝕜 (n + 1)) × (Fin n → 𝕜) => (q.1.1, q.2, q.1.2)) (by fun_prop))).mul
      ((ps_cont _).comp ((lr_cont.comp continuous_fst.fst.inv).dotProduct continuous_snd))
  refine continuousAt_of_dominated (.of_forall fun p => (c.comp (Continuous.prodMk_right p)).aestronglyMeasurable) ?_
    ((integrable_inv_one_add_norm_pow_finrank_succ volume).const_mul C) (.of_forall fun y => (c.comp (Continuous.prodMk_left y)).continuousAt)
  filter_upwards [(continuous_Rg.comp continuous_snd).continuousAt.eventually_lt_const (lt_add_one (ContinuousMatrixHeight p₀.2))] with p hp
  refine .of_forall fun y => ?_
  rw [norm_mul, ps_norm, mul_one]
  refine hC _ _ (norm_nonneg _) ?_
  have := nm_add_norm_le_Rg_mul_norm_hy p.1 y p.2
  have := matrixSize_nonneg p.1
  have := mul_le_mul_of_nonneg_right hp.le (norm_nonneg (hy p.1 y p.2))
  simp only [Function.comp] at this
  linarith
end ArchimedeanWhittakerTheory.GaugeTorusIntegral
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeTorusIntegral
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
structure IsQuasiCharacterOfExponent (χ : 𝕜 → ℂ) (ν : ℝ) : Prop where
  cont : ContinuousOn χ {x | x ≠ 0}
  nm : ∀ x, x ≠ 0 → ‖χ x‖ = ‖x‖ ^ (dk 𝕜 * ν)
theorem ab_norm {x : 𝕜} (hx : x ≠ 0) (s : ℂ) : ‖ab x s‖ = ‖x‖ ^ (dk 𝕜 * s.re) := by
  rw [ab, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 hx)]; simp
theorem XC_ch_re (C : CF 𝕜) (i) (u : ℂ) : IsQuasiCharacterOfExponent (C.ch i u) u.re :=
  ⟨(C.qc i u).sm.continuousOn, fun x hx => by rw [C.sh i u x hx, norm_mul, C.nm i x hx, one_mul, ab_norm hx]⟩
theorem IsQuasiCharacterOfExponent.inv {χ : 𝕜 → ℂ} {ν : ℝ} (h : IsQuasiCharacterOfExponent χ ν) : IsQuasiCharacterOfExponent (fun x => (χ x)⁻¹) (-ν) :=
  ⟨h.cont.inv₀ fun x hx => norm_pos_iff.1 (by rw [h.nm x hx]; exact Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _),
    fun x hx => by rw [norm_inv, h.nm x hx, mul_neg, Real.rpow_neg (norm_nonneg _)]⟩
theorem continuous_glDet₂ : Continuous (dt : G 𝕜 n → 𝕜) := Units.continuous_val.matrix_det
theorem IsQuasiCharacterOfExponent.dt {χ : 𝕜 → ℂ} {ν : ℝ} (h : IsQuasiCharacterOfExponent χ ν) : Continuous fun g : G 𝕜 n => χ (dt g) :=
  h.cont.comp_continuous continuous_glDet₂ SchwartzFiniteDifferences.glDet_ne_zero₃
theorem ab_cont (s : ℂ) : Continuous fun g : G 𝕜 n => ab (dt g) s :=
  (Complex.continuous_ofReal.comp continuous_glDet₂.norm).cpow continuous_const fun g =>
    Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ g))
def I (b : Bool) (χ : 𝕜 → ℂ) (W : G 𝕜 n → ℂ) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (g : G 𝕜 (n + 1)) (h : G 𝕜 n) : ℂ :=
  GodementInnerIntegral b Φ h g * W h⁻¹ * (χ (dt h) * ab (dt h) ((n - 1) / 2))
theorem godement_eq_integral (b : Bool) (χ : 𝕜 → ℂ) (W : G 𝕜 n → ℂ) (Φ) (g : G 𝕜 (n + 1)) :
    God b χ W Φ g = χ (dt g) * ab (dt g) (n / 2) * ∫ h, I b χ W Φ g h ∂μG 𝕜 n := rfl
variable {b : Bool} {χ : 𝕜 → ℂ} {ν α : ℝ} {W : G 𝕜 n → ℂ}
theorem I_cont (hχ : IsQuasiCharacterOfExponent χ ν) (hW : Continuous W) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) :
    Continuous fun p : G 𝕜 n × G 𝕜 (n + 1) => I b χ W Φ p.2 p.1 :=
  ((continuous_Fy b Φ).mul (hW.comp continuous_fst.inv)).mul ((hχ.dt.mul (ab_cont _)).comp continuous_fst)
theorem I_dom (hI : IwasawaMeasureFormula) (hχ : IsQuasiCharacterOfExponent χ ν) (hW : WhittakerWithSharpGauge b α W) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (R : ℝ) :
    ∃ D : G 𝕜 n → ℝ, Integrable D (μG 𝕜 n) ∧ ∀ g, ContinuousMatrixHeight g ≤ R → ∀ h, ‖I b χ W Φ g h‖ ≤ D h := by
  obtain ⟨-, -, ⟨c, c0, c1, h3⟩, -⟩ := hI 𝕜 n
  set M := Module.finrank ℝ (Fin n → Fin n → 𝕜) + 1
  obtain ⟨q, hq⟩ := exists_gg_inv_mul_norm_dt_pow_le 𝕜 n (α + 1) (dk 𝕜 * (ν + (n - 1) / 2 - n))
  obtain ⟨C, hC⟩ := hW.bd 1 one_pos q
  obtain ⟨C', C0, hC'⟩ := exists_norm_Fy_le_inv_pow b Φ R (q + M)
  refine ⟨fun h => (C' * |C| * (n + 1) ^ q) * (((1 + nm h) ^ M)⁻¹ * ‖dt h‖ ^ (dk 𝕜 * n)), Integrable.const_mul ?_ _, fun g hg h => ?_⟩
  · have : (volume : Measure (Fin n → 𝕜)).IsAddHaarMeasure := inferInstance
    have : (volume : Measure (Fin n → Fin n → 𝕜)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
    have ij := integrable_inv_one_add_norm_pow_finrank_succ (volume : Measure (Fin n → Fin n → 𝕜))
    have cf : Continuous fun h : G 𝕜 n => ((1 + nm h) ^ M)⁻¹ * ‖dt h‖ ^ (dk 𝕜 * n) :=
      (((continuous_const.add continuous_matrixSize₂).pow _).inv₀ fun h => by
        have := matrixSize_nonneg h
        show (1 + nm h) ^ M ≠ 0
        positivity).mul (continuous_glDet₂.norm.pow _)
    refine ⟨cf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun h => by have := matrixSize_nonneg h; positivity)).2 ?_⟩
    have := h3 (fun x => ENNReal.ofReal ((1 + ‖x‖) ^ M)⁻¹) (by fun_prop)
    refine lt_of_eq_of_lt (Eq.trans (lintegral_congr fun h => ?_) this) (ENNReal.mul_lt_top c1.lt_top ij.lintegral_lt_top)
    rw [ENNReal.ofReal_mul (by have := matrixSize_nonneg h; positivity)]; rfl
  · have d0 := norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ h)
    have X := matrixSize_nonneg h
    have Z := norm_nonneg (lr h⁻¹)
    have e : ‖χ (dt h) * ab (dt h) ((n - 1) / 2)‖ = ‖dt h‖ ^ (dk 𝕜 * (ν + (n - 1) / 2 - n)) * ‖dt h‖ ^ (dk 𝕜 * n) := by
      rw [norm_mul, hχ.nm _ (SchwartzFiniteDifferences.glDet_ne_zero₃ h), ab_norm (SchwartzFiniteDifferences.glDet_ne_zero₃ h), ← Real.rpow_add d0, ← Real.rpow_natCast, ← Real.rpow_add d0]
      congr 1; simp; ring
    have g0 := SchwartzFiniteDifferences.gauge_nonneg_gl₃ (α + 1) q h⁻¹
    have w : ‖W h⁻¹‖ ≤ |C| * gg (α + 1) q h⁻¹ := (hC _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) g0)
    have z : ((1 + ‖lr h⁻¹‖) ^ M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    rw [I, norm_mul, norm_mul, e]
    calc _ ≤ C' * (((1 + nm h) ^ (q + M))⁻¹ * ((1 + ‖lr h⁻¹‖) ^ (q + M))⁻¹) * (|C| * gg (α + 1) q h⁻¹) *
          (‖dt h‖ ^ (dk 𝕜 * (ν + (n - 1) / 2 - n)) * ‖dt h‖ ^ (dk 𝕜 * n)) := by gcongr; exact hC' h g hg
      _ = C' * (((1 + nm h) ^ (q + M))⁻¹ * ((1 + ‖lr h⁻¹‖) ^ (q + M))⁻¹) * |C| * ‖dt h‖ ^ (dk 𝕜 * n) *
          (gg (α + 1) q h⁻¹ * ‖dt h‖ ^ (dk 𝕜 * (ν + (n - 1) / 2 - n))) := by ring
      _ ≤ C' * (((1 + nm h) ^ (q + M))⁻¹ * ((1 + ‖lr h⁻¹‖) ^ (q + M))⁻¹) * |C| * ‖dt h‖ ^ (dk 𝕜 * n) *
          ((n + 1) ^ q * (1 + nm h) ^ q * (1 + ‖lr h⁻¹‖) ^ q) := mul_le_mul_of_nonneg_left (hq h) (by positivity)
      _ = (C' * |C| * (n + 1) ^ q) * (((1 + nm h) ^ M)⁻¹ * ‖dt h‖ ^ (dk 𝕜 * n)) * ((1 + ‖lr h⁻¹‖) ^ M)⁻¹ := by
          rw [pow_add (1 + nm h), pow_add (1 + ‖lr h⁻¹‖)]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) z
theorem I_int (hI : IwasawaMeasureFormula) (hχ : IsQuasiCharacterOfExponent χ ν) (hW : WhittakerWithSharpGauge b α W) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (g) : Integrable (I b χ W Φ g) (μG 𝕜 n) := by
  obtain ⟨D, h1, h2⟩ := I_dom hI hχ hW Φ (ContinuousMatrixHeight g)
  exact h1.mono' ((I_cont hχ hW.cont Φ).comp (Continuous.prodMk_left g)).aestronglyMeasurable (.of_forall (h2 g le_rfl))
theorem continuous_godementSection (hI : IwasawaMeasureFormula) (hχ : IsQuasiCharacterOfExponent χ ν) (hW : WhittakerWithSharpGauge b α W) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) : Continuous (God b χ W Φ) := by
  refine (hχ.dt.mul (ab_cont _)).mul (continuous_iff_continuousAt.2 fun g₀ => ?_)
  obtain ⟨D, h1, h2⟩ := I_dom hI hχ hW Φ (ContinuousMatrixHeight g₀ + 1)
  have c := I_cont (b := b) hχ hW.cont Φ
  refine continuousAt_of_dominated (F := fun g h => I b χ W Φ g h)
    (.of_forall fun g => (c.comp (Continuous.prodMk_left g)).aestronglyMeasurable) ?_ h1
    (.of_forall fun h => (c.comp (Continuous.prodMk_right h)).continuousAt)
  filter_upwards [continuous_Rg.continuousAt.eventually_lt_const (lt_add_one (ContinuousMatrixHeight g₀))] with g hg
  exact .of_forall (h2 g hg.le)
theorem hy_mul_left (x h : G 𝕜 n) (y) (g : G 𝕜 (n + 1)) :
    hy (x * h) (x.val *ᵥ y) g = (x.val * of (hy h y g) : Matrix (Fin n) (Fin (n + 1)) 𝕜) := by
  have e : (of fun r => (Fin.snoc ((x * h).val r) ((x.val *ᵥ y) r) : Fin (n + 1) → 𝕜)) =
      x.val * (of fun r => (Fin.snoc (h.val r) (y r) : Fin (n + 1) → 𝕜)) := by
    ext r c
    refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [mul_apply, mulVec, dotProduct]
  unfold hy
  rw [e]
  exact Matrix.mul_assoc _ _ _
theorem hy_top (v : G 𝕜 (n + 1)) (r c) : hy 1 0 v r c = v.val r.castSucc c := by
  simp [hy, mul_apply, Fin.sum_univ_castSucc, one_apply]
theorem hy_zero_uN_cat_mul (x : G 𝕜 n) (Y : NP n → 𝕜) (z) (g : G 𝕜 (n + 1)) :
    hy x 0 (uN (cat Y z) * g) = hy (x * uN Y) (x.val *ᵥ z) g := by
  have e : hy 1 0 (uN (cat Y z)) = hy (uN Y) z 1 := by
    ext r c
    rw [hy_top, hy_one_eq_snoc, unipotentOfCoordinates_eq, unipotentOfCoordinates_eq]
    refine Fin.lastCases ?_ (fun c => ?_) c
    · rw [e12, Fin.snoc_last]
    · rw [e11, Fin.snoc_castSucc]
  have := hy_mul_left x 1 0 (uN (cat Y z) * g)
  rw [mul_one, mulVec_zero] at this
  rw [this, hy_mul_left, SchwartzFiniteDifferences.augmentedRows_mul_right, e, ← hy_eq_rM_hy_one]
theorem sup_cat (Y : NP n → 𝕜) (z) : supA (uN (cat Y z)).val = supA (uN Y).val + SymplecticTransfer.eA n 𝕜 ⬝ᵥ z := by
  rw [unipotentOfCoordinates_eq, unipotentOfCoordinates_eq, superdiagonalSum_fin, superdiagonalSum_fin, Fin.sum_univ_castSucc, dotProduct, ← Finset.sum_add_distrib,
    Finset.sum_eq_zero (s := Finset.univ) (f := fun j : Fin (n + 1) => if (j : ℕ) = (Fin.last n : ℕ) + 1 then _ else (0 : 𝕜))
      fun j _ => if_neg (by have := j.2; simp; omega), add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp [e11, e12, SymplecticTransfer.eA, eq_comm]
theorem lr_uni {u : G 𝕜 n} (hu : UniT u) (x : G 𝕜 n) : lr (u * x) = lr x := by
  have : SymplecticTransfer.eA n 𝕜 ᵥ* u.val = SymplecticTransfer.eA n 𝕜 := by
    ext c
    have hl : n - 1 + 1 = n := by have := c.pos; omega
    have := lr_last u ⟨n - 1, by omega⟩ hl c
    rw [lr] at this
    rw [this, hu _ _ (Fin.le_def.2 (by have := c.2; simp only; omega)), one_apply, SymplecticTransfer.eA]
    congr 1
    simp only [Fin.ext_iff, eq_iff_iff]; omega
  rw [lr, lr, Units.val_mul, ← vecMul_vecMul, this]
theorem glDet_unipotent {u : G 𝕜 n} (hu : UniT u) : dt u = 1 := by
  rw [dt, det_of_isUpperTriangular (SchwartzFiniteDifferences.uni_tri hu)]
  exact Finset.prod_eq_one fun i _ => by rw [hu i i le_rfl, one_apply_eq]
end ArchimedeanWhittakerTheory.GaugeTorusIntegral
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeTorusIntegral
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {b : Bool} {χ : 𝕜 → ℂ} {ν α : ℝ} {W : G 𝕜 n → ℂ}
theorem int_mv (x : G 𝕜 n) {f : (Fin n → 𝕜) → ℂ} (hf : Continuous f) :
    ∫ y, f y = ab (dt x) 1 * ∫ z, f (x.val *ᵥ z) := by
  have d : (Matrix.toLin' x.val).det = dt x := LinearMap.det_toLin' _
  have m : Measurable (Matrix.toLin' x.val) := (Matrix.toLin' x.val).continuous_of_finiteDimensional.measurable
  have e : (volume : Measure (Fin n → 𝕜)).map (Matrix.toLin' x.val) = ((‖dt x‖₊ ^ dk 𝕜)⁻¹ : ℝ≥0) • volume := by
    ext s hs
    rw [Measure.map_apply m hs, A.pre_lin volume _ (d ▸ SchwartzFiniteDifferences.glDet_ne_zero₃ x), d]; rfl
  have := integral_map (μ := volume) m.aemeasurable hf.aestronglyMeasurable
  rw [e, integral_smul_nnreal_measure] at this
  simp only [toLin'_apply] at this
  rw [← this, ab, mul_one, Complex.cpow_natCast, NNReal.smul_def, Complex.real_smul]
  have := SchwartzFiniteDifferences.glDet_ne_zero₃ x
  simp only [NNReal.coe_inv, NNReal.coe_pow, coe_nnnorm]
  push_cast
  rw [mul_inv_cancel_left₀ (by simpa using fun h => absurd h this)]
def Kf (b : Bool) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (t : G 𝕜 n) (g : G 𝕜 (n + 1)) (Y : NP (n + 1) → 𝕜) : ℂ :=
  Φ (hy t⁻¹ 0 (uN Y * g)) * ps (!b) (SymplecticTransfer.supA (uN Y).val)
theorem Kf_cont (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) :
    Continuous fun q : (G 𝕜 n × G 𝕜 (n + 1)) × (NP (n + 1) → 𝕜) => Kf b Φ q.1.1 q.1.2 q.2 :=
  (Φ.continuous.comp (continuous_augmentedRows_uncurry.comp (f := fun q : (G 𝕜 n × G 𝕜 (n + 1)) × (NP (n + 1) → 𝕜) => (q.1.1⁻¹, 0, uN q.2 * q.1.2))
    (continuous_fst.fst.inv.prodMk (continuous_const.prodMk ((continuous_unipotentOfCoordinates₂.comp continuous_snd).mul continuous_fst.snd))))).mul
    ((ps_cont _).comp (SymplecticTransfer.continuous_superdiagonalSum.comp (Units.continuous_val.comp (continuous_unipotentOfCoordinates₂.comp continuous_snd))))
theorem K_meas (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) : StronglyMeasurable fun p : G 𝕜 n × G 𝕜 (n + 1) => K b Φ p.1 p.2 :=
  (Kf_cont b Φ).stronglyMeasurable.integral_prod_right'
theorem Y_le (t : G 𝕜 n) (g : G 𝕜 (n + 1)) (Y : NP (n + 1) → 𝕜) :
    ‖Y‖ ≤ (n + 1) * nm g⁻¹ * (n * nm t) * ‖hy t⁻¹ 0 (uN Y * g)‖ := by
  have h1 : ‖Y‖ ≤ ‖hy 1 0 (uN Y)‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => by
    have hp : p.1.1 ≠ Fin.last n := (p.2.trans_le (Fin.le_last _)).ne
    have := (norm_le_pi_norm _ p.1.2).trans (norm_le_pi_norm (hy 1 0 (uN Y)) (p.1.1.castPred hp))
    rwa [hy_top, Fin.castSucc_castPred, show (uN Y).val p.1.1 p.1.2 = Y p by rw [unipotentOfCoordinates_eq]; exact congrFun (cU_uG_eq_self Y) p] at this
  have h2 := norm_rM_le g⁻¹ (hy 1 0 (uN Y * g))
  rw [← SchwartzFiniteDifferences.augmentedRows_mul_right, mul_inv_cancel_right] at h2
  have p := matrixSize_nonneg t
  have q := matrixSize_nonneg g⁻¹
  have h3 : ‖hy 1 0 (uN Y * g)‖ ≤ n * nm t * ‖hy t⁻¹ 0 (uN Y * g)‖ := by
    have := hy_mul_left t t⁻¹ 0 (uN Y * g)
    rw [mul_inv_cancel, mulVec_zero] at this
    rw [this]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
    rw [mul_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (nm t * ‖hy t⁻¹ 0 (uN Y * g)‖) fun d _ => ?_).trans
      (by simp [mul_assoc]))
    rw [norm_mul]
    exact mul_le_mul (norm_entry_le_matrixSize t a d) ((norm_le_pi_norm _ c).trans (norm_le_pi_norm (hy t⁻¹ 0 (uN Y * g)) d)) (norm_nonneg _) p
  rw [mul_assoc]
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
theorem Kf_int (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (t g) : Integrable (Kf b Φ t g) := by
  obtain ⟨C, hC⟩ := schwartz_norm_le_of_le_mul_norm Φ ((n + 1) * nm g⁻¹ * (n * nm t)) (Module.finrank ℝ (NP (n + 1) → 𝕜) + 1)
  refine ((integrable_inv_one_add_norm_pow_finrank_succ volume).const_mul C).mono' ((Kf_cont b Φ).comp (Continuous.prodMk_right (t, g))).aestronglyMeasurable
    (.of_forall fun Y => ?_)
  rw [Kf, norm_mul, ps_norm, mul_one]
  exact hC _ _ (norm_nonneg _) (Y_le t g Y)
def ctE : ((NP n → 𝕜) × (Fin n → 𝕜)) ≃ₗ[ℝ] (NP (n + 1) → 𝕜) where
  toFun p := cat p.1 p.2
  invFun y := (ct1 y, ct2 y)
  map_add' p q := cat_add _ _ _ _
  map_smul' c p := cat_smul c _ _
  left_inv p := Prod.ext (topBlock_appendColumn _ _) (lastColumn_appendColumn _ _)
  right_inv y := appendColumn_topBlock_lastColumn _
theorem int_cat (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : ∃ d : ℝ≥0, d ≠ 0 ∧ ∀ f : (NP (n + 1) → 𝕜) → ℂ, Integrable f →
    ∫ Y : NP n → 𝕜, ∫ z : Fin n → 𝕜, f (cat Y z) = d * ∫ Y, f Y := by
  have hv : ((volume : Measure (NP n → 𝕜)).prod (volume : Measure (Fin n → 𝕜))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨d, d0, h⟩ := haar_map ((volume : Measure (NP n → 𝕜)).prod (volume : Measure (Fin n → 𝕜))) volume ctE
  refine ⟨d, d0, fun f hf => ?_⟩
  have m : Measurable (ctE (𝕜 := 𝕜) (n := n)) := (ctE (𝕜 := 𝕜) (n := n)).toContinuousLinearEquiv.continuous.measurable
  have i : Integrable f (Measure.map ctE ((volume : Measure (NP n → 𝕜)).prod (volume : Measure (Fin n → 𝕜)))) := by
    rw [h]; exact hf.smul_measure_nnreal
  have := integral_map m.aemeasurable i.1
  rw [h, integral_smul_nnreal_measure] at this
  rw [← integral_prod (fun p : (NP n → 𝕜) × (Fin n → 𝕜) => f (cat p.1 p.2)) ((integrable_map_measure i.1 m.aemeasurable).1 i)]
  refine Eq.trans this.symm ?_
  simp [NNReal.smul_def]
theorem I_eq (hW : GodementSections.IsUnipotentEquivariant b W) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (x g) (Y : NP n → 𝕜) : I b χ W Φ g (x⁻¹ * uN Y) =
    (∫ z, Kf b Φ x g (cat Y z)) * (W x * (χ (dt x⁻¹) * ab (dt x⁻¹) ((n + 1) / 2))) := by
  have u := uniT_uN Y
  have c : Continuous fun y => Φ (hy (x⁻¹ * uN Y) y g) * ps (!b) (lr (x⁻¹ * uN Y)⁻¹ ⬝ᵥ y) :=
    (Φ.continuous.comp (continuous_augmentedRows_uncurry.comp (f := fun y => (x⁻¹ * uN Y, y, g)) (by fun_prop))).mul
      ((ps_cont _).comp (continuous_const.dotProduct continuous_id))
  have e : ∀ z, lr x ⬝ᵥ (x⁻¹).val *ᵥ z = SymplecticTransfer.eA n 𝕜 ⬝ᵥ z := fun z => by
    rw [dotProduct_mulVec, lr, vecMul_vecMul, Units.mul_inv, vecMul_one]
  rw [I, GodementInnerIntegral, int_mv x⁻¹ c, _root_.mul_inv_rev, inv_inv, lr_uni (SchwartzFiniteDifferences.uni_inv u), hW _ (SchwartzFiniteDifferences.uni_inv u), SymplecticTransfer.superdiagonalSum_inv u,
    SchwartzFiniteDifferences.ps_neg, SchwartzFiniteDifferences.determinant_mul_eq_mul, glDet_unipotent u, mul_one, show ((n : ℂ) + 1) / 2 = (n - 1) / 2 + 1 by ring, SchwartzFiniteDifferences.ab_add (SchwartzFiniteDifferences.glDet_ne_zero₃ _)]
  simp only [Kf, hy_zero_uN_cat_mul, sup_cat, ps_add, e, ← mul_assoc _ (ps (!b) (supA (uN Y).val)),
    mul_right_comm _ (ps (!b) (supA (uN Y).val)), integral_mul_const]
  ring
theorem godement_integral_unfolding (hI : IwasawaMeasureFormula) (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ (b : Bool) (χ : 𝕜 → ℂ) (ν α : ℝ)
    (W : G 𝕜 n → ℂ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (g : G 𝕜 (n + 1)), IsQuasiCharacterOfExponent χ ν → WhittakerWithSharpGauge b α W →
    Integrable (fun t => K b Φ t g * W t * (χ (dt t⁻¹) * ab (dt t⁻¹) ((n + 1) / 2))) (νS 𝕜 n) ∧
    God b χ W Φ g = χ (dt g) * ab (dt g) (n / 2) *
      (c * ∫ t, K b Φ t g * W t * (χ (dt t⁻¹) * ab (dt t⁻¹) ((n + 1) / 2)) ∂νS 𝕜 n) := by
  obtain ⟨c, c0, h⟩ := integral_eq_integral_inv_mul_unipotent hI 𝕜 n
  obtain ⟨d, d0, h'⟩ := int_cat 𝕜 n
  have sf := (hI 𝕜 n).1
  refine ⟨c * d, mul_ne_zero c0 d0, fun b χ ν α W Φ g hχ hW => ?_⟩
  obtain ⟨i, e⟩ := h _ (I_int hI hχ hW Φ g)
  have k : ∀ x, ∫ Y : NP n → 𝕜, I b χ W Φ g (x⁻¹ * uN Y) =
      d * (K b Φ x g * W x * (χ (dt x⁻¹) * ab (dt x⁻¹) ((n + 1) / 2))) := fun x => by
    simp only [I_eq hW.ne, integral_mul_const]
    rw [h' _ (Kf_int b Φ x g), mul_assoc, mul_assoc]; rfl
  have i2 := i.integral_prod_left
  simp only [k] at i2 e
  refine ⟨(integrable_const_mul_iff (IsUnit.mk0 _ (by simpa using d0)) _).1 i2, ?_⟩
  rw [godement_eq_integral, e, integral_const_mul]
  push_cast; ring
end ArchimedeanWhittakerTheory.GaugeTorusIntegral
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.GodementUnfolding
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.GaugeTorusIntegral ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def SliceM : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (t : G 𝕜 n) (g : G 𝕜 (n + 1)),
  K b Φ t (Jn (n + 1) 𝕜 * tr g) = ab (dt t) ((n : ℂ) + 1) * ab (dt g) n * K (!b) (fun ξ => matrixFourierTransform b Φ (-ξ)) (Jn n 𝕜 * tr t) g
def GodementUnfoldingFormula : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), ∃ c : ℂ, ∀ (b : Bool) (α : ℝ) (χ : 𝕜 → ℂ) (W : G 𝕜 n → ℂ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1))
  (g : G 𝕜 (n + 1)), IsQuasiCharacter₂ χ → WhittakerWithSharpGauge b α W → God b χ W Φ g = χ (dt g) * ab (dt g) (n / 2) *
    (c * ∫ t, K b Φ t g * W t * (χ (dt t⁻¹) * ab (dt t⁻¹) (((n : ℂ) + 1) / 2)) ∂νS 𝕜 n)
theorem ps_add (b : Bool) (x y : 𝕜) : ps b (x + y) = ps b x * ps b y := by
  simp only [ps, ← Complex.exp_add, map_add]
  congr 1
  push_cast
  ring
theorem ps_zero (b : Bool) : ps b (0 : 𝕜) = 1 := by simp [ps]
theorem ps_cancel (b : Bool) (x : 𝕜) : ps (!b) x * ps b x = 1 := by
  rw [← ps_neg, ← ps_add]; simp [ps_zero]
theorem ps_cont' (b : Bool) : Continuous (ps b : 𝕜 → ℂ) := by unfold ps; fun_prop
theorem sup_cont' : Continuous fun g : G 𝕜 n => SymplecticTransfer.supA g.val := by
  unfold SymplecticTransfer.supA
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · exact Units.continuous_val.matrix_elem _ _
  · exact continuous_const
theorem augmentedRows_zero_blockEmbed_mul (h x : G 𝕜 n) (g : G 𝕜 (n + 1)) : hy h 0 (em x * g) = hy (h * x) 0 g := by
  have e : (of fun r => (Fin.snoc (h.val r) ((0 : Fin n → 𝕜) r) : Fin (n + 1) → 𝕜)) * (em x).val =
      of fun r => (Fin.snoc ((h * x).val r) ((0 : Fin n → 𝕜) r) : Fin (n + 1) → 𝕜) := by
    ext r d
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun d => ?_) d
    · simp [em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, Matrix.one_apply, Fin.ext_iff]
      exact Finset.sum_eq_zero fun c _ => if_neg c.2.ne
    · simp [em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, Units.val_mul, Matrix.mul_apply]
  unfold hy
  rw [Units.val_mul, ← Matrix.mul_assoc, e]
theorem continuous_augmentedRows (h : G 𝕜 n) (y) : Continuous (hy h y : G 𝕜 (n + 1) → _) := by
  unfold hy
  exact continuous_const.matrix_mul Units.continuous_val
theorem glDet_unipotent₂ {u : G 𝕜 n} (hu : UniT u) : dt u = 1 := by
  rw [dt, Matrix.det_of_isUpperTriangular (uni_tri hu)]
  exact Finset.prod_eq_one fun i _ => by rw [hu i i le_rfl]; simp
theorem K_uni {u : G 𝕜 n} (hu : UniT u) (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (t : G 𝕜 n) (g : G 𝕜 (n + 1)) :
    K b Φ (u * t) g = ps (!b) (supA u.val) * K b Φ t g := by
  set v : G 𝕜 (n + 1) := em u⁻¹ with hv
  have vU : UniT v := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ (uni_inv hu)
  have sv : supA v.val = - supA u.val := by rw [hv, em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup, superdiagonalSum_inv hu]
  set f : (NP (n + 1) → 𝕜) → ℂ := fun Y => Φ (hy t⁻¹ 0 (uN Y * g)) * ps (!b) (supA (uN Y).val) with hf
  have fc : Continuous f := ((Φ.continuous.comp ((continuous_augmentedRows _ _).comp (continuous_unipotentOfCoordinates₂.mul continuous_const)))).mul
    ((ps_cont' _).comp (sup_cont'.comp continuous_unipotentOfCoordinates₂))
  have mp := measurePreserving_unipotent_left_translation (𝕜 := 𝕜) (volume : Measure (NP (n + 1) → 𝕜)) vU
  have e1 : K b Φ t g = ∫ Y, f Y := rfl
  have e2 : ∫ Y, f Y = ∫ Y, f (lT v.val Y + cU v) := by
    conv_lhs => rw [← mp.map_eq]
    exact integral_map mp.measurable.aemeasurable fc.aestronglyMeasurable
  have e3 : ∀ Y, f (lT v.val Y + cU v) = ps (!b) (supA v.val) * (Φ (hy (u * t)⁻¹ 0 (uN Y * g)) * ps (!b) (supA (uN Y).val)) := fun Y => by
    have e : uN (lT v.val Y + cU v) = v * uN Y := by
      rw [ArchimedeanWhittakerTheory.GaugeTorusIntegral.unipotentOfCoordinates_eq, ArchimedeanWhittakerTheory.GaugeTorusIntegral.unipotentOfCoordinates_eq, mul_uG_eq_uG_lT_add_cU vU]
    simp only [hf, e]
    rw [superdiagonalSum_mul vU (uniT_uN Y), ps_add, _root_.mul_inv_rev, ← augmentedRows_zero_blockEmbed_mul, mul_assoc]
    ring
  have e4 : K b Φ t g = ps (!b) (supA v.val) * K b Φ (u * t) g := by
    rw [e1, e2]; simp only [e3]; rw [integral_const_mul]; rfl
  rw [e4, sv, ps_neg, Bool.not_not, ← mul_assoc, ps_cancel, one_mul]
theorem glDet_invTranspose₂ (g : G 𝕜 n) : dt (tr g) = (dt g)⁻¹ := by
  show ((g⁻¹).valᵀ).det = _
  rw [det_transpose]; exact ArchimedeanWhittakerTheory.GaugeTorusIntegral.glDet_inv₂ g
theorem dt_Jn_mul_self : dt (Jn n 𝕜) * dt (Jn n 𝕜) = 1 := by
  rw [← determinant_mul_eq_mul, Jn_mul_self_eq_one]; simp [dt]
theorem dt_Jn_succ : dt (Jn (n + 1) 𝕜) = (-1) ^ n * dt (Jn n 𝕜) := by
  unfold dt
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last n)]
  · have e : (Jn (n + 1) 𝕜).val.submatrix Fin.succ (Fin.last n).succAbove = (Jn n 𝕜).val := by
      ext r c
      simp only [submatrix_apply, Jn_val, Fin.succAbove_last, Fin.ext_iff, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
      congr 1
      apply propext
      omega
    rw [e, Jn_val, if_pos (by simp [Fin.ext_iff])]
    simp
  · intro j _ h
    rw [Jn_val, if_neg (by simpa [Fin.ext_iff, Fin.val_rev] using fun e => h (Fin.ext (by simpa using e)))]
    simp
  · simp
theorem antidiagonal_transpose_involutive (t : G 𝕜 n) : Jn n 𝕜 * tr (Jn n 𝕜 * tr t) = t := by
  have e : tr (Jn n 𝕜) = Jn n 𝕜 := Units.ext (by
    show ((Jn n 𝕜)⁻¹).valᵀ = _
    rw [Jn_inv_eq_self, Jn_transpose_eq_self])
  have e2 : tr (tr t) = t := Units.ext (transpose_transpose _)
  rw [tr_mul, e, e2, ← mul_assoc, Jn_mul_self_eq_one, one_mul]
theorem dt_Jn_mul_tr (t : G 𝕜 n) : dt (Jn n 𝕜 * tr t) = dt (Jn n 𝕜) * (dt t)⁻¹ := by rw [determinant_mul_eq_mul, glDet_invTranspose₂]
theorem QuasiCharacter.inv' {χ : 𝕜 → ℂ} (h : IsQuasiCharacter₂ χ) : IsQuasiCharacter₂ fun x => (χ x)⁻¹ := by
  have ne : ∀ x : 𝕜, x ≠ 0 → χ x ≠ 0 := fun x hx e => by
    have := h.mul x x⁻¹ hx (inv_ne_zero hx)
    rw [mul_inv_cancel₀ hx, h.one, e, zero_mul] at this
    exact one_ne_zero this
  exact ⟨by simp [h.one], fun x y hx hy => by rw [h.mul x y hx hy, mul_inv],
    h.sm.inv fun x hx => ne x hx, fun x hx => by rw [norm_inv, h.un x hx, inv_one]⟩
theorem QuasiCharacter.inv_apply {χ : 𝕜 → ℂ} (h : IsQuasiCharacter₂ χ) {x : 𝕜} (hx : x ≠ 0) : χ x⁻¹ = (χ x)⁻¹ := by
  have := h.mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, h.one] at this
  exact eq_inv_of_mul_eq_one_right this.symm
end ArchimedeanWhittakerTheory.GodementSections.GodementUnfolding
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.GodementUnfolding
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.GaugeTorusIntegral ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem hy0_cont : Continuous fun p : G 𝕜 n × G 𝕜 (n + 1) => hy p.1 0 p.2 := by
  have h1 : Continuous fun h : G 𝕜 n => (of fun r => (Fin.snoc (h.val r) ((0 : Fin n → 𝕜) r) : Fin (n + 1) → 𝕜) :
      Matrix (Fin n) (Fin (n + 1)) 𝕜) := continuous_pi fun r => continuous_pi fun c => by
    refine Fin.lastCases ?_ (fun c => ?_) c
    · simpa using continuous_const
    · simpa using Units.continuous_val.matrix_elem r c
  exact (h1.comp continuous_fst).matrix_mul (Units.continuous_val.comp continuous_snd)
theorem K_meas (b : Bool) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (g : G 𝕜 (n + 1)) : Measurable fun t : G 𝕜 n => K b Φ t g := by
  have c : Continuous fun p : G 𝕜 n × (NP (n + 1) → 𝕜) => Φ (hy p.1⁻¹ 0 (uN p.2 * g)) * ps (!b) (supA (uN p.2).val) :=
    (Φ.continuous.comp (hy0_cont.comp ((continuous_fst.inv).prodMk ((continuous_unipotentOfCoordinates₂.comp continuous_snd).mul continuous_const)))).mul
      ((ps_cont' _).comp (sup_cont'.comp (continuous_unipotentOfCoordinates₂.comp continuous_snd)))
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right' (f := fun p : G 𝕜 n × (NP (n + 1) → 𝕜) => _) c.stronglyMeasurable).measurable
theorem continuous_glDet₃ : Continuous (dt : G 𝕜 n → 𝕜) := Continuous.matrix_det Units.continuous_val
theorem ab_meas (s : ℂ) : Measurable fun x : 𝕜 => ab x s :=
  (Complex.measurable_ofReal.comp measurable_norm).pow_const _
theorem continuous_quasiCharacter_det_inv {χ : 𝕜 → ℂ} (h : IsQuasiCharacter₂ χ) : Continuous fun t : G 𝕜 n => χ (dt t⁻¹) :=
  h.sm.continuousOn.comp_continuous (continuous_glDet₃.comp continuous_inv) fun t => glDet_ne_zero₃ _
theorem ab_J (s : ℂ) : ab (dt (Jn n 𝕜)) s = 1 := by
  have h : ‖dt (Jn n 𝕜)‖ * ‖dt (Jn n 𝕜)‖ = 1 := by rw [← norm_mul, dt_Jn_mul_self]; simp
  have h2 : ‖dt (Jn n 𝕜)‖ = 1 := by nlinarith [norm_nonneg (dt (Jn n 𝕜))]
  simp [ab, h2]
theorem ab_inv_mul {x : 𝕜} (hx : x ≠ 0) (s : ℂ) : ab x⁻¹ s * ab x s = 1 := by
  rw [← ab_mul, inv_mul_cancel₀ hx, ab_one]
theorem int_J (hI : IwasawaMeasureFormula) (hS : SliceM) {b : Bool} {α : ℝ} {χ : 𝕜 → ℂ} (hχ : IsQuasiCharacter₂ χ) {W : G 𝕜 n → ℂ} (hW : WhittakerWithSharpGauge b α W)
    (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (g : G 𝕜 (n + 1)) :
    ∫ t, K b Φ t (Jn (n + 1) 𝕜 * tr g) * W t * (χ (dt t⁻¹) * ab (dt t⁻¹) (((n : ℂ) + 1) / 2)) ∂νS 𝕜 n =
      ab (dt g) n * χ (dt (Jn n 𝕜)) * ∫ t, K (!b) (fun ξ => matrixFourierTransform b Φ (-ξ)) t g * contragredientWhittaker W t *
        ((χ (dt t⁻¹))⁻¹ * ab (dt t⁻¹) (((n : ℂ) + 1) / 2)) ∂νS 𝕜 n := by
  obtain ⟨-, -, -, -, -, -, -, hN⟩ := hI 𝕜 n
  set s : ℂ := ((n : ℂ) + 1) / 2 with hs
  set F : G 𝕜 n → ℂ := fun t => K b Φ t (Jn (n + 1) 𝕜 * tr g) * W t * (χ (dt t⁻¹) * ab (dt t⁻¹) s) with hF
  have Fm : Measurable F := (((K_meas b Φ _).mul hW.cont.measurable)).mul
    ((continuous_quasiCharacter_det_inv hχ).measurable.mul ((ab_meas s).comp (continuous_glDet₃.comp continuous_inv).measurable))
  have FN : ∀ u, UniT u → ∀ t, F (u * t) = F t := fun u hu t => by
    simp only [hF]
    have e : dt (u * t)⁻¹ = dt t⁻¹ := by rw [ArchimedeanWhittakerTheory.GaugeTorusIntegral.glDet_inv₂, ArchimedeanWhittakerTheory.GaugeTorusIntegral.glDet_inv₂, determinant_mul_eq_mul, glDet_unipotent₂ hu, one_mul]
    rw [K_uni hu, hW.ne u hu, e]
    linear_combination (K b Φ t (Jn (n + 1) 𝕜 * tr g) * W t * (χ (dt t⁻¹) * ab (dt t⁻¹) s)) * ps_cancel b (supA u.val)
  rw [← (hN F Fm FN).2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show K b Φ (Jn n 𝕜 * tr t) (Jn (n + 1) 𝕜 * tr g) * W (Jn n 𝕜 * tr t) * (χ (dt (Jn n 𝕜 * tr t)⁻¹) * ab (dt (Jn n 𝕜 * tr t)⁻¹) s) =
    ab (dt g) n * χ (dt (Jn n 𝕜)) * (K (!b) (fun ξ => matrixFourierTransform b Φ (-ξ)) t g * W (Jn n 𝕜 * tr t) * ((χ (dt t⁻¹))⁻¹ * ab (dt t⁻¹) s))
  rw [hS 𝕜 n b Φ, antidiagonal_transpose_involutive, ArchimedeanWhittakerTheory.GaugeTorusIntegral.glDet_inv₂, ArchimedeanWhittakerTheory.GaugeTorusIntegral.glDet_inv₂, dt_Jn_mul_tr]
  have x0 : dt t ≠ 0 := glDet_ne_zero₃ t
  have εε := dt_Jn_mul_self (𝕜 := 𝕜) (n := n)
  have ε0 : dt (Jn n 𝕜) ≠ 0 := glDet_ne_zero₃ _
  have e2 : (dt (Jn n 𝕜) * (dt t)⁻¹)⁻¹ = dt (Jn n 𝕜) * dt t := by
    rw [mul_inv, inv_inv, (eq_inv_of_mul_eq_one_left εε).symm]
  rw [e2, hχ.mul _ _ ε0 x0, ab_mul, ab_mul, ab_J, ab_J, one_mul, one_mul, GodementUnfolding.QuasiCharacter.inv_apply hχ x0, inv_inv,
    show (n : ℂ) + 1 = s + s by rw [hs]; ring, ab_add (inv_ne_zero x0)]
  have h := ab_inv_mul x0 s
  linear_combination (ab (dt g) n * K (!b) (fun ξ => matrixFourierTransform b Φ (-ξ)) t g * W (Jn n 𝕜 * tr t) * χ (dt (Jn n 𝕜)) * χ (dt t) * ab (dt t)⁻¹ s) * h
theorem dual_of (hI : IwasawaMeasureFormula) (hS : SliceM) : Dual := by
  intro 𝕜 _ C n b α i u W Φ hu hW
  funext g
  obtain ⟨c, -, hc⟩ := godement_integral_unfolding hI 𝕜 n
  have hχ : IsQuasiCharacter₂ (C.ch i u) := C.qc i u
  set Φ₂ : SchwartzMatrixSpace 𝕜 n (n + 1) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ) (ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform.matrixFourierSchwartz b Φ) with hΦ₂
  have e : (fun ξ => matrixFourierTransform b Φ (-ξ)) = ⇑Φ₂ := funext fun ξ => by simp [hΦ₂, ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform.matrixFourierSchwartz_coe]
  have hx : IsQuasiCharacterOfExponent (C.ch i u) u.re := XC_ch_re C i u
  have r := (hc (!b) _ _ α (contragredientWhittaker W) Φ₂ g hx.inv (whittaker_contragredient hW)).2
  beta_reduce at r
  show God b (C.ch i u) W Φ (Jn (n + 1) 𝕜 * tr g) = C.ch i 0 ((-1) ^ n) * God (!b) (fun x => (C.ch i u x)⁻¹) (contragredientWhittaker W) (fun ξ => matrixFourierTransform b Φ (-ξ)) g
  rw [(hc b _ _ α W Φ _ hx hW).2, int_J hI hS hχ hW, e, r, dt_Jn_mul_tr]
  have y0 : dt g ≠ 0 := glDet_ne_zero₃ g
  have ε0 : dt (Jn (n + 1) 𝕜) ≠ 0 := glDet_ne_zero₃ _
  have hs : C.ch i u (dt (Jn (n + 1) 𝕜)) * C.ch i u (dt (Jn n 𝕜)) = C.ch i 0 ((-1) ^ n) := by
    rw [← hχ.mul _ _ ε0 (glDet_ne_zero₃ _), dt_Jn_succ, mul_assoc, dt_Jn_mul_self, mul_one, C.sh i u _ (by simp)]
    rcases neg_one_pow_eq_or 𝕜 n with e | e <;> simp [e, ab_one, ab_neg]
  have hDE := ab_inv_mul y0 ((n : ℂ) / 2)
  have hE : ab (dt g) (n : ℂ) = ab (dt g) ((n : ℂ) / 2) * ab (dt g) ((n : ℂ) / 2) := by
    rw [← ab_add y0]; congr 1; ring
  rw [hχ.mul _ _ ε0 (inv_ne_zero y0), GodementUnfolding.QuasiCharacter.inv_apply hχ y0, ab_mul, ab_J, one_mul, hE]
  set I := ∫ t, K (!b) (⇑Φ₂) t g * contragredientWhittaker W t * ((C.ch i u (dt t⁻¹))⁻¹ * ab (dt t⁻¹) (((n : ℂ) + 1) / 2)) ∂νS 𝕜 n with hI'
  linear_combination ((C.ch i u (dt g))⁻¹ * ab (dt g) ((n : ℂ) / 2) * (c : ℂ) * I * C.ch i u (dt (Jn (n + 1) 𝕜)) * C.ch i u (dt (Jn n 𝕜))) * hDE +
    ((C.ch i u (dt g))⁻¹ * ab (dt g) ((n : ℂ) / 2) * (c : ℂ) * I) * hs
end ArchimedeanWhittakerTheory.GodementSections.GodementUnfolding
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeTorusIntegral
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
open SymplecticTransfer (UniT)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
open Real in
theorem gauge_dg (β : ℝ) (N : ℕ) (t : Fin n → ℝ) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : gg β N (dg t * k) =
    exp (∑ a, (dk 𝕜 * (((n : ℝ) - 1) / 2 - a) * t a + dk 𝕜 * β * |t a|)) * ∏ p : NP n, ((1 + exp (t p.1.1 - t p.1.2)) ^ N)⁻¹ := by
  simp only [gg, GaugeIntegrability₃.dI_dg_mul_eq_exp t hk, Real.exp_sub, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  have : max (exp (t a)) (exp (t a))⁻¹ = exp |t a| := by
    rw [← Real.exp_neg, ← exp_monotone.map_max]; rfl
  rw [this, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  simp [rhoB]; ring
open Real in
theorem nu_bd {H : (Fin n → ℝ) → ℝ} (hi : Integrable H) (hm' : Measurable H) (h0 : ∀ t, 0 ≤ H t) {f : G 𝕜 n → ℂ}
    (hb : ∀ t : Fin n → ℝ, ∀ k ∈ MaximalCompactGL 𝕜 n, ‖f (dg t * k)‖ ≤ H t * exp (2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i)) :
    ‖∫ g, f g ∂νS 𝕜 n‖ ≤ ∫ t, H t := by
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  set w : (Fin n → ℝ) → ℝ≥0∞ := fun t => ENNReal.ofReal (exp (-(2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i))) with hw
  set H' : (Fin n → ℝ) → ℝ≥0∞ := fun t => ENNReal.ofReal (H t * exp (2 * dk 𝕜 * ∑ i, (rhoB n i).re * t i)) with hH
  have wm : Measurable w := ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  have Hm : Measurable H' := ENNReal.measurable_ofReal.comp (hm'.mul (Continuous.measurable (by fun_prop)))
  have cd : Continuous (dg : (Fin n → ℝ) → G 𝕜 n) := by
    have iv : ∀ t : Fin n → ℝ, (dg (𝕜 := 𝕜) t)⁻¹ = dg (fun a => -t a) := fun t =>
      inv_eq_of_mul_eq_one_left (Units.ext (by
        rw [Units.val_mul, GaugeIntegrability₃.expDiagonal_val, GaugeIntegrability₃.expDiagonal_val, diagonal_mul_diagonal, Units.val_one, ← diagonal_one]
        congr 1; ext a
        rw [← RCLike.ofReal_mul, ← Real.exp_add]; simp))
    have cv : Continuous fun t : Fin n → ℝ => (dg (𝕜 := 𝕜) t).val := by
      simp only [GaugeIntegrability₃.expDiagonal_val]
      exact Continuous.matrix_diagonal (continuous_pi fun a =>
        RCLike.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply a)))
    refine Units.continuous_iff.2 ⟨cv, ?_⟩
    simp only [iv]
    exact cv.comp (continuous_pi fun a => (continuous_apply a).neg)
  have cm : Continuous fun p : (Fin n → ℝ) × MaximalCompactGL 𝕜 n => dg (𝕜 := 𝕜) p.1 * p.2.1 :=
    (cd.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg h0), ofReal_norm, ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)]
  calc _ ≤ ∫⁻ g, ‖f g‖ₑ ∂νS 𝕜 n := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ p, ‖f (dg p.1 * p.2.1)‖ₑ ∂(((volume : Measure (Fin n → ℝ)).withDensity w).prod (hm (MaximalCompactGL 𝕜 n))) :=
        lintegral_map_le _ cm.measurable.aemeasurable
    _ ≤ ∫⁻ p, H' p.1 ∂(((volume : Measure (Fin n → ℝ)).withDensity w).prod (hm (MaximalCompactGL 𝕜 n))) :=
        lintegral_mono fun p => by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb p.1 p.2.1 p.2.2)
    _ = ∫⁻ t, H' t ∂((volume : Measure (Fin n → ℝ)).withDensity w) := by
        rw [lintegral_prod (fun p : (Fin n → ℝ) × MaximalCompactGL 𝕜 n => H' p.1) (Hm.comp measurable_fst).aemeasurable]
        simp
    _ = ∫⁻ t, w t * H' t := lintegral_withDensity_eq_lintegral_mul _ wm Hm
    _ = _ := lintegral_congr fun t => by
        rw [hw, hH, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
theorem exists_iwasawa_decomposition_dg (g : G 𝕜 n) : ∃ u, UniT u ∧ ∃ s, ∃ k ∈ MaximalCompactGL 𝕜 n, g = u * (dg s * k) := by
  obtain ⟨b, k, hk, hb, e, hd⟩ := B.exists_iwasawa_diag_eq_dI g
  have p := fun a => F.iwasawaDiag_pos g a
  have i : dg (𝕜 := 𝕜) (fun a => -Real.log (dI g a)) * dg (fun a => Real.log (dI g a)) = 1 := Units.ext (by
    rw [Units.val_mul, GaugeIntegrability₃.expDiagonal_val, GaugeIntegrability₃.expDiagonal_val, diagonal_mul_diagonal, Units.val_one, ← diagonal_one]
    congr 1; ext a
    rw [← RCLike.ofReal_mul, ← Real.exp_add]; simp)
  refine ⟨b * dg fun a => -Real.log (dI g a), fun a c h => ?_, fun a => Real.log (dI g a), k, hk, ?_⟩
  · rw [Units.val_mul, GaugeIntegrability₃.expDiagonal_val, mul_diagonal]
    rcases h.eq_or_lt with rfl | h
    · rw [hd, one_apply_eq, Real.exp_neg, Real.exp_log (p c), ← RCLike.ofReal_mul, mul_inv_cancel₀ (p c).ne', RCLike.ofReal_one]
    · rw [hb h, zero_mul, one_apply_ne h.ne']
  · rw [mul_assoc, ← mul_assoc (dg _), i, one_mul]; exact e
open Real in
theorem norm_det_expDiagonal_mul_rpow_eq_exp_sum (t : Fin n → ℝ) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (e : ℝ) : ‖dt (dg t * k)‖ ^ e = exp (∑ a, e * t a) := by
  rw [GaugeIntegrability₃.norm_dt_dg_mul_eq_prod_exp t hk, ← Real.exp_sum, ← Real.exp_mul, ← Finset.mul_sum, mul_comm]
open Real in
theorem Wh_God_of_Wh (hI : IwasawaMeasureFormula) {b : Bool} {χ : 𝕜 → ℂ} {ν α : ℝ} {W : G 𝕜 n → ℂ} (hχ : IsQuasiCharacterOfExponent χ ν) (hν : |ν| ≤ α) (hW : WhittakerWithSharpGauge b α W)
    (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) : WhittakerWithSharpGauge b α (God b χ W Φ) := by
  have ne := ArchimedeanWhittakerTheory.GodementGaugeCalculus.godementUnipotentEquivariance_of_Iw hI 𝕜 n b χ W Φ hW.ne
  refine ⟨continuous_godementSection hI hχ hW Φ, ne, fun ε hε N => ?_⟩
  have d0 : (0 : ℝ) < dk 𝕜 := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := 𝕜))
  obtain ⟨c, -, hc⟩ := godement_integral_unfolding hI 𝕜 n
  obtain ⟨M, C₃, h3⟩ := ArchimedeanWhittakerTheory.GodementGaugeCalculus.gauge_torus_integral n (dk 𝕜 * (α + ε / 2)) (dk 𝕜 * ν) (dk 𝕜 * (ε / 2)) N
    (by rw [abs_mul, abs_of_pos d0]; gcongr; linarith) (by positivity)
  obtain ⟨C₁, h1⟩ := ArchimedeanWhittakerTheory.GodementGaugeCalculus.kBd 𝕜 n b Φ M
  obtain ⟨C₂, h2⟩ := hW.bd (ε / 2) (by positivity) 0
  refine ⟨c * (|C₁| * |C₂| * C₃), fun g => ?_⟩
  obtain ⟨u, hu, s, k', hk', rfl⟩ := exists_iwasawa_decomposition_dg g
  rw [ne u hu, norm_mul, ps_norm, one_mul, SchwartzFiniteDifferences.gauge_unipotent_mul _ _ hu, (hc b χ ν α W Φ _ hχ hW).2]
  set A := |C₁| * |C₂| * exp (∑ j : Fin (n + 1), -(dk 𝕜 * (j * s j))) with hA
  have t0 : ∀ t, 0 ≤ tI (dk 𝕜 * (α + ε / 2)) (dk 𝕜 * ν) M s t := fun t => Finset.prod_nonneg fun _ _ => by positivity
  have key := nu_bd (H := fun t => A * tI (dk 𝕜 * (α + ε / 2)) (dk 𝕜 * ν) M s t) ((h3 s).1.const_mul A)
    (by unfold tI; fun_prop) (fun t => mul_nonneg (by positivity) (t0 t))
    (f := fun t => K b Φ t (dg s * k') * W t * (χ (dt t⁻¹) * ab (dt t⁻¹) ((n + 1) / 2))) fun t k hk => by
      have e : ‖χ (dt (dg t * k)⁻¹) * ab (dt (dg t * k)⁻¹) ((n + 1) / 2)‖ = exp (∑ a, -(dk 𝕜 * (ν + (n + 1) / 2)) * t a) := by
        rw [norm_mul, hχ.nm _ (SchwartzFiniteDifferences.glDet_ne_zero₃ _), ab_norm (SchwartzFiniteDifferences.glDet_ne_zero₃ _), ← rpow_add (norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ _)), glDet_inv₂, norm_inv,
          inv_rpow (norm_nonneg _), ← rpow_neg (norm_nonneg _), norm_det_expDiagonal_mul_rpow_eq_exp_sum t hk]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by simp; ring
      have a1 := (h1 t s k hk k' hk').trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      have a2 := (h2 (dg t * k)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _))
      rw [gauge_dg _ _ t hk] at a2
      rw [norm_mul, norm_mul, e]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul a1 a2 (norm_nonneg _) (by positivity)) (Real.exp_pos _).le).trans (le_of_eq ?_)
      simp only [pow_zero, inv_one, Finset.prod_const_one, mul_one, hA, tI]
      rw [Finset.prod_mul_distrib (f := fun i => exp _), ← Real.exp_sum]
      have z : ∀ a b c d e f P Q R : ℝ, a + b + c = d + e + f →
          P * (exp a * R) * (Q * exp b) * exp c = P * Q * exp d * (exp e * R) * exp f := fun a b c d e f P Q R h => by
        have := congrArg exp h
        simp only [Real.exp_add] at this
        linear_combination P * Q * R * this
      refine z _ _ _ _ _ _ _ _ _ ?_
      rw [mul_sub, Finset.sum_neg_distrib, sub_eq_neg_add, add_assoc, add_assoc, add_assoc]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by simp [rhoB]; ring
  rw [integral_const_mul] at key
  have key2 := key.trans (mul_le_mul_of_nonneg_left (h3 s).2 (by positivity))
  have e : ‖χ (dt (dg s * k')) * ab (dt (dg s * k')) (n / 2)‖ = exp (∑ a, (dk 𝕜 * (ν + n / 2)) * s a) := by
    rw [norm_mul, hχ.nm _ (SchwartzFiniteDifferences.glDet_ne_zero₃ _), ab_norm (SchwartzFiniteDifferences.glDet_ne_zero₃ _), ← rpow_add (norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ _)), norm_det_expDiagonal_mul_rpow_eq_exp_sum s hk']
    congr 1
    exact Finset.sum_congr rfl fun a _ => by simp; left; ring
  rw [norm_mul, e, norm_mul, Complex.norm_real, NNReal.norm_eq, gauge_dg _ _ s hk']
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key2 c.2) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [hA, ← Real.exp_sum]
  have z : ∀ a b c d P Q S R : ℝ, a + b + c = d →
      exp a * (P * (Q * exp b * (S * (exp c * R)))) = P * (Q * S) * (exp d * R) := fun a b c d P Q S R h => by
    have := congrArg exp h
    simp only [Real.exp_add] at this
    linear_combination P * Q * S * R * this
  refine z _ _ _ _ _ _ _ _ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by push_cast; ring
theorem kerG (hI : IwasawaMeasureFormula) : GodementStepPreservesGauge := fun 𝕜 _ C n b α i u W Φ h hW => Wh_God_of_Wh hI (XC_ch_re C i u) h hW Φ
end ArchimedeanWhittakerTheory.GaugeTorusIntegral
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GaugeTorusIntegral
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def pq (q : Fin n × Fin (n + 1)) : Prop := (q.1 : ℕ) < q.2
def e1 : NP (n + 1) ≃ {q : Fin n × Fin (n + 1) // pq q} where
  toFun x := ⟨(⟨x.1.1, by have := Fin.lt_def.1 x.2; have := x.1.2.2; omega⟩, x.1.2), Fin.lt_def.1 x.2⟩
  invFun q := ⟨(Fin.castSucc q.1.1, q.1.2), Fin.lt_def.2 q.2⟩
  left_inv x := by apply Subtype.ext; apply Prod.ext <;> rfl
  right_inv q := by apply Subtype.ext; apply Prod.ext <;> rfl
def e2 : NP (n + 1) ≃ {q : Fin n × Fin (n + 1) // ¬pq q} where
  toFun x := ⟨(⟨n - 1 - x.1.1, by have := Fin.lt_def.1 x.2; have := x.1.2.2; omega⟩,
      ⟨n - x.1.2, by have := x.1.2.2; omega⟩), by
    have := Fin.lt_def.1 x.2; have := x.1.2.2; simp only [pq]; omega⟩
  invFun q := ⟨(⟨n - 1 - q.1.1, by have := q.1.1.2; omega⟩, ⟨n - q.1.2, by have := q.1.2.2; omega⟩), by
    have h := q.2; have := q.1.1.2; have := q.1.2.2; simp only [pq] at h; exact Fin.lt_def.2 (by simp only []; omega)⟩
  left_inv x := by
    have := Fin.lt_def.1 x.2; have := x.1.2.2
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp only [] <;> omega
  right_inv q := by
    have h := q.2; have := q.1.1.2; have := q.1.2.2; simp only [pq] at h
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp only [] <;> omega
@[simp] theorem e1_symm_val (q : {q : Fin n × Fin (n + 1) // pq q}) : (e1.symm q).1 = (Fin.castSucc q.1.1, q.1.2) := rfl
@[simp] theorem e2_symm_val (q : {q : Fin n × Fin (n + 1) // ¬pq q}) :
    ((e2.symm q).1.1 : ℕ) = n - 1 - q.1.1 ∧ ((e2.symm q).1.2 : ℕ) = n - q.1.2 := ⟨rfl, rfl⟩
theorem card_eq : Fintype.card {q : Fin n × Fin (n + 1) // pq q} = Fintype.card {q : Fin n × Fin (n + 1) // ¬pq q} :=
  (Fintype.card_congr e1).symm.trans (Fintype.card_congr e2)
theorem reidx {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (F : (B → 𝕜) → ℂ) :
    ∫ y, F y = ∫ Y : A → 𝕜, F (Y ∘ e.symm) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : B => 𝕜) (fun _ : B => (volume : Measure 𝕜)) e
  have h2 := h.integral_comp (MeasurableEquiv.measurableEmbedding _) F
  refine h2.symm.trans (integral_congr_ae (.of_forall fun Y => ?_))
  show F _ = F _
  congr 1
  funext b
  obtain ⟨a, rfl⟩ := e.surjective b
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]
theorem sup_P {N : ℕ} (Y : NP N → 𝕜) :
    supA (uN Y).val = ∑ x : NP N, if (x.1.2 : ℕ) = x.1.1 + 1 then Y x else 0 := by
  rw [ArchimedeanWhittakerTheory.GaugeIntegrability₃.val_uN_eq_uMat]
  unfold supA
  rw [← Fintype.sum_prod_type' (fun a c => if a ⋖ c then ArchimedeanWhittakerTheory.GaugeIntegrability₃.uMat Y a c else 0),
    ← Fintype.sum_subtype_add_sum_subtype (fun q : Fin N × Fin N => q.1 < q.2)]
  have z : ∑ x : {q : Fin N × Fin N // ¬q.1 < q.2}, (if x.1.1 ⋖ x.1.2 then ArchimedeanWhittakerTheory.GaugeIntegrability₃.uMat Y x.1.1 x.1.2 else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => if_neg fun h => x.2 h.lt
  rw [z, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ArchimedeanWhittakerTheory.GaugeIntegrability₃.uMat Y x.1.1 x.1.2 = Y x := by simp [ArchimedeanWhittakerTheory.GaugeIntegrability₃.uMat, x.2]
  have cv : x.1.1 ⋖ x.1.2 ↔ (x.1.2 : ℕ) = x.1.1 + 1 := by
    rw [Fin.covBy_iff, Order.covBy_iff_add_one_eq]; exact eq_comm
  simp only [cv, e]

end ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GaugeTorusIntegral
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

def mulLeftRightContinuousEquiv (a : G 𝕜 n) (c : G 𝕜 m) : (Fin n → Fin m → 𝕜) ≃L[ℝ] (Fin n → Fin m → 𝕜) :=
  (LinearEquiv.ofLinear ((ml a.val c.val).restrictScalars ℝ) ((ml (a⁻¹).val (c⁻¹).val).restrictScalars ℝ)
    (LinearMap.ext fun x => by
      show ml a.val c.val (ml (a⁻¹).val (c⁻¹).val x) = x
      rw [mulLeftRight_mulLeftRight, Units.mul_inv, Units.inv_mul, mulLeftRight_one_one])
    (LinearMap.ext fun x => by
      show ml (a⁻¹).val (c⁻¹).val (ml a.val c.val x) = x
      rw [mulLeftRight_mulLeftRight, Units.inv_mul, Units.mul_inv, mulLeftRight_one_one])).toContinuousLinearEquiv
theorem mulLeftRightContinuousEquiv_apply (a : G 𝕜 n) (c : G 𝕜 m) (x) : mulLeftRightContinuousEquiv a c x = ml a.val c.val x := rfl
def mY (Y : NP (n + 1) → 𝕜) : Fin n → Fin (n + 1) → 𝕜 := fun i j => (uN Y).val (Fin.castSucc i) j
theorem hy_zero_uN_mul_eq_ml (h : G 𝕜 n) (Y : NP (n + 1) → 𝕜) (g : G 𝕜 (n + 1)) : hy h 0 (uN Y * g) = ml h.val g.val (mY Y) := by
  unfold hy
  rw [Units.val_mul, ← Matrix.mul_assoc]
  have e : (of fun r => (Fin.snoc (h.val r) ((0 : Fin n → 𝕜) r) : Fin (n + 1) → 𝕜)) * (uN Y).val = h.val * of (mY Y) := by
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [Matrix.mul_apply, mY]
  rw [e]; rfl
def z₀ : {q : Fin n × Fin (n + 1) // ¬pq q} → 𝕜 := fun q => if (q.1.1 : ℕ) = q.1.2 then 1 else 0
def c₀ : {q : Fin n × Fin (n + 1) // pq q} → 𝕜 := fun q => if (q.1.2 : ℕ) = q.1.1 + 1 then 1 else 0
theorem cu_jn_eq_mY (Y : NP (n + 1) → 𝕜) : cu 𝕜 n (n + 1) (jn pq (Y ∘ e1.symm) z₀) = mY Y := by
  funext i j
  simp only [matrixCurry_apply, mY, ArchimedeanWhittakerTheory.GaugeIntegrability₃.val_uN_eq_uMat]
  by_cases h : (i : ℕ) < j
  · have hp : pq (i, j) := h
    have hl : Fin.castSucc i < j := Fin.lt_def.2 h
    simp only [jn, dif_pos hp, ArchimedeanWhittakerTheory.GaugeIntegrability₃.uMat, of_apply, dif_pos hl, Function.comp]
    rfl
  · have hp : ¬pq (i, j) := h
    have hl : ¬Fin.castSucc i < j := fun k => h (Fin.lt_def.1 k)
    simp only [jn, dif_neg hp, ArchimedeanWhittakerTheory.GaugeIntegrability₃.uMat, of_apply, dif_neg hl, z₀, Fin.ext_iff, Fin.val_castSucc]
theorem dot_l (Y : NP (n + 1) → 𝕜) : c₀ ⬝ᵥ (Y ∘ e1.symm) = supA (uN Y).val := by
  rw [sup_P]
  simp only [dotProduct, Function.comp]
  rw [← Equiv.sum_comp e1 (fun q => c₀ q * Y (e1.symm q))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.symm_apply_apply]
  show (if (x.1.2 : ℕ) = x.1.1 + 1 then (1 : 𝕜) else 0) * Y x = _
  split_ifs <;> simp
theorem dot_r (Y : NP (n + 1) → 𝕜) : z₀ ⬝ᵥ ((-Y) ∘ e2.symm) = -supA (uN Y).val := by
  rw [sup_P, ← Finset.sum_neg_distrib]
  simp only [dotProduct, Function.comp]
  rw [← Equiv.sum_comp e2 (fun q => z₀ q * (-Y) (e2.symm q))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.symm_apply_apply]
  have h1 := Fin.lt_def.1 x.2
  have h2 := x.1.2.2
  have e : ((n - 1 - x.1.1 : ℕ) = n - x.1.2) ↔ ((x.1.2 : ℕ) = x.1.1 + 1) := by omega
  show (if (n - 1 - x.1.1 : ℕ) = n - x.1.2 then (1 : 𝕜) else 0) * (-Y) x = _
  simp only [e]
  split_ifs <;> simp
theorem ml_Jn_Jn_eq_rev (x : Fin n → Fin m → 𝕜) : ml (Jn n 𝕜).val (Jn m 𝕜).val x = fun i j => x i.rev j.rev := by
  funext i j
  simp only [ml_apply₂, of_symm_apply, Matrix.mul_apply, Jn_val, of_apply]
  rw [Finset.sum_eq_single j.rev]
  · simp
  · intro l _ hl
    have : j ≠ l.rev := fun e => hl (by rw [e, Fin.rev_rev])
    simp [this]
  · simp
theorem cu_jn_neg_eq_ml_Jn (Y : NP (n + 1) → 𝕜) :
    cu 𝕜 n (n + 1) (jn pq (-c₀) ((-Y) ∘ e2.symm)) = ml (Jn n 𝕜).val (Jn (n + 1) 𝕜).val (-mY Y) := by
  rw [ml_Jn_Jn_eq_rev]
  funext i j
  have hi := i.2
  have hj := j.2
  simp only [matrixCurry_apply, mY, ArchimedeanWhittakerTheory.GaugeIntegrability₃.val_uN_eq_uMat, Pi.neg_apply]
  have vi : ((Fin.castSucc i.rev : Fin (n + 1)) : ℕ) = n - 1 - i := by simp [Fin.val_rev] <;> omega
  have vj : (j.rev : ℕ) = n - j := by simp [Fin.val_rev] <;> omega
  by_cases h : (i : ℕ) < j
  · have hp : pq (i, j) := h
    have hl : ¬Fin.castSucc i.rev < j.rev := fun k => by have := Fin.lt_def.1 k; omega
    simp only [jn, dif_pos hp, ArchimedeanWhittakerTheory.GaugeIntegrability₃.uMat, of_apply, dif_neg hl, c₀, Pi.neg_apply, Fin.ext_iff, vi, vj]
    have e : ((j : ℕ) = i + 1) ↔ (n - 1 - i = n - (j : ℕ)) := by omega
    simp only [e]
  · have hp : ¬pq (i, j) := h
    have hl : Fin.castSucc i.rev < j.rev := Fin.lt_def.2 (by omega)
    simp only [jn, dif_neg hp, ArchimedeanWhittakerTheory.GaugeIntegrability₃.uMat, of_apply, dif_pos hl, Function.comp, Pi.neg_apply]
    congr 2
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
    · exact vi.symm
    · exact vj.symm

theorem nrm_J : ‖dt (Jn n 𝕜)‖ = 1 := by
  have h := congrArg (fun x : 𝕜 => ‖x‖) (GodementUnfolding.dt_Jn_mul_self (𝕜 := 𝕜) (n := n))
  simp only [norm_mul, norm_one] at h
  nlinarith [norm_nonneg (dt (Jn n 𝕜))]
theorem nrm_inv (t : G 𝕜 n) : ‖(t⁻¹).val.det‖ = ‖t.val.det‖⁻¹ := by
  have h : (t⁻¹).val.det * t.val.det = 1 := by rw [← det_mul, Units.inv_mul, det_one]
  have k := congrArg (fun x : 𝕜 => ‖x‖) h
  simp only [norm_mul, norm_one] at k
  exact eq_inv_of_mul_eq_one_left k
theorem int_neg {A : Type} [Fintype A] (F : (A → 𝕜) → ℂ) : ∫ Y, F (-Y) = ∫ Y, F Y := by
  have := Measure.integral_comp_smul (volume : Measure (A → 𝕜)) F (-1)
  simpa [abs_inv, abs_pow] using this
theorem ab_nat (x : 𝕜) (k : ℕ) : ab x (k : ℂ) = ((‖x‖ ^ (dk 𝕜 * k) : ℝ) : ℂ) := by
  unfold ab
  rw [show (dk 𝕜 : ℂ) * (k : ℂ) = ((dk 𝕜 * k : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
  push_cast; rfl
theorem sliceM : GodementUnfolding.SliceM := by
  intro 𝕜 _ n b Φ t g
  set a : G 𝕜 n := t⁻¹ with ha
  set c : G 𝕜 (n + 1) := Jn (n + 1) 𝕜 * tr g with hc
  let Ψ : SchwartzMap (Fin n × Fin (n + 1) → 𝕜) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ((cu 𝕜 n (n + 1)).trans (mulLeftRightContinuousEquiv a c)) Φ
  have hΨ : ∀ w, Ψ w = Φ (ml a.val c.val (cu 𝕜 n (n + 1) w)) := fun w => rfl
  have hΨ' : (⇑Ψ) = (fun ξ => Φ (ml a.val c.val ξ)) ∘ cu 𝕜 n (n + 1) := rfl
  have S := slice pq b Ψ z₀ c₀
  have L : ∫ y, Ψ (jn pq y z₀) * ps (!b) (c₀ ⬝ᵥ y) = K b Φ t c := by
    rw [reidx e1]
    refine integral_congr_ae (.of_forall fun Y => ?_)
    simp only [hΨ, cu_jn_eq_mY, dot_l, hy_zero_uN_mul_eq_ml]
    rfl
  set D : ℝ := (‖a.val.det‖ ^ (dk 𝕜 * (n + 1)) * ‖c.val.det‖ ^ (dk 𝕜 * n))⁻¹ with hD
  have htc : tr c = Jn (n + 1) 𝕜 * g := by
    have k := GodementUnfolding.antidiagonal_transpose_involutive g
    calc tr c = Jn (n + 1) 𝕜 * (Jn (n + 1) 𝕜 * tr c) := by rw [← mul_assoc, Jn_mul_self_eq_one, one_mul]
      _ = _ := by rw [hc, k]
  have hta : (tr a).val = t.valᵀ := by simp [tr, ha]
  have R : ∫ ζ, ft b Ψ (jn pq (-c₀) ζ) * ps (!b) (z₀ ⬝ᵥ ζ) =
      (D : ℂ) * K (!b) (fun ξ => matrixFourierTransform b Φ (-ξ)) (Jn n 𝕜 * tr t) g := by
    rw [reidx e2, ← int_neg (fun Y : NP (n + 1) → 𝕜 => ft b Ψ (jn pq (-c₀) (Y ∘ e2.symm)) * ps (!b) (z₀ ⬝ᵥ (Y ∘ e2.symm))),
      K, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun Y => ?_)
    have e3 : ml (tr a).val (tr c).val (ml (Jn n 𝕜).val (Jn (n + 1) 𝕜).val (-mY Y)) =
        -hy (Jn n 𝕜 * tr t)⁻¹ 0 (uN Y * g) := by
      rw [mulLeftRight_mulLeftRight, hy_zero_uN_mul_eq_ml, htc, map_neg, hta, Units.val_mul, ← Matrix.mul_assoc, ← Units.val_mul (Jn (n + 1) 𝕜), Jn_mul_self_eq_one]
      simp only [_root_.mul_inv_rev, Jn_inv_eq_self, Units.val_mul, Units.val_one, Matrix.one_mul]
      rfl
    simp only [hΨ', ← matrixFourierTransform_curry, cu_jn_neg_eq_ml_Jn, matrixFourierTransform_comp_mulLeftRight, dot_r, e3, ps_neg, Bool.not_not, neg_neg, mul_assoc]
    rfl
  have hdk : (dk 𝕜 : ℂ) ^ Fintype.card {q : Fin n × Fin (n + 1) // ¬pq q} ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (realDegree_pos₁₀ (𝕜 := 𝕜)).ne')
  rw [L, R, card_eq] at S
  have S' := mul_left_cancel₀ hdk S
  rw [S']
  congr 1
  have nc : ‖c.val.det‖ = ‖g.val.det‖⁻¹ := by
    have : c.val.det = dt (Jn (n + 1) 𝕜) * dt (tr g) := by rw [hc, Units.val_mul, det_mul]; rfl
    rw [this, norm_mul, nrm_J, one_mul, GodementUnfolding.glDet_invTranspose₂, norm_inv]; rfl
  have e : ab (dt t) ((n : ℂ) + 1) = ab (dt t) ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [e, ab_nat, ab_nat, hD, ha, nrm_inv, nc]
  simp only [inv_pow, mul_inv, inv_inv]
  push_cast
  rfl

end ArchimedeanWhittakerTheory.GodementSections.SchwartzFourierTransform
end
end
