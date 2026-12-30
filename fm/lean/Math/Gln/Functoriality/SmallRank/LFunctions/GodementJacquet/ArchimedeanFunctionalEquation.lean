import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.GaussianFourierTransform
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
section
open Matrix MvPolynomial MeasureTheory Complex
open scoped Real NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E1
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {τ : ι → 𝕜 →+* ℂ} {d : FourierOperatorData ι} {a : ℂ}
theorem realDegree_pos₃ : (0 : ℝ) < dk 𝕜 := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := 𝕜)
theorem coef_sc {χ : Fin n → 𝕜 → ℂ} {F : G 𝕜 n → ℂ} (h : Coef χ F) (z : 𝕜ˣ) (g) :
    F (g * GeneralLinearGroup.scalar _ z) = (∏ a, χ a z) * F g := by
  obtain ⟨Y, _, _, _, _, _, ν, κ, w, _, cκ, hκ, cw, hw, hF⟩ := h
  rw [hF, hF, ← integral_const_mul]
  congr 1; ext y
  rw [← mul_assoc, Loc.scalar_comm, hw y _ _ (blockTriangular_diagonal _), cB]
  congr 1
  have : ∀ a, (GeneralLinearGroup.scalar (Fin n) z).val a a = z := fun a => by simp [GeneralLinearGroup.scalar]
  have z0 : ((‖(z : 𝕜)‖ : ℝ) : ℂ) ≠ 0 := by simp
  simp only [this, Finset.prod_mul_distrib, Complex.cpow_def_of_ne_zero z0, ← Complex.exp_sum, ← Finset.mul_sum]
  have : ∑ a, rhoB n a = 0 := by
    have e := Fintype.sum_equiv Fin.revPerm (fun a => -rhoB n a) (rhoB n) fun a => by
      simp only [rhoB, Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub a.2]; push_cast; ring
    rw [Finset.sum_neg_distrib] at e
    linear_combination -e / 2
  simp [this]
theorem det_real_smul (r : ℝ) (x : Mt 𝕜 n) : (of (r • x)).det = (r : 𝕜) ^ n * (of x).det := by
  rw [show of (r • x) = (r : 𝕜) • of x by ext; simp [RCLike.real_smul_eq_coe_mul], det_smul, Fintype.card_fin]
theorem quasiCharacter_ne_zero (v : ℂ) {t : 𝕜} (h : t ≠ 0) : om 𝕜 v t ≠ 0 := by simp [om_apply₂, h]
theorem zk_hat_PG_eq (T : Tau τ d a) (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] (P : PP ι n) (s x) :
    zk (hat μ (PolynomialGaussian τ P)) s x = (∫ x, gs π x ∂μ) * (om 𝕜 (s - (n + 1) / 2) (((dk 𝕜 : ℝ) : 𝕜) ^ n))⁻¹ *
      zk (PolynomialGaussian τ (FF d P)) s ((dk 𝕜 : ℝ) • x) := by
  have := quasiCharacter_ne_zero (s - (n + 1) / 2) (pow_ne_zero n (RCLike.ofReal_ne_zero.2 (realDegree_pos₃ (𝕜 := 𝕜)).ne' : ((dk 𝕜 : ℝ) : 𝕜) ≠ 0))
  simp only [zk, hat, PolynomialGaussian, ft T, det_real_smul, map_mul]
  generalize s - (n + 1) / 2 = v at this ⊢
  field_simp
theorem gj1 (T : Tau τ d a) (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] {χ : Fin n → 𝕜 → ℂ} {Γ Γ' Γ₁ Γ₁' h : ℂ → ℂ} {σ : ℝ}
    (P : PP ι n) {m : ℕ} {z : Fin m → ℂ} {l : Fin m → ℂ → ℂ} (hσ : (n + 1) / 2 ≤ σ) (hz : ∀ j, σ < (z j).re)
    (hl : ∀ j, Differentiable ℂ (l j)) (H : ∀ F, Coef χ F → (∀ j, Integrable (fun x => ev τ x P * gs π x * DetTwistedFunction F (om 𝕜 (z j - (n + 1) / 2)) x) μ) ∧
      (∀ s : ℂ, σ < s.re → GaussianPolynomialIntegral μ τ F (om 𝕜 (s - (n + 1) / 2)) P =
        Γ s * ∑ j, l j s * GaussianPolynomialIntegral μ τ F (om 𝕜 (z j - (n + 1) / 2)) P) ∧ ∀ s : ℂ, s.re < -σ →
      GaussianPolynomialIntegral μ τ (F ∘ SymplecticTransfer.starGL) (om 𝕜 (1 - s - (n + 1) / 2)) (FF d P) = Γ' s * ∑ j, l j s * GaussianPolynomialIntegral μ τ F (om 𝕜 (z j - (n + 1) / 2)) P)
    (hh : Differentiable ℂ h) (e1 : ∀ s, Γ s = Γ₁ s * h s)
    (e2 : ∀ s, (om 𝕜 (1 - s - (n + 1) / 2) (((dk 𝕜 : ℝ) : 𝕜) ^ n))⁻¹ * (∏ a, χ a (dk 𝕜 : ℝ)) * Γ' s = Γ₁' s * h s) :
    GodementJacquetEntireKernel μ χ (PolynomialGaussian τ P) Γ₁ fun s => (∫ x, gs π x ∂μ) * (|((dk 𝕜 : ℝ) ^ Module.finrank ℝ (Mt 𝕜 n))⁻¹| : ℝ) * Γ₁' s := by
  have r0 := (realDegree_pos₃ (𝕜 := 𝕜)).ne'
  refine ⟨σ, m, fun j => zk (PolynomialGaussian τ P) (z j), fun j s => h s * l j s, fun j => integrable_zk_PG T.nm μ P (hσ.trans (hz j).le),
    fun j => hh.mul (hl j), fun s hs => integrable_zk_PG T.nm μ P (hσ.trans hs.le), fun s hs => ?_, fun F hF => ⟨fun j => ((H F hF).1 j).congr (.of_forall fun x => by simp only [zk, PolynomialGaussian, DetTwistedFunction]; ring), fun s hs => ?_, fun s hs => ?_⟩⟩
  · rw [_root_.funext (zk_hat_PG_eq T μ P (1 - s))]
    exact ((integrable_zk_PG T.nm μ _ (by simp; linarith)).comp_smul r0).const_mul _
  · simp only [integral_zk_mul_eq_Zf, (H F hF).2.1 s hs, e1, mul_assoc, ← Finset.mul_sum]
  · have e (x : Mt 𝕜 n) : zk (PolynomialGaussian τ (FF d P)) (1 - s) ((dk 𝕜 : ℝ) • x) * F (SymplecticTransfer.starGL (un x)) = (∏ a, χ a (dk 𝕜 : ℝ)) *
        (zk (PolynomialGaussian τ (FF d P)) (1 - s) ((dk 𝕜 : ℝ) • x) * (F ∘ SymplecticTransfer.starGL) (un ((dk 𝕜 : ℝ) • x))) := by
      by_cases h0 : (of x).det = 0
      · have : (dk 𝕜 : ℂ) * (1 - s - (n + 1) / 2) ≠ 0 := mul_ne_zero (by exact_mod_cast r0) fun e => by
          have := congrArg re e; simp at this; linarith
        simp [zk, det_real_smul, h0, om_apply₂, this]
      let u : 𝕜ˣ := Units.mk0 ((dk 𝕜 : ℝ) : 𝕜) (RCLike.ofReal_ne_zero.2 r0)
      have : un ((dk 𝕜 : ℝ) • x) = un x * GeneralLinearGroup.scalar _ u := Units.ext (by
        rw [val_un_of_det_ne_zero (by rw [det_real_smul]; exact mul_ne_zero (pow_ne_zero _ u.ne_zero) h0), Units.val_mul, val_un_of_det_ne_zero h0]
        ext a b
        show _ = (of x * diagonal (fun _ => u.val) : Matrix (Fin n) (Fin n) 𝕜) a b
        simp [u, RCLike.real_smul_eq_coe_mul, mul_comm])
      have k := coef_sc hF u (SymplecticTransfer.starGL (un x) * GeneralLinearGroup.scalar _ u⁻¹)
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at k
      rw [Function.comp, this, SymplecticTransfer.starGL_mul, AutomorphicRepresentationsGL.star_scalar, k]; simp only [u, Units.val_mk0]; ring
    simp only [zk_hat_PG_eq T, mul_assoc, integral_const_mul, e]
    rw [Measure.integral_comp_smul μ (fun x => zk (PolynomialGaussian τ (FF d P)) (1 - s) x * (F ∘ SymplecticTransfer.starGL) (un x)), integral_zk_mul_eq_Zf, (H F hF).2.2 s hs]
    simp only [integral_zk_mul_eq_Zf, ← Finset.mul_sum, real_smul]
    linear_combination (∫ x, gs π x ∂μ) * (|((dk 𝕜 : ℝ) ^ Module.finrank ℝ (Mt 𝕜 n))⁻¹| : ℝ) *
      (∑ j, l j s * GaussianPolynomialIntegral μ τ F (om 𝕜 (z j - (n + 1) / 2)) P) * e2 s
theorem c_ne (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] :
    (∫ x, gs π x ∂μ) * (|((dk 𝕜 : ℝ) ^ Module.finrank ℝ (Mt 𝕜 n))⁻¹| : ℝ) ≠ 0 :=
  mul_ne_zero (integral_gs_mul_ep μ 0).2 (ofReal_ne_zero.2 (abs_ne_zero.2 (inv_ne_zero (pow_ne_zero _ (realDegree_pos₃ (𝕜 := 𝕜)).ne'))))
theorem gammaReal_add_two_mul {x : ℂ} (hx : 0 < x.re) (j : ℕ) : Gammaℝ (x + 2 * j) = Gammaℝ x * pR 2 x j := by
  induction j with
  | zero => simp [pR]
  | succ j ih =>
    rw [pR_succ_eq_mul, ← mul_assoc, ← ih, show x + 2 * (j + 1 : ℕ) = x + 2 * j + 2 by push_cast; ring, Gammaℝ_add_two fun e => by
      have := congrArg re e; simp at this; linarith [Nat.cast_nonneg (α := ℝ) j]]
    have := pi0; field_simp
theorem exists_polynomial_eval_eq_pR (δ x : ℂ) (j) : ∃ q : Polynomial ℂ, ∀ s, pR δ (x + s) j = q.eval s :=
  ⟨∏ r ∈ Finset.range j, (Polynomial.C (x + δ * r) + Polynomial.X) * Polynomial.C (δ * π)⁻¹, fun s => by
    simp only [pR, Polynomial.eval_prod]; exact Finset.prod_congr rfl fun r _ => by simp; ring⟩
theorem risingProduct_zero (δ : ℂ) (j) : pR δ 0 j = 0 ^ j := by rcases j with _ | j <;> [simp [pR]; simp [pR_succ_eq_mul_shift]]
theorem moment_real_character_eq_gamma (e : ℕ) {v : ℂ} (hv : 0 ≤ v.re) (ψ : ℝ → ℂ) (h : ∀ t, t ≠ 0 → ψ t = chR e v t) :
    gaussianMoment volume τR ψ = Gammaℝ (v + 1 + (e % 2 : ℕ)) • RealMoment e v := _root_.funext fun m => by
  rw [gaussian_moment_real e hv ψ h, Pi.smul_apply, RealMoment, smul_eq_mul, mul_ite, mul_zero]
  refine if_ctx_congr Iff.rfl (fun k => ?_) fun _ => rfl
  rw [← gammaReal_add_two_mul (by simp; positivity)]
  have : m () = e % 2 + 2 * (m () / 2) := by rw [Nat.even_iff] at k; omega
  congr 1; conv_lhs => rw [this]
  push_cast; ring
theorem moment_complex_character_eq_gamma (k : ℤ) {v : ℂ} (hv : 0 ≤ v.re) (ψ : ℂ → ℂ) (h : ∀ t, t ≠ 0 → ψ t = chC k v t) :
    gaussianMoment volume τC ψ = (π * Gammaℝ (2 * (v + (k.natAbs : ℂ) / 2 + 1))) • ComplexMoment k v := _root_.funext fun m => by
  rw [gaussian_moment_complex k hv ψ h, Pi.smul_apply, ComplexMoment, smul_eq_mul, mul_ite, mul_zero]
  refine if_ctx_congr Iff.rfl (fun e => ?_) fun _ => rfl
  have p (x : ℂ) (j) : pR 1 x j = pR 2 (2 * x) j := Finset.prod_congr rfl fun r _ => by have := pi0; field_simp
  rw [p, mul_assoc, ← gammaReal_add_two_mul (by simp; positivity)]
  have : m true + m false = k.natAbs + 2 * min (m true) (m false) := by omega
  congr 2
  rw [← Nat.cast_add, this]; push_cast; ring
theorem ex_σ (u : Fin n → ℂ) : ∃ σ : ℝ, (n + 1) / 2 ≤ σ ∧ ∀ a, 1 + |(u a).re| ≤ σ :=
  ⟨(n + 1) / 2 + 1 + ‖u‖, by linarith [norm_nonneg u], fun a => by
    have := (abs_re_le_norm _).trans (norm_le_pi_norm u a); have : (0 : ℝ) ≤ (n + 1) / 2 := by positivity
    linarith⟩
theorem om0 {v : ℂ} (h : 0 < v.re) : om 𝕜 v 0 = 0 := by
  have : (dk 𝕜 : ℂ) * v ≠ 0 := mul_ne_zero (by exact_mod_cast (realDegree_pos₃ (𝕜 := 𝕜)).ne') fun e => by simp [e] at h
  simp [om_apply₂, this]
theorem nI : (-I) ^ 2 = -1 := by simp
theorem oR (v : ℂ) (t : ℝ) (_ : t ≠ 0) : om ℝ v t = chR 0 v t := by simp [om_apply₂, chR, dk]
theorem godementJacquet_real_identity (μ : Measure (Mt ℝ n)) [μ.IsAddHaarMeasure] (e : Fin n → ℕ) (u : Fin n → ℂ) {σ : ℝ} (s1 : (n + 1) / 2 ≤ σ)
    (s2 : ∀ a, 1 + |(u a).re| ≤ σ) (P : PP Unit n) : ∃ (m : ℕ) (z : Fin m → ℂ) (l : Fin m → ℂ → ℂ), (∀ j, σ < (z j).re) ∧
      (∀ j, Differentiable ℂ (l j)) ∧ ∀ F, Coef (fun i => chR (e i) (u i)) F →
      (∀ j, Integrable (fun x => Z.ev τR x P * gs π x * DetTwistedFunction F (om ℝ (z j - (n + 1) / 2)) x) μ) ∧
      (∀ s : ℂ, σ < s.re → GaussianPolynomialIntegral μ τR F (om ℝ (s - (n + 1) / 2)) P = (∏ a, Gammaℝ (s + u a + (e a % 2 : ℕ))) *
        ∑ j, l j s * GaussianPolynomialIntegral μ τR F (om ℝ (z j - (n + 1) / 2)) P) ∧
      ∀ s : ℂ, s.re < -σ → GaussianPolynomialIntegral μ τR (F ∘ SymplecticTransfer.starGL) (om ℝ (1 - s - (n + 1) / 2)) (FF (dR (-I)) P) =
        (∏ a, ((-I) ^ (e a % 2))⁻¹ * Gammaℝ (1 - s - u a + (e a % 2 : ℕ))) * ∑ j, l j s * GaussianPolynomialIntegral μ τR F (om ℝ (z j - (n + 1) / 2)) P := by
  have m1 : gaussianMoment volume τR 1 = RealMoment 0 0 := by simpa using moment_real_character_eq_gamma 0 (v := 0) le_rfl 1 (by simp [chR])
  have m0 : (fun m : Unit → ℕ => ∏ i, (0 : ℂ) ^ m i) = RealMoment 0 (-1) := _root_.funext fun m => by
    rcases Nat.even_or_odd' (m ()) with ⟨j, h | h⟩ <;> simp [RealMoment, h, risingProduct_zero, parity_simps, pow_mul]
  refine gj0 tauR (clR nI) μ volume ⟨1, 0, 0, by simp [m1], by rw [m0]; simp⟩ ⟨1, 0, -1, by rw [m0]; simp, by simp [m1]⟩
    (χ' := fun i => chR (e i.rev) (-u i.rev)) (fun a t ht => ?_) (fun a s => RealMoment (e a) (u a - 1 + s)) (fun a m => ?_) _ _ σ
    (fun s => s - (n + 1) / 2) (fun s => 1 - s - (n + 1) / 2) (fun s hs => ?_) (fun s hs => ?_) P
  · have : SignType.sign t⁻¹ = SignType.sign t := by rcases lt_or_gt_of_ne ht with h | h <;> simp [h]
    simp [chR, this, cpow_neg, inv_cpow _ _ (show arg ((|t| : ℝ) : ℂ) ≠ π by simp [arg_ofReal_of_nonneg, Real.pi_ne_zero.symm])]
  · obtain ⟨q, hq⟩ := exists_polynomial_eval_eq_pR 2 (u a + (e a % 2 : ℕ)) (m () / 2)
    refine ⟨if Even (m () + e a) then q else 0, fun s => ?_⟩
    rw [RealMoment]; split_ifs
    · rw [← hq]; congr 1; ring
    · simp
  · have k (a) : 0 ≤ (u a + (n - 1) / 2 + (s - (n + 1) / 2)).re := by simp; linarith [s2 a, neg_abs_le (u a).re]
    refine ⟨omR e u (om0 (by simp; linarith)) (oR _) k, fun a => ⟨?_, Gammaℝ_ne_zero_of_re_pos ?_⟩⟩
    · rw [moment_real_character_eq_gamma _ (k a) _ (psi_chR_eq e u (oR _) a), add_zero, show u a + (n - 1) / 2 + (s - (n + 1) / 2) = u a - 1 + s by ring,
        show u a - 1 + s + 1 = s + u a by ring]
    · simp only [add_re, natCast_re]; linarith [s2 a, neg_abs_le (u a).re, Nat.cast_nonneg (α := ℝ) (e a % 2)]
  · have k (a : Fin n) : 0 ≤ (-u a.rev + (n - 1) / 2 + (1 - s - (n + 1) / 2)).re := by
      simp; linarith [s2 a.rev, le_abs_self (u a.rev).re]
    refine ⟨omR (fun i => e i.rev) (fun i => -u i.rev) (om0 (by simp; linarith)) (oR _) k,
      fun a => ⟨_, ?_, 1, e a, u a - 1 + s, by simp, rfl⟩⟩
    rw [moment_real_character_eq_gamma _ (k a.rev) _ (psi_chR_eq (fun i => e i.rev) (fun i => -u i.rev) (oR _) a.rev), smul_smul, one_mul, mul_right_comm,
      inv_mul_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 I_ne_zero)), one_mul, Fin.rev_rev, add_zero,
      show -u a + (n - 1) / 2 + (1 - s - (n + 1) / 2) = -(u a - 1 + s) - 1 by ring, show -(u a - 1 + s) - 1 + 1 = 1 - s - u a by ring]
theorem gjR (μ : Measure (Mt ℝ n)) [μ.IsAddHaarMeasure] (e : Fin n → ℕ) (u : Fin n → ℂ) : ∃ ε : ℂ, ε ≠ 0 ∧ ∀ P : PP Unit n,
    GodementJacquetEntireKernel μ (fun i => chR (e i) (u i)) (PolynomialGaussian τR P) (fun s => ∏ i, Gammaℝ (s + u i + (e i % 2 : ℕ)))
      fun s => ε * ∏ i, Gammaℝ (1 - s - u i + (e i % 2 : ℕ)) := by
  obtain ⟨σ, s1, s2⟩ := ex_σ u
  refine ⟨_, mul_ne_zero (c_ne μ) (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
    inv_ne_zero (pow_ne_zero (e i % 2) (neg_ne_zero.2 I_ne_zero))), fun P => ?_⟩
  obtain ⟨m, z, l, hz, hl, H⟩ := godementJacquet_real_identity μ e u s1 s2 P
  have := gj1 tauR μ P s1 hz hl H (differentiable_const 1) (fun s => (mul_one _).symm)
    (Γ₁' := fun s => (∏ i, ((-I) ^ (e i % 2))⁻¹) * ∏ i, Gammaℝ (1 - s - u i + (e i % 2 : ℕ))) fun s => by
      simp [dk, chR, Finset.prod_mul_distrib]
  simpa only [← mul_assoc] using this
theorem gammaReal_two_mul_eq_gammaComplex (x : ℂ) : Gammaℝ (2 * x) = Gammaℂ x * 2 ^ (x - 1) := by
  rw [Gammaℝ_def, Gammaℂ_def, show (2 * π : ℂ) = (2 : ℝ) * (π : ℝ) by simp, mul_cpow_ofReal_nonneg zero_le_two Real.pi_pos.le,
    cpow_sub _ _ two_ne_zero, show -(2 * x) / 2 = -x by ring, show 2 * x / 2 = x by ring, cpow_neg (2 : ℝ)]
  have : (2 : ℂ) ^ x ≠ 0 := by simp
  simp; field_simp
theorem omega_complex_eq_character (v : ℂ) (t : ℂ) (_ : t ≠ 0) : om ℂ v t = chC 0 v t := by simp [om_apply₂, chC, dk]
theorem godementJacquet_complex_identity (μ : Measure (Mt ℂ n)) [μ.IsAddHaarMeasure] (k : Fin n → ℤ) (u : Fin n → ℂ) {σ : ℝ} (s1 : (n + 1) / 2 ≤ σ)
    (s2 : ∀ a, 1 + |(u a).re| ≤ σ) (P : PP Bool n) : ∃ (m : ℕ) (z : Fin m → ℂ) (l : Fin m → ℂ → ℂ), (∀ j, σ < (z j).re) ∧
      (∀ j, Differentiable ℂ (l j)) ∧ ∀ F, Coef (fun i => chC (k i) (u i)) F →
      (∀ j, Integrable (fun x => Z.ev τC x P * gs π x * DetTwistedFunction F (om ℂ (z j - (n + 1) / 2)) x) μ) ∧
      (∀ s : ℂ, σ < s.re → GaussianPolynomialIntegral μ τC F (om ℂ (s - (n + 1) / 2)) P = (∏ a, π * Gammaℝ (2 * (s + u a + ((k a).natAbs : ℂ) / 2))) *
        ∑ j, l j s * GaussianPolynomialIntegral μ τC F (om ℂ (z j - (n + 1) / 2)) P) ∧
      ∀ s : ℂ, s.re < -σ → GaussianPolynomialIntegral μ τC (F ∘ SymplecticTransfer.starGL) (om ℂ (1 - s - (n + 1) / 2)) (FF (dC (-I)) P) =
        (∏ a, ((-I) ^ (k a).natAbs)⁻¹ * (π * Gammaℝ (2 * (1 - s - u a + ((k a).natAbs : ℂ) / 2)))) *
          ∑ j, l j s * GaussianPolynomialIntegral μ τC F (om ℂ (z j - (n + 1) / 2)) P := by
  have m1 : gaussianMoment volume τC 1 = ComplexMoment 0 0 := by
    have := moment_complex_character_eq_gamma 0 (v := 0) le_rfl 1 (by simp [chC])
    simpa [Gammaℝ_def, cpow_neg_one, pi0] using this
  have m0 : (fun m : Bool → ℕ => ∏ i, (0 : ℂ) ^ m i) = ComplexMoment 0 (-1) := _root_.funext fun m => by
    simp only [ComplexMoment, Fintype.prod_bool]
    rcases m true with _ | a <;> rcases m false with _ | b <;> simp [risingProduct_zero] <;> omega
  refine gj0 tauC (clC nI) μ volume ⟨1, 0, 0, by simp [m1], by rw [m0]; simp⟩ ⟨1, 0, -1, by rw [m0]; simp, by simp [m1]⟩
    (χ' := fun i => chC (-k i.rev) (-u i.rev)) (fun a t ht => ?_) (fun a s => ComplexMoment (k a) (u a - 1 + s)) (fun a m => ?_) _ _ σ
    (fun s => s - (n + 1) / 2) (fun s => 1 - s - (n + 1) / 2) (fun s hs => ?_) (fun s hs => ?_) P
  · simp [chC, cpow_neg, inv_cpow _ _ (show arg ((‖t‖ : ℝ) : ℂ) ≠ π by simp [arg_ofReal_of_nonneg, Real.pi_ne_zero.symm]),
      div_eq_mul_inv, mul_zpow, mul_comm]
  · obtain ⟨q, hq⟩ := exists_polynomial_eval_eq_pR 1 (u a + ((k a).natAbs : ℂ) / 2) (min (m true) (m false))
    refine ⟨if (m true : ℤ) - m false + k a = 0 then q else 0, fun s => ?_⟩
    rw [ComplexMoment]; split_ifs
    · rw [← hq]; congr 1; ring
    · simp
  · have h (a) : 0 ≤ (u a + (n - 1) / 2 + (s - (n + 1) / 2)).re := by simp; linarith [s2 a, neg_abs_le (u a).re]
    refine ⟨omC k u (om0 (by simp; linarith)) (omega_complex_eq_character _) h, fun a => ⟨?_, mul_ne_zero pi0 (Gammaℝ_ne_zero_of_re_pos ?_)⟩⟩
    · rw [moment_complex_character_eq_gamma _ (h a) _ (psi_chC_eq k u (omega_complex_eq_character _) a), add_zero, show u a + (n - 1) / 2 + (s - (n + 1) / 2) = u a - 1 + s by ring,
        show u a - 1 + s + ((k a).natAbs : ℂ) / 2 + 1 = s + u a + ((k a).natAbs : ℂ) / 2 by ring]
    · simp; linarith [s2 a, neg_abs_le (u a).re, abs_nonneg (k a : ℝ)]
  · have h (a : Fin n) : 0 ≤ (-u a.rev + (n - 1) / 2 + (1 - s - (n + 1) / 2)).re := by
      simp; linarith [s2 a.rev, le_abs_self (u a.rev).re]
    refine ⟨omC (fun i => -k i.rev) (fun i => -u i.rev) (om0 (by simp; linarith)) (omega_complex_eq_character _) h,
      fun a => ⟨_, ?_, 1, k a, u a - 1 + s, by simp, rfl⟩⟩
    rw [moment_complex_character_eq_gamma _ (h a.rev) _ (psi_chC_eq (fun i => -k i.rev) (fun i => -u i.rev) (omega_complex_eq_character _) a.rev), smul_smul, one_mul, mul_right_comm,
      inv_mul_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 I_ne_zero)), one_mul, Fin.rev_rev, add_zero, Int.natAbs_neg,
      show -u a + (n - 1) / 2 + (1 - s - (n + 1) / 2) = -(u a - 1 + s) - 1 by ring,
      show -(u a - 1 + s) - 1 + ((k a).natAbs : ℂ) / 2 + 1 = 1 - s - u a + ((k a).natAbs : ℂ) / 2 by ring]
theorem gjC (μ : Measure (Mt ℂ n)) [μ.IsAddHaarMeasure] (k : Fin n → ℤ) (u : Fin n → ℂ) : ∃ ε : ℂ, ε ≠ 0 ∧ ∀ P : PP Bool n,
    GodementJacquetEntireKernel μ (fun i => chC (k i) (u i)) (PolynomialGaussian τC P) (fun s => ∏ i, Gammaℂ (s + u i + ((k i).natAbs : ℂ) / 2))
      fun s => ε * ∏ i, Gammaℂ (1 - s - u i + ((k i).natAbs : ℂ) / 2) := by
  obtain ⟨σ, s1, s2⟩ := ex_σ u
  refine ⟨_, mul_ne_zero (c_ne μ) (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => mul_ne_zero
    (inv_ne_zero (pow_ne_zero (k i).natAbs (neg_ne_zero.2 I_ne_zero))) (show (2 : ℂ) ^ (n : ℂ) ≠ 0 by simp)), fun P => ?_⟩
  obtain ⟨m, z, l, hz, hl, H⟩ := godementJacquet_complex_identity μ k u s1 s2 P
  have := gj1 tauC μ P s1 hz hl H (h := fun s => ∏ i, π * 2 ^ (s + u i + ((k i).natAbs : ℂ) / 2 - 1))
    (Γ₁ := fun s => ∏ i, Gammaℂ (s + u i + ((k i).natAbs : ℂ) / 2))
    (Differentiable.fun_finset_prod fun i _ => (Differentiable.const_cpow (by fun_prop) (.inl two_ne_zero)).const_mul _)
    (fun s => by simp only [gammaReal_two_mul_eq_gammaComplex, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring)
    (Γ₁' := fun s => (∏ i, ((-I) ^ (k i).natAbs)⁻¹ * 2 ^ (n : ℂ)) * ∏ i, Gammaℂ (1 - s - u i + ((k i).natAbs : ℂ) / 2)) fun s => by
      rw [map_pow, ← inv_pow, ← Fin.prod_const]
      simp only [gammaReal_two_mul_eq_gammaComplex, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : (om ℂ (1 - s - (n + 1) / 2) ((dk ℂ : ℝ) : ℂ))⁻¹ * chC (k i) (u i) ((dk ℂ : ℝ) : ℂ) *
          2 ^ (1 - s - u i + ((k i).natAbs : ℂ) / 2 - 1) = 2 ^ (n : ℂ) * 2 ^ (s + u i + ((k i).natAbs : ℂ) / 2 - 1) := by
        rw [← cpow_add (n : ℂ) _ (two_ne_zero' ℂ)]
        simp only [om_apply₂, chC, dk, finrank_real_complex]
        simp [← cpow_neg, ← cpow_add _ _ (two_ne_zero' ℂ)]
        congr 1; ring
      linear_combination (((-I) ^ (k i).natAbs)⁻¹ * π * Gammaℂ (1 - s - u i + ((k i).natAbs : ℂ) / 2)) * this
  simpa only [← mul_assoc] using this
end RankinSelbergTheory.E1
end
end
section
open Matrix MvPolynomial MeasureTheory Complex
open scoped Real NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetArchimedean
open RankinSelbergTheory.E1
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {τ : ι → 𝕜 →+* ℂ} {d : FourierOperatorData ι} {a : ℂ}
def GJs (σ : ℝ) (μ : Measure (Mt 𝕜 n)) (χ : Fin n → 𝕜 → ℂ) (Φ : Mt 𝕜 n → ℂ) (Γ Γ' : ℂ → ℂ) : Prop :=
  ∃ (m : ℕ) (κ : Fin m → Mt 𝕜 n → ℂ) (l : Fin m → ℂ → ℂ), (∀ j, Integrable (κ j) μ) ∧ (∀ j, Differentiable ℂ (l j)) ∧
    (∀ s : ℂ, σ < s.re → Integrable (zk Φ s) μ) ∧ (∀ s : ℂ, s.re < -σ → Integrable (zk (hat μ Φ) (1 - s)) μ) ∧
    ∀ F, Coef χ F → (∀ j, Integrable (fun x => κ j x * F (un x)) μ) ∧ (∀ s : ℂ, σ < s.re → ∫ x, zk Φ s x * F (un x) ∂μ = Γ s * ∑ j, l j s * ∫ x, κ j x * F (un x) ∂μ) ∧
      ∀ s : ℂ, s.re < -σ → ∫ x, zk (hat μ Φ) (1 - s) x * F (SymplecticTransfer.starGL (un x)) ∂μ =
        Γ' s * ∑ j, l j s * ∫ x, κ j x * F (un x) ∂μ
theorem godementJacquet_of_gamma_factorisation (T : Tau τ d a) (μ : Measure (Mt 𝕜 n)) [μ.IsAddHaarMeasure] {χ : Fin n → 𝕜 → ℂ} {Γ Γ' Γ₁ Γ₁' h : ℂ → ℂ} {σ : ℝ}
    (P : PP ι n) {m : ℕ} {z : Fin m → ℂ} {l : Fin m → ℂ → ℂ} (hσ : (n + 1) / 2 ≤ σ) (hz : ∀ j, σ < (z j).re)
    (hl : ∀ j, Differentiable ℂ (l j)) (H : ∀ F, Coef χ F → (∀ j, Integrable (fun x => ev τ x P * gs π x * DetTwistedFunction F (om 𝕜 (z j - (n + 1) / 2)) x) μ) ∧
      (∀ s : ℂ, σ < s.re → GaussianPolynomialIntegral μ τ F (om 𝕜 (s - (n + 1) / 2)) P =
        Γ s * ∑ j, l j s * GaussianPolynomialIntegral μ τ F (om 𝕜 (z j - (n + 1) / 2)) P) ∧ ∀ s : ℂ, s.re < -σ →
      GaussianPolynomialIntegral μ τ (F ∘ SymplecticTransfer.starGL) (om 𝕜 (1 - s - (n + 1) / 2)) (FF d P) = Γ' s * ∑ j, l j s * GaussianPolynomialIntegral μ τ F (om 𝕜 (z j - (n + 1) / 2)) P)
    (hh : Differentiable ℂ h) (e1 : ∀ s, Γ s = Γ₁ s * h s)
    (e2 : ∀ s, (om 𝕜 (1 - s - (n + 1) / 2) (((dk 𝕜 : ℝ) : 𝕜) ^ n))⁻¹ * (∏ a, χ a (dk 𝕜 : ℝ)) * Γ' s = Γ₁' s * h s) :
    GJs σ μ χ (PolynomialGaussian τ P) Γ₁ fun s => (∫ x, gs π x ∂μ) * (|((dk 𝕜 : ℝ) ^ Module.finrank ℝ (Mt 𝕜 n))⁻¹| : ℝ) * Γ₁' s := by
  have r0 := (realDegree_pos₃ (𝕜 := 𝕜)).ne'
  refine ⟨m, fun j => zk (PolynomialGaussian τ P) (z j), fun j s => h s * l j s, fun j => integrable_zk_PG T.nm μ P (hσ.trans (hz j).le),
    fun j => hh.mul (hl j), fun s hs => integrable_zk_PG T.nm μ P (hσ.trans hs.le), fun s hs => ?_, fun F hF => ⟨fun j => ((H F hF).1 j).congr (.of_forall fun x => by simp only [zk, PolynomialGaussian, DetTwistedFunction]; ring), fun s hs => ?_, fun s hs => ?_⟩⟩
  · rw [_root_.funext (zk_hat_PG_eq T μ P (1 - s))]
    exact ((integrable_zk_PG T.nm μ _ (by simp; linarith)).comp_smul r0).const_mul _
  · simp only [integral_zk_mul_eq_Zf, (H F hF).2.1 s hs, e1, mul_assoc, ← Finset.mul_sum]
  · have e (x : Mt 𝕜 n) : zk (PolynomialGaussian τ (FF d P)) (1 - s) ((dk 𝕜 : ℝ) • x) * F (SymplecticTransfer.starGL (un x)) = (∏ a, χ a (dk 𝕜 : ℝ)) *
        (zk (PolynomialGaussian τ (FF d P)) (1 - s) ((dk 𝕜 : ℝ) • x) * (F ∘ SymplecticTransfer.starGL) (un ((dk 𝕜 : ℝ) • x))) := by
      by_cases h0 : (of x).det = 0
      · have : (dk 𝕜 : ℂ) * (1 - s - (n + 1) / 2) ≠ 0 := mul_ne_zero (by exact_mod_cast r0) fun e => by
          have := congrArg re e; simp at this; linarith
        simp [zk, det_real_smul, h0, om_apply₂, this]
      let u : 𝕜ˣ := Units.mk0 ((dk 𝕜 : ℝ) : 𝕜) (RCLike.ofReal_ne_zero.2 r0)
      have : un ((dk 𝕜 : ℝ) • x) = un x * GeneralLinearGroup.scalar _ u := Units.ext (by
        rw [val_un_of_det_ne_zero (by rw [det_real_smul]; exact mul_ne_zero (pow_ne_zero _ u.ne_zero) h0), Units.val_mul, val_un_of_det_ne_zero h0]
        ext a b
        show _ = (of x * diagonal (fun _ => u.val) : Matrix (Fin n) (Fin n) 𝕜) a b
        simp [u, RCLike.real_smul_eq_coe_mul, mul_comm])
      have k := coef_sc hF u (SymplecticTransfer.starGL (un x) * GeneralLinearGroup.scalar _ u⁻¹)
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at k
      rw [Function.comp, this, SymplecticTransfer.starGL_mul, AutomorphicRepresentationsGL.star_scalar, k]; simp only [u, Units.val_mk0]; ring
    simp only [zk_hat_PG_eq T, mul_assoc, integral_const_mul, e]
    rw [Measure.integral_comp_smul μ (fun x => zk (PolynomialGaussian τ (FF d P)) (1 - s) x * (F ∘ SymplecticTransfer.starGL) (un x)), integral_zk_mul_eq_Zf, (H F hF).2.2 s hs]
    simp only [integral_zk_mul_eq_Zf, ← Finset.mul_sum, real_smul]
    linear_combination (∫ x, gs π x ∂μ) * (|((dk 𝕜 : ℝ) ^ Module.finrank ℝ (Mt 𝕜 n))⁻¹| : ℝ) *
      (∑ j, l j s * GaussianPolynomialIntegral μ τ F (om 𝕜 (z j - (n + 1) / 2)) P) * e2 s
theorem godementJacquet_real (μ : Measure (Mt ℝ n)) [μ.IsAddHaarMeasure] (e : Fin n → ℕ) (u : Fin n → ℂ) : ∃ (ε : ℂ) (σ : ℝ), ε ≠ 0 ∧ ∀ P : PP Unit n,
    GJs σ μ (fun i => chR (e i) (u i)) (PolynomialGaussian τR P) (fun s => ∏ i, Gammaℝ (s + u i + (e i % 2 : ℕ)))
      fun s => ε * ∏ i, Gammaℝ (1 - s - u i + (e i % 2 : ℕ)) := by
  obtain ⟨σ, s1, s2⟩ := ex_σ u
  refine ⟨_, σ, mul_ne_zero (c_ne μ) (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
    inv_ne_zero (pow_ne_zero (e i % 2) (neg_ne_zero.2 I_ne_zero))), fun P => ?_⟩
  obtain ⟨m, z, l, hz, hl, H⟩ := godementJacquet_real_identity μ e u s1 s2 P
  have := godementJacquet_of_gamma_factorisation tauR μ P s1 hz hl H (differentiable_const 1) (fun s => (mul_one _).symm)
    (Γ₁' := fun s => (∏ i, ((-I) ^ (e i % 2))⁻¹) * ∏ i, Gammaℝ (1 - s - u i + (e i % 2 : ℕ))) fun s => by
      simp [dk, chR, Finset.prod_mul_distrib]
  simpa only [← mul_assoc] using this
theorem godementJacquet_complex (μ : Measure (Mt ℂ n)) [μ.IsAddHaarMeasure] (k : Fin n → ℤ) (u : Fin n → ℂ) : ∃ (ε : ℂ) (σ : ℝ), ε ≠ 0 ∧ ∀ P : PP Bool n,
    GJs σ μ (fun i => chC (k i) (u i)) (PolynomialGaussian τC P) (fun s => ∏ i, Gammaℂ (s + u i + ((k i).natAbs : ℂ) / 2))
      fun s => ε * ∏ i, Gammaℂ (1 - s - u i + ((k i).natAbs : ℂ) / 2) := by
  obtain ⟨σ, s1, s2⟩ := ex_σ u
  refine ⟨_, σ, mul_ne_zero (c_ne μ) (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => mul_ne_zero
    (inv_ne_zero (pow_ne_zero (k i).natAbs (neg_ne_zero.2 I_ne_zero))) (show (2 : ℂ) ^ (n : ℂ) ≠ 0 by simp)), fun P => ?_⟩
  obtain ⟨m, z, l, hz, hl, H⟩ := godementJacquet_complex_identity μ k u s1 s2 P
  have := godementJacquet_of_gamma_factorisation tauC μ P s1 hz hl H (h := fun s => ∏ i, π * 2 ^ (s + u i + ((k i).natAbs : ℂ) / 2 - 1))
    (Γ₁ := fun s => ∏ i, Gammaℂ (s + u i + ((k i).natAbs : ℂ) / 2))
    (Differentiable.fun_finset_prod fun i _ => (Differentiable.const_cpow (by fun_prop) (.inl two_ne_zero)).const_mul _)
    (fun s => by simp only [gammaReal_two_mul_eq_gammaComplex, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring)
    (Γ₁' := fun s => (∏ i, ((-I) ^ (k i).natAbs)⁻¹ * 2 ^ (n : ℂ)) * ∏ i, Gammaℂ (1 - s - u i + ((k i).natAbs : ℂ) / 2)) fun s => by
      rw [map_pow, ← inv_pow, ← Fin.prod_const]
      simp only [gammaReal_two_mul_eq_gammaComplex, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : (om ℂ (1 - s - (n + 1) / 2) ((dk ℂ : ℝ) : ℂ))⁻¹ * chC (k i) (u i) ((dk ℂ : ℝ) : ℂ) *
          2 ^ (1 - s - u i + ((k i).natAbs : ℂ) / 2 - 1) = 2 ^ (n : ℂ) * 2 ^ (s + u i + ((k i).natAbs : ℂ) / 2 - 1) := by
        rw [← cpow_add (n : ℂ) _ (two_ne_zero' ℂ)]
        simp only [om_apply₂, chC, dk, finrank_real_complex]
        simp [← cpow_neg, ← cpow_add _ _ (two_ne_zero' ℂ)]
        congr 1; ring
      linear_combination (((-I) ^ (k i).natAbs)⁻¹ * π * Gammaℂ (1 - s - u i + ((k i).natAbs : ℂ) / 2)) * this
  simpa only [← mul_assoc] using this
end RankinSelbergTheory.GodementJacquetArchimedean
end
end
