import Gln.GaussianModel.FiniteCovers.GenericPrime.Strips.UnitStrip
import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.Main
import Gln.GaussianModel.FiniteCovers.IsolatedValues.MarkedCombs

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules Set Real Filter Topology Isolation Probes
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Cost.Target P) {ε ℓ : ℝ}

theorem _root_.GaussianFoundations.Flag.HasFiniteBoundedLaw.norm_le {b} {A : L.SubspaceFlag} (h : A.HasFiniteBoundedLaw b) : ‖A‖ ≤ b := by
  refine sqrt_le_iff.2 ⟨h.nonneg, (MeasureTheory.integral_mono_ae A.integrable_sq (MeasureTheory.integrable_const (b ^ 2))
    (Eventually.mono h.lawSupportedInIcc fun x m => sq_le_sq' m.1 m.2)).trans (by simp)⟩

theorem exists_accuracy (e : 0 < ε) (l : ℓ ∈ Ioc 0 (1 / 2)) (b : ℝ) : ∃ δ ∈ Ioc 0 (1 / 2), δ ≤ ε ∧ δ ≤ ℓ ∧ b ≤ δ⁻¹ :=
  (Eventually.and (Ioc_mem_nhdsGT one_half_pos) (.and (nhdsWithin_le_nhds (ge_mem_nhds e))
    (.and (nhdsWithin_le_nhds (ge_mem_nhds l.1)) (tendsto_inv_nhdsGT_zero.eventually_ge_atTop b)))).exists

theorem isTest_mono {w h x ε' τ} (t : P.IsTest w h x ℓ ε τ) (p : 0 ≤ h) (l : ε ≤ ε') : P.IsTest w h x ℓ ε' τ :=
  t.imp fun _ ⟨near, cheap⟩ => ⟨near.trans l, fun t => ⟨(cheap t).1, (cheap t).2.trans (mul_le_mul_of_nonneg_left (by linarith)
    (MeasureTheory.integral_nonneg fun z => mul_nonneg (exp_pos _).le (indicator_nonneg (fun _ _ => p) z)))⟩⟩

structure Twists (S : Finset Nat.Primes) (b : ℕ) (σ ε : ℝ) (U : Set Z) (𝓕 : Z → ℕ → L.SubspaceFlag) (u : Z) (A : Z → L.SubspaceFlag) : Prop where
  stepwise : Stepwise A
  tidy (z) : Tidy P b σ ε (A z)
  zero : ∀ z ∉ U, A z = 0
  fitted : ∀ z ∈ U, Fitted P S b ε (side T (z ∈ T.H) * u) (A z) fun q => bar b (𝓕 z q)

theorem exists_marks (l : ℓ ∈ Ioc 0 (1 / 2)) (b : ℕ) (e : 0 < ε) {Q : ℝ} (hQ : 1 ≤ Q) : ∃ ε' > 0, ∀ R ≥ 1, ∃ R', ∀ ξ S (𝓕 : Z → ℕ → L.SubspaceFlag) x, Wide ξ S →
    Twistable T ξ R ε' (fun z => 𝓕 (z * Z.real x)) → ∀ h > 0, h * exp (x + ℓ) ≤ Q → ∀ w : ℕ, h * ℓ < w → ∀ ρ ≥ (0 : ℝ),
      ∃ A, Twists T S b Q ε (Z.pos ⁻¹' Ioo x (x + ℓ)) (fun z q => ρ • 𝓕 z q) (Z.real (x + ℓ + log h)) A ∧ NearBoundedHeightFlag R' ε (P.onStrip w h x ℓ A) := by
  obtain ⟨δ, d, de, dl, db⟩ := exists_accuracy e l b
  obtain ⟨C, thick⟩ := P.thick_twisted (w₁ := T.B.w) (lt_of_lt_of_le four_pos T.le_w)
  have := d.1
  obtain ⟨ε', e', unit⟩ := exists_unit T l b (ε := min (δ ^ C) (ε / Q)) (by positivity)
  refine ⟨ε', e', fun R r => ?_⟩
  obtain ⟨R', r', unit⟩ := unit R r
  refine ⟨R' * δ⁻¹ ^ C * Q, fun ξ S 𝓕 x wide tw h p big w lt ρ hρ => ?_⟩
  obtain ⟨A, step, tidy, zero, fit, Y, near, cheap⟩ := unit ξ S _ wide tw ρ hρ
  have ex : Z.exp (Z.real (x + ℓ + log h)) ≤ Q := by rwa [Flow.exp, Z.pos_real, exp_add, exp_log p, mul_comm]
  refine ⟨fun z => trFlag P (Z.real (x + ℓ + log h)) (A (z * Z.real (-x))), ⟨(step.mul_right _).comp _, fun z => ((tidy _).tr _).mono (by linarith)
    ((mul_le_mul ex (min_le_right ..) (by positivity) (by positivity)).trans_eq (by field_simp)), fun z n => ?_, fun z m => ?_⟩, ?_⟩
  · rw [zero _ (by simp only [Z.pos_mul, Z.pos_real]; grind), trFlag_zero]
  · have := ((fit (z * Z.real (-x)) (by simp only [Z.pos_mul, Z.pos_real]; grind)).tr (Z.real (x + ℓ + log h))).mono
      ((min_le_right ..).trans (div_le_self e.le hQ))
    rwa [mul_mem_cancel_right (real_mem T _), mul_assoc z, ← Z.real_add, neg_add_cancel, Z.real_zero, mul_one] at this
  obtain ⟨Y, near, cheap⟩ := thick δ d ℓ ⟨dl, l.2⟩ R' r' A ⟨step, fun z => (tidy z).sloped⟩ (fun z => (tidy z).hasFiniteBoundedLaw_rounded.norm_le.trans db)
    ⟨Y, near.trans (min_le_left ..), cheap⟩ x h p w lt _ fun z => trFlag_apply (tidy _).hasFiniteBoundedLaw_rounded (tidy _).rat
  refine ⟨Y, near.trans de, fun t => ⟨(cheap t).1, (cheap t).2.trans ?_⟩⟩
  rw [mul_assoc]; gcongr; exact le_trans (by gcongr; linarith [l.1]) big

theorem exists_twists_isTest (l : ℓ ∈ Ioc 0 (1 / 2)) (b : ℕ) (e : 0 < ε) {w : ℕ} (n : 0 < w) : ∃ ε' > 0, ∀ R ≥ 1, ∀ᶠ h in 𝓝[>] 0, ∀ ξ S (𝓕 : Z → ℕ → L.SubspaceFlag) x, Wide ξ S →
    Twistable T ξ R ε' (fun z => 𝓕 (z⁻¹ * Z.real (x + ℓ))) → ∀ ρ ≥ (0 : ℝ),
      ∃ A, Twists T S b 1 ε (Z.pos ⁻¹' Ioo x (x + ℓ)) (fun z q => ρ • 𝓕 z q) (Z.real (log h)) A ∧ P.IsTest w h x ℓ ε fun z => onFibre P w (A z) := by
  obtain ⟨δ, d, de, dl, db⟩ := exists_accuracy e l b
  obtain ⟨C, test⟩ := P.isTest_twisted (w₁ := T.B.w) (lt_of_lt_of_le four_pos T.le_w)
  have := d.1
  obtain ⟨ε', e', unit⟩ := exists_unit T l b (ε := min (δ ^ C) ε) (by positivity)
  refine ⟨ε', e', fun R r => ?_⟩
  obtain ⟨R', r', unit⟩ := unit R r
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ), nhdsWithin_le_nhds
    (ContinuousAt.eventually_lt (f := (R' * δ⁻¹ ^ C * ·)) (g := fun _ => (w : ℝ)) (by fun_prop) continuousAt_const (by simpa))]
    with h ⟨p, one⟩ (lt : _ < _) ξ S 𝓕 x wide tw ρ hρ
  obtain ⟨A, step, tidy, zero, fit, Y, near, cheap⟩ := unit ξ S _ wide tw ρ hρ
  have ex : Z.exp (Z.real (log h)) ≤ 1 := by rwa [Flow.exp, Z.pos_real, exp_log p]
  refine ⟨fun z => trFlag P (Z.real (log h)) (A (z⁻¹ * Z.real (x + ℓ))), ⟨(step.mul_right _).inv.comp _, fun z => ((tidy _).tr _).mono (by linarith)
    ((mul_le_of_le_one_left (by positivity) ex).trans (min_le_right ..)), fun z n => ?_, fun z m => ?_⟩, ?_⟩
  · rw [zero _ (by simp only [Z.pos_mul, Z.pos_real, Z.pos_inv]; grind), trFlag_zero]
  · have := ((fit (z⁻¹ * Z.real (x + ℓ)) (by simp only [Z.pos_mul, Z.pos_real, Z.pos_inv]; grind)).tr (Z.real (log h))).mono (min_le_right ..)
    rwa [mul_mem_cancel_right (real_mem T _), inv_mem_iff, ← Z.real_comm _ (_ * _)⁻¹, _root_.mul_inv_rev, mul_inv_cancel_left, inv_inv] at this
  refine isTest_mono (test δ d ℓ ⟨dl, l.2⟩ R' r' A ⟨step, fun z => (tidy z).sloped⟩ (fun z => (tidy z).hasFiniteBoundedLaw_rounded.norm_le.trans db)
    ⟨Y, near.trans (min_le_left ..), cheap⟩ x h p w lt.le _ fun z t => ?_) p.le de
  rw [onFibre_apply ((tidy _).tr _).hasFiniteBoundedLaw_rounded, trFlag_apply (tidy _).hasFiniteBoundedLaw_rounded (tidy _).rat]

end FiniteCoverTheory.Generic
