import Gln.GaussianModel.AllRanks.Zeta.ThetaSeries

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Grand.Zeta

open 𝔸 MeasureTheory Matrix Filter Topology Function
open GaussianFoundations.Ideles (arch)
open RamanujanBound.Cusp (GA global)
open Grand.Cusp (detNorm detNorm_pos)
open Grand.Column (adelicColumnGL)
open scoped ENNReal

variable {n k o : ℕ} [HasField n] {s : ℂ} {ι X B B' : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup B'] [NormedSpace ℂ B']

structure IsSeries (F F' : ι → Test (Fin n × Fin k) B) : Prop extends Converges (fun U => (F U).mat) fun U => (F' U).mat where
  level : ∃ N ≠ 0, ∀ U, (F U).level ∣ N ∧ (F' U).level ∣ N
  continuous : Continuous (thetas fun U => (F U).mat) ∧ Continuous (thetas fun U => (F' U).mat)

open Classical in
theorem IsSeries.of_le [NeZero k] [CompleteSpace B] {F F' : ι → Test (Fin n × Fin k) B} (l : ∃ N ≠ 0, ∀ U, (F U).level ∣ N ∧ (F' U).level ∣ N)
    (a : ∃ᶠ K : ℕ in atTop, ∃ c : ι → ℝ, Summable c ∧ ∀ U γ, IsTidy γ →
      ∀ R, (∀ i j, ‖arch (γ⁻¹.1 i j)‖ ≤ R) → ‖theta (F U).mat γ‖ ≤ c U * R ^ K)
    (b : ∃ᶠ K : ℕ in atTop, ∃ c : ι → ℝ, Summable c ∧ ∀ U γ, IsTidy γ →
      ∀ R, (∀ i j, ‖arch (γ.1 i j)‖ ≤ R) → ‖theta (F' U).mat γ‖ ≤ c U * (R ^ K / detNorm γ ^ frank n)) : IsSeries F F' where
  level := l
  sparse := isSparse_of_le <| a.mono fun _ ⟨c, s, h⟩ => ⟨∑' U, c U, fun γ m R r => tsum_enorm_le (s.hasSum.mul_right _) (h · γ m R r)⟩
  dense := isDense_of_le (frank n) <| b.mono fun _ ⟨c, s, h⟩ => ⟨∑' U, c U, fun γ m R r => by
    rw [mul_div_assoc]; exact tsum_enorm_le (s.hasSum.mul_right _) (h · γ m R r)⟩
  continuous := by
    obtain ⟨K, c, s, h⟩ := a.exists
    obtain ⟨K', c', s', h'⟩ := b.exists
    exact ⟨continuous_thetas s (b := (size ·⁻¹ ^ K)) (by fun_prop) fun U γ m => h U γ m _ (le_size _),
      continuous_thetas s' (b := fun γ => size γ ^ K' / detNorm γ ^ frank n) (.div (by fun_prop) (by fun_prop) fun γ => (pow_pos (detNorm_pos γ) _).ne')
        fun U γ m => h' U γ m _ (le_size _)⟩

def total (F F' : ι → Test (Fin n × Fin k) B) (γ : GA k (Fld n)) : B := thetas (fun U => (F U).mat) γ + thetas (fun U => (F' U).mat) γ

theorem IsSeries.map [NeZero k] [CompleteSpace B] {F F' : ι → Test (Fin n × Fin k) B} (h : IsSeries F F') (L : B →L[ℂ] B') :
    IsSeries (fun U => (F U).map (L.restrictScalars ℝ)) fun U => (F' U).map (L.restrictScalars ℝ) where
  sparse := (h.sparse.const_mul _).mono (tsum_map_le L F)
  dense := (h.dense.const_mul _).mono (tsum_map_le L F')
  level := h.level.imp fun _ l => ⟨l.1, fun U => ⟨(Test.level_map_dvd ..).trans (l.2 U).1, (Test.level_map_dvd ..).trans (l.2 U).2⟩⟩
  continuous := ⟨(L.continuous.comp h.continuous.1).congr (congrFun (thetas_map L h.sparse.slow).symm), (L.continuous.comp h.continuous.2).congr (congrFun (thetas_map L h.dense.slow).symm)⟩

theorem IsSeries.total_map [NeZero k] [CompleteSpace B] {F F' : ι → Test (Fin n × Fin k) B} (h : IsSeries F F') (L : B →L[ℂ] B') (γ) :
    total (fun U => (F U).map (L.restrictScalars ℝ)) (fun U => (F' U).map (L.restrictScalars ℝ)) γ = L (total F F' γ) :=
  congr($(thetas_map L h.sparse.slow) γ + $(thetas_map L h.dense.slow) γ).trans (map_add ..).symm

def Form.Balances (f : Form (frank n) (Fld n)) (s : ℂ) (o : ℕ) (F F' : ι → Test (Fin n × Fin (frank n + 1)) ℂ) : Prop := ∀ i,
  (∀ u, ∑' U, f.period (theta (face i (F U).mat)) u = -∑' U, f.period (theta (face i (F' U).mat)) u) ∧
    ∀ j ≤ o, moment (fun u => ∑' U, f.period (theta (face i (F U).mat)) u) j s = 0

structure Root (n : ℕ) [HasField n] (s : ℂ) (o : ℕ) extends Form (frank n) (Fld n) where
  period_le (σ : ℝ) : ∃ k, ∃ C ≥ 0, ∀ (F : Test (Fin n × Fin (frank n)) ℂ) u, ‖toForm.period (theta F.mat) u‖ ≤ C * F.gauge k * Real.exp (σ * u)
  moment_eq (F : Test (Fin n × Fin (frank n)) ℂ) : ∀ j ≤ o, moment (toForm.period (theta F.mat)) j s = 0
  balances {ι : Type} [Countable ι] {F F' Z Z' : ι → Test (Fin n × Fin (frank n + 1)) ℂ} : IsSeries F F' → IsSeries Z Z' →
    (∀ γ, total F F' γ = Real.log (detNorm γ) • total Z Z' γ) → toForm.Balances s o F F' ∧ toForm.Balances s o Z Z'

namespace Root

variable (f : Root n s o) {𝓕 𝓖 : GA (frank n) (Fld n) → B}

def res (𝓕 : GA (frank n) (Fld n) → B) : B := moment (f.period 𝓕) o s

def lead (𝓕 : GA (frank n) (Fld n) → B) : B := moment (f.period 𝓕) (o + 1) s

structure Vanishes (𝓕 : GA (frank n) (Fld n) → B) : Prop where
  entire : f.Entire 𝓕
  moment_eq : ∀ j ≤ o, moment (f.period 𝓕) j s = 0

def label (Ψ : Test (Fin n × Fin (frank n)) ℂ) (g : Matrix (Fin n) (Fin n) 𝔸) : ℂ := f.lead (theta fun X => Ψ.mat (g * X))

theorem res_log (𝓕 : GA (frank n) (Fld n) → B) : f.res (fun γ => Real.log (detNorm γ) • 𝓕 γ) = f.lead 𝓕 := by rw [res, f.period_log, moment_mul, lead]
theorem res_smul (c : ℂ) (𝓕 : GA (frank n) (Fld n) → B) : f.res (fun γ => c • 𝓕 γ) = c • f.res 𝓕 := by rw [res, f.period_smul, moment_smul, res]
theorem res_neg (𝓕 : GA (frank n) (Fld n) → B) : f.res (fun γ => -𝓕 γ) = -f.res 𝓕 := by simpa using f.res_smul (-1) 𝓕

theorem label_mul_ratGL (Ψ g) {δ : GL (Fin n) ℚ} (m : δ ∈ linearIn n ℚ) : f.label Ψ (g * (ratGL δ).1) = f.label Ψ g := by
  simp only [label, Matrix.mul_assoc]; exact congrArg _ (theta_ratGL_mul (fun X : Matrix (Fin n) (Fin (frank n)) 𝔸 => Ψ.mat (g * X)) m)

variable {f}

theorem res_add (h : f.Entire 𝓕) (k : f.Entire 𝓖) : f.res (fun γ => 𝓕 γ + 𝓖 γ) = f.res 𝓕 + f.res 𝓖 := by simp only [res, h.1.period_add k.1, h.2.moment_add k.2]
theorem res_sub (h : f.Entire 𝓕) (k : f.Entire 𝓖) : f.res (fun γ => 𝓕 γ - 𝓖 γ) = f.res 𝓕 - f.res 𝓖 := by simp only [res, h.1.period_sub k.1, h.2.moment_sub k.2]

theorem res_map [CompleteSpace B] [CompleteSpace B'] (h : f.Entire 𝓕) (L : B →L[ℂ] B') : f.res (fun γ => L (𝓕 γ)) = L (f.res 𝓕) := by
  simp only [res, h.1.period_map, h.2.moment_map]

theorem lead_map [CompleteSpace B] [CompleteSpace B'] (h : f.Entire 𝓕) (L : B →L[ℂ] B') : f.lead (fun γ => L (𝓕 γ)) = L (f.lead 𝓕) := by
  simp only [lead, h.1.period_map, h.2.moment_map]

namespace Vanishes

theorem res_eq (h : f.Vanishes 𝓕) : f.res 𝓕 = 0 := h.2 o le_rfl

theorem add (h : f.Vanishes 𝓕) (k : f.Vanishes 𝓖) : f.Vanishes fun γ => 𝓕 γ + 𝓖 γ :=
  ⟨h.1.add k.1, fun j l => by rw [h.1.1.period_add k.1.1, h.1.2.moment_add k.1.2, h.2 j l, k.2 j l, add_zero]⟩

theorem smul (h : f.Vanishes 𝓕) (c : ℂ) : f.Vanishes fun γ => c • 𝓕 γ := ⟨h.1.smul c, fun j l => by rw [f.period_smul, moment_smul, h.2 j l, smul_zero]⟩

theorem lead_ray (h : f.Vanishes 𝓕) (a : ℝ) : f.lead (fun γ => 𝓕 (ray a * γ)) = Complex.exp (-(s * a)) • f.lead 𝓕 := by
  rw [lead, f.period_ray, h.1.2.moment_shift, Finset.sum_range_succ, Finset.sum_eq_zero fun j l => by rw [h.2 j (Finset.mem_range_succ_iff.1 l), smul_zero]]
  simp [lead]

end Vanishes

theorem res_eq_zero_of_dilate (h : f.Entire 𝓕) {c : ℂ} {a : ℝ} (ne : c ≠ Complex.exp (s * a)) (z : f.Vanishes fun γ => 𝓕 γ - c • 𝓕 (ray a * γ)) : f.res 𝓕 = 0 :=
  h.2.moment_eq_zero ne (by simpa only [h.1.period_sub ((h.dilate a).1.smul c), f.period_smul, f.period_ray] using z.2) o le_rfl

theorem lead_of_dilate (h : f.Entire 𝓕) {a : ℝ} (ne : a ≠ 0) (z : f.Vanishes fun γ => 𝓕 γ - Complex.exp (s * a) • 𝓕 (ray a * γ)) :
    f.lead (fun γ => 𝓕 γ - Complex.exp (s * a) • 𝓕 (ray a * γ)) = ((o + 1) * a : ℂ) • f.res 𝓕 := by
  have := z.2
  simp only [lead, h.1.period_sub ((h.dilate a).1.smul _), f.period_smul, f.period_ray] at this ⊢
  exact h.2.moment_difference ne this

variable (f) [CompleteSpace B]

theorem hasPeriod_theta (F : Test (Fin n × Fin (frank n)) B) : f.HasPeriod (theta F.mat) := f.hasPeriod_of_slow (measurable_theta F) (slow_theta F)

variable (B) in
theorem exists_period_le (σ : ℝ) : ∃ k, ∃ C ≥ 0, ∀ (F : Test (Fin n × Fin (frank n)) B) u, ‖f.period (theta F.mat) u‖ ≤ C * F.gauge k * Real.exp (σ * u) := by
  obtain ⟨k, C, p, h⟩ := f.period_le σ
  refine ⟨k, C, p, fun F u => NormedSpace.norm_le_dual_bound ℂ _ (by have := F.gauge_nonneg k; positivity) fun L => ?_⟩
  rw [← congrFun ((f.hasPeriod_theta F).period_map L), ← theta_map]
  refine (h (F.map (L.restrictScalars ℝ)) u).trans ?_
  grw [Test.gauge_map_le, L.norm_restrictScalars]; apply le_of_eq; ring

variable (B) in
theorem exists_weight_le (j : ℕ) (z : ℂ) : ∃ k, ∃ C ≥ 0, ∀ (F : Test (Fin n × Fin (frank n)) B) (u : ℝ),
    ‖((u : ℂ) ^ j * Complex.exp (z * u)) • f.period (theta F.mat) u‖ ≤ C * F.gauge k * Real.exp (-|u|) := by
  obtain ⟨k, C, p, a⟩ := f.exists_period_le B (-z.re - j - 1)
  obtain ⟨l, D, q, b⟩ := f.exists_period_le B (-z.re + j + 1)
  refine ⟨max k l, max C D, by positivity, fun F u => ?_⟩
  have w : ‖(u : ℂ) ^ j * Complex.exp (z * u)‖ ≤ Real.exp (j * |u| + z.re * u) := by
    rw [Real.exp_add, Real.exp_nat_mul]
    refine norm_mul_le_of_le ?_ (by simp [Complex.norm_exp])
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; gcongr; linarith [Real.add_one_le_exp |u|]
  have := F.gauge_nonneg k; have := F.gauge_nonneg l
  obtain e | e := abs_choice u
  · grw [norm_smul, w, a, ← F.gauge_mono (le_max_left k l), ← le_max_left C D, mul_left_comm, ← Real.exp_add, e]; apply le_of_eq; congr 2; ring
  · grw [norm_smul, w, b, ← F.gauge_mono (le_max_right k l), ← le_max_right C D, mul_left_comm, ← Real.exp_add, e]; apply le_of_eq; congr 2; ring

theorem vanishes_theta (F : Test (Fin n × Fin (frank n)) B) : f.Vanishes (theta F.mat) := by
  have fast := fast_of_le (f.measurable_period (measurable_theta F)).aestronglyMeasurable fun σ => have ⟨_, _, _, h⟩ := f.exists_period_le B σ; ⟨_, h F⟩
  refine ⟨⟨f.hasPeriod_theta F, fast⟩, fun j l => SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun L => ?_⟩
  rw [← fast.moment_map, ← (f.hasPeriod_theta F).period_map, ← theta_map]
  exact f.moment_eq (F.map (L.restrictScalars ℝ)) j l

variable (B) in
theorem exists_lead_le : ∃ k, ∃ C ≥ 0, ∀ F : Test (Fin n × Fin (frank n)) B, ‖f.lead (theta F.mat)‖ ≤ C * F.gauge k :=
  have ⟨k, C, p, h⟩ := f.exists_weight_le B (o + 1) s
  ⟨k, C * ∫ u : ℝ, Real.exp (-|u|), by positivity, fun F => (norm_integral_le_of_norm_le (integrable_exp_neg_abs.const_mul _) (.of_forall (h F))).trans_eq <| by
    rw [integral_const_mul, mul_right_comm]⟩

def leading : Test (Fin n × Fin (frank n)) B →ₗ[ℂ] B where
  toFun F := f.lead (theta F.mat)
  map_add' F G := by
    rw [show theta (F + G).mat = fun γ => theta F.mat γ + theta G.mat γ from funext fun γ => (summable_theta F γ).of_norm.tsum_add (summable_theta G γ).of_norm]
    simp only [lead, (f.hasPeriod_theta F).period_add (f.hasPeriod_theta G), (f.vanishes_theta F).1.2.moment_add (f.vanishes_theta G).1.2]
  map_smul' c F := by
    rw [show theta (c • F).mat = fun γ => c • theta F.mat γ from funext fun γ => tsum_const_smul'' c]
    simp only [lead, f.period_smul, moment_smul, RingHom.id_apply]

theorem mat_slide_one (Ψ : Test (Fin n × Fin (frank n)) ℂ) (g : GL (Fin n) 𝔸) :
    (fun Y : Matrix (Fin n) (Fin (frank n)) 𝔸 => Ψ.mat (g.1 * Y)) = (Ψ.slide g 1).mat := by ext; simp

theorem label_ray_mul (Ψ) (a : ℝ) (g : GL (Fin n) 𝔸) : f.label Ψ (leftScalarRay a * g).1 = Complex.exp (-(s * a)) * f.label Ψ g := by
  rw [label, label, mat_slide_one Ψ g, ← smul_eq_mul (Complex.exp _), ← (f.vanishes_theta _).lead_ray, ← mat_slide_one]
  simp only [theta_ray_mul, (leftScalarRay_comm a g).eq, Units.val_mul, Matrix.mul_assoc]

end Grand.Zeta.Root
