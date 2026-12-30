import Gln.GaussianModel.AllRanks.Zeta.EntireSections
import Gln.GaussianModel.AllRanks.Zeta.AdelicTestFunctions
import Gln.GaussianModel.AllRanks.Zeta.FormOfCuspForm
import Gln.GaussianModel.AllRanks.Zeta.Root

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Topology Grand.Cusp
open Filter hiding join
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical
open Grand.Edge (join block parabolic face)
open RamanujanBound.Cusp.Volume (corner)
open Grand.Column (lift cols bruhat_lift)
open Grand.Zeta (IsFrame size Form Root moment)

section
variable {E : Type} [Field E] [NumberField E] {n o : ℕ} {ι : Type} {f : GA n E → ℂ} {s : ℂ} {σ : ℝ}

theorem IsRoot.vanishes_dual [NeZero n] (r : IsRoot f s o) (two : 2 ≤ n) : Vanishes (fun g => f (dual g)) (n - s) o := fun F b g =>
  (le_order_iff (differentiable_op b r.1.dual g)).2 fun j l => by
    have := (le_order_iff (differentiable_op (bruhat_tilde b) r.1 (dual g))).1 (r.vanishes _ (bruhat_tilde b) _) j l
    simp only [op_dual two b r.1.dual, dual_dual, iteratedDeriv_comp_const_sub _ (op (tilde F) · f (dual g)), sub_sub_cancel, this, smul_zero]

variable [NeZero n]

theorem grade_of_moderate {a : GA n E → ℝ≥0∞} (left : ∀ γ g, a (global γ * g) = a g) (h : Zeta.Moderate σ a) : Grade σ a := by
  obtain ⟨r, -, B, p, b⟩ := exists_reduction E n
  obtain ⟨K, C, q, h⟩ := h
  refine ⟨K, C * B ^ K, by positivity, fun g => ?_⟩
  obtain ⟨m, l, δ, e⟩ := b g
  replace h := h (-detPos g) _ m
  have := Zeta.size_pos (r g)
  generalize size (r g) = R at h l this
  simp only [zeta_ray, e, (ray_comm _ (global δ)).left_comm, left] at h
  rw [flatten, ray, ray, neg_div, scale_neg, inv_mul_cancel_left] at h
  grw [h, l]; apply le_of_eq; ring_nf

variable (two : 2 ≤ n) (r : IsRoot f s o)
include two r

theorem IsRoot.moment_periods [Countable ι] {F F' : ι → Mat n (n + 1) E → ℂ} (a : IsHalf atBot F) (b : IsHalf atTop F') (z : Cancels F F')
    (p : (n - 1) / 2 < s.re) (q : s.re < n / 2) (i j) (l : j ≤ o) : moment (periods i F 1 f) j s = 0 := by
  cases i
  swap; · exact moment_second two r.1 r.2 a b z r.vanishes r.euler p j l
  have := moment_second two r.1.dual r.2.dual (b.dual (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot))
    (a.dual (tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop)) (z.dual a.1 b.1) (r.vanishes_dual two) r.euler_dual (by simp; linarith) j l
  rw [← mul_zero (-(-1) ^ j : ℂ), ← this, moment, moment, ← integral_neg_eq_self, ← integral_const_mul]
  congr 1; ext u
  rw [eq_neg_of_add_eq_zero_left (z f r.1 r.2 ..), periods_dual b.1 r.1]
  simp [sub_eq_add_neg, add_mul, Complex.exp_add, neg_pow (u : ℂ)]; ring

end

variable {n k o : ℕ} [HasField n] {ι : Type} {f : GA (frank n) (Fld n) → ℂ} {s : ℂ}

theorem theta_cols (Φ : Matrix (Fin n) (Fin k) 𝔸 → ℂ) : Zeta.theta Φ = thetaSum fun Y => Φ (cols n Y) := funext fun γ =>
  ((Column.rationalColumns n).toEquiv.tsum_eq _).symm.trans <| tsum_congr fun t => congrArg Φ <| by rw [← Column.rmul_cols, rationalMatrix, Column.cols_rat]; rfl

theorem theta_mat (F : Test (Fin n × Fin k) ℂ) : Zeta.theta F.mat = thetaSum (lift F) := theta_cols _

theorem theta_face (i) (F : Test (Fin n × Fin (frank n + 1)) ℂ) : Zeta.theta (Zeta.face i F.mat) = thetaSum (sect i (lift F) 1) := by
  have (Y : Mat (frank n) (frank n) (Fld n)) (v) : lift F (join Y v) = F.mat (of fun a => Fin.snoc (cols n Y a) (adelicCoordinates n v a)) := by
    refine congrArg F.mat (Matrix.ext fun i j => ?_); cases j using Fin.lastCases <;> simp [join, Column.cols_apply]
  refine (theta_cols _).trans (congrArg _ (funext fun Y => ?_))
  cases i <;> simp only [Zeta.face, sect, face, this, Units.val_one, Matrix.mul_one, map_zero]
  exacts [rfl, (integral_adelicCoordinates n _).symm]

theorem isHalf_lift {F F' : ι → Test (Fin n × Fin (frank n + 1)) ℂ} (h : Zeta.IsSeries F F') : IsHalf atBot (lift <| F ·) ∧ IsHalf atTop (lift <| F' ·) := by
  obtain ⟨N, ne, level⟩ := h.level
  obtain ⟨S, u⟩ := usual_of_level (n := n) (j := frank n + 1) ne
  suffices ∀ {l} {F : ι → Test (Fin n × Fin (frank n + 1)) ℂ}, (∀ U, (F U).level ∣ N) → Continuous (Zeta.thetas fun U => (F U).mat) →
      (∃ᶠ σ in l, Zeta.Moderate σ fun γ => ∑' U, ‖Zeta.theta (F U).mat γ‖ₑ) → IsHalf l (lift <| F ·) from
    ⟨this (level · |>.1) h.continuous.1 h.sparse, this (level · |>.2) h.continuous.2 h.dense⟩
  intro l F level c g
  refine ⟨fun U => bruhat_lift _, c.congr fun g => ?_, S.eventually_cofinite_notMem.mono fun v o k m g =>
    tsum_congr fun U => unramified_thetaSum (u _ (level U)) o k m g, g.mono fun σ m => grade_of_moderate (by simp [thetaSum_global]) (by simpa only [theta_mat] using m)⟩
  exact tsum_congr fun U => congrFun (theta_mat _) g

theorem IsRoot.exists_root (two : 2 ≤ frank n) (r : IsRoot f s o) (p : (frank n - 1) / 2 < s.re) (q : s.re < frank n / 2) :
    ∃ R : Root n s o, ∀ Ψ g, R.label Ψ (resGL n g).1 = power (-s) g * leadForm Ψ f s o g⁻¹ := by
  obtain ⟨φ, e⟩ := exists_form r.1 r.2 r.3
  have mom {F : Mat (frank n) (frank n) (Fld n) → ℂ} (b : IsBruhat F) (j) : moment (φ.period (thetaSum F)) j = iteratedDeriv j (op F · f 1) := by
    simp only [e F b.rapid, op, one_mul, zeta_eq_moment two r.1 r.2 b, (fast_period two r.1 r.2 b).iteratedDeriv_eq]
  have zero {F} (b : IsBruhat F) (g) := (le_order_iff (differentiable_op b r.1 g)).1 (r.vanishes F b g)
  refine ⟨⟨φ, fun σ => ?_, fun F j l => ?_, fun {ι} _ F F' Z Z' a b h => ?_⟩, fun Ψ g => ?_⟩
  · obtain ⟨k, B, p, b⟩ := period_le two r.1 r.2 σ
    obtain ⟨D, ne, l, C, q, u⟩ := under_lift n (frank n) k
    generalize frank n * frank n * k = K at b
    refine ⟨K + l, B * D ^ K * C, by positivity, fun F t => ?_⟩
    grw [theta_mat, e _ (bruhat_lift F).rapid, b _ (mul_ne_zero ne F.level_pos.ne') (bruhat_lift F) (u F), Test.gauge, Test.gauge, ← F.seminorm_mono (l.le_add_left K)]
    apply le_of_eq; push_cast; ring
  · rw [theta_mat, mom (bruhat_lift F), zero (bruhat_lift F) 1 j (by omega)]
  · have bal {F F' : ι → Test (Fin n × Fin (frank n + 1)) ℂ} (a : Zeta.IsSeries F F') (z : Cancels (lift <| F ·) (lift <| F' ·)) : φ.Balances s o F F' := fun i => by
      simp only [theta_face, e _ (bruhat_sect (bruhat_lift _) i 1).rapid]
      exact ⟨fun u => eq_neg_of_add_eq_zero_left (z f r.1 r.2 i 1 u), r.moment_periods two (isHalf_lift a).1 (isHalf_lift a).2 z p q i⟩
    refine (cancels two (isHalf_lift a).1 (isHalf_lift a).2 (isHalf_lift b).1 (isHalf_lift b).2 fun γ => ?_).imp (bal a) (bal b)
    simpa only [Zeta.total, Zeta.thetas, theta_mat, total, log_detNorm, Complex.ofReal_neg, Complex.real_smul] using h γ
  have b := bruhat_lift Ψ
  simp only [Root.label, Root.lead, theta_cols, Column.restrictScalarsGL_mul_cols]
  refine (congrFun (mom (bruhat_left b g) _) s).trans ?_
  simp only [op_left two b r.1, one_mul]
  rw [iteratedDeriv_fun_mul (Differentiable.contDiff (by fun_prop)).contDiffAt (differentiable_op b r.1 _).contDiff.contDiffAt, Finset.sum_range_succ',
    Finset.sum_eq_zero fun j _ => by rw [zero b _ _ (by omega), mul_zero]]
  simp [leadForm]

end Grand.Jacquet
