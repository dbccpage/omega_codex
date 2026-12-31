import Gln.GaussianModel.AllRanks.Zeros.BoundedLabels
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.LatticeIntegrals

noncomputable section

namespace Grand.Zero
open Matrix Filter Topology 𝔸 Zeta Tube Limit
open Label (HasTotal)
open RamanujanBound.Cusp (GA)
open scoped ComplexConjugate

def kernel (k : ℕ) (j : ℤ) (v : ℝ) : ℝ := (1 - stepAt j v⁻¹) ^ k - (1 - stepAt (j + 1) v⁻¹) ^ k

theorem abs_kernel_le (k j v) : |kernel k j v| ≤ 1 :=
  have p (j) : 0 ≤ 1 - stepAt j v⁻¹ := sub_nonneg.2 (stepAt_le_one ..)
  have l (j) : (1 - stepAt j v⁻¹) ^ k ≤ 1 := pow_le_one₀ (p j) (sub_le_self _ (stepAt_nonneg ..))
  abs_sub_le_of_nonneg_of_le (pow_nonneg (p _) _) (l _) (pow_nonneg (p _) _) (l _)

variable {n M o : ℕ} [HasField n] [NeZero M] (P : Type) [Setting n P] {s κ : ℂ} {ℓ : Fin 2 → ℕ} {b : ℝ} (h : 3 ≤ (Window.sym M).size) (d : Zeta.Datum n s o M ℓ)

def integrand (b : ℝ) (κ : ℂ) (j : ℤ) (Θ : GL (Fin n) 𝔸 → ℂ) (G : GL (Fin n) 𝔸) : ℂ :=
  kernel (frank n) j (absDet G) * (κ * (absDet G ^ b : ℝ) * conj (-(fdeg n : ℂ)⁻¹ * d.label d.test G) * Θ G)

def thetaAt (γ : GA (frank n) (Fld n)) (G : GL (Fin n) 𝔸) : ℂ := theta (fun X : Matrix (Fin n) (Fin (frank n)) 𝔸 => d.test.mat (G.1 * X)) γ

theorem negligible_step (j γ) : Negligible (fun i : {i // StepMeetsChart (j, i) ∧ OneLeg (n := n) (.of h i)} => (Chart.of h i.1).height)
    fun i => theta (chartTest (.of h i.1) d.test).mat γ := fun K => by
  let U (i : {i // StepMeetsChart (j, i) ∧ OneLeg (n := n) (.of h i)}) := Chart.of h i.1
  let L (i) : Jet 2 (Mat n) →L[ℂ] Jet 2 (Mat n) := ((big (U i).height ^ K : ℝ) : ℂ) • .id ℂ _
  have s := ((uniform_label U (L := L) ((Bounded.self.big.pow K).ofReal.of_le_mul (.const (ContinuousLinearMap.id ℂ (Jet 2 (Mat n))))
    fun _ => ContinuousLinearMap.opNorm_smul_le ..) d.test).sparse
    (hasHeights_box_of_live ((Prod.mk_right_injective j).comp Subtype.val_injective) (·.2.1)) (acts_frame (U := U) (·.2.2))
    (fun i X v p q => (congrArg (L i) (regular_pullTest d.admissible d.level i.2.2 _ X v p q)).trans (map_zero _)) (·.2.1.density_le (le_refl j))).summable γ
  refine ⟨_, fun i => le_of_eq_of_le ?_ (s.le_tsum i fun _ _ => norm_nonneg _)⟩
  rw [← straight, straight_push, theta_push]
  exact .trans (by rw [Complex.norm_of_nonneg (pow_pos (big_pos _) K).le]; rfl) (norm_smul ((big (U i).height ^ K : ℝ) : ℂ) _).symm

theorem decays_integrand (v : fieldLevel n ∣ M) (b κ j γ) : Label.Decays P h (integrand d b κ j (thetaAt d γ)) := by
  classical
  have := HasField.neZero n
  obtain ⟨J, bJ, eJ⟩ := exists_power n b
  have neg : Negligible (Chart.of h · |>.height) fun i => if StepMeetsChart (j, i) ∧ OneLeg (n := n) (.of h i) then theta (chartTest (.of h i) d.test).mat γ else 0 :=
    .by_cases _ ((negligible_step h d j γ).congr fun i => (ite_eq_left i.2).symm) (Negligible.zero.congr fun i => (ite_eq_right i.2).symm)
  refine ⟨_, (((Bounded.const ‖κ‖).mul (bJ.comp (Chart.of h · |>.box)).norm).mul ((bounded_farLabel d).comp (Chart.of h)).norm).mul_negligible neg.norm,
    fun i p s t G m sh => ?_⟩
  by_cases z : kernel (frank n) j (absDet G) = 0
  · simp only [integrand, z, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
  have e : ((Chart.of h i).ball (chain p)).density = (absDet G)⁻¹ := by rw [s.density_ball, sh.clean.1, sh.absDet_eq_covol]; simp [covol]
  rw [ite_eq_left ⟨⟨_, s.point_mem.1, fun o => t (s.time_eq.trans (mul_eq_zero_of_right _ o)), fun q => z (by rw [kernel, ← e]; exact sub_eq_zero.2 congr((1 - $q.symm) ^ _))⟩,
    v, _, isFixed p, s.1⟩, integrand, ← farLabel_apply d v (isFixed p) s m sh, thetaAt, ← theta_chartTest v (isFixed p) s m sh d.level, sh.absDet_eq_covol,
    ← eJ _ (of.symm ((Chart.of h i).g (chain p))) s.point_mem]
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  grw [abs_kernel_le, one_mul]
  gcongr <;> exact Jet.norm_apply_le ..

structure Steps (b : ℝ) (κ : ℂ) (𝓖 : GA (frank n) (Fld n) → ℂ) (a : ℕ → GA (frank n) (Fld n) → ℂ) : Prop where
  dvd : fieldLevel n ∣ M
  entire : d.Entire 𝓖
  hasSum (γ) : HasSum (a · γ) (𝓖 γ)
  vanishes (i) : d.Vanishes (a i)
  eq (i : ℕ) (γ) : HasTotal P h (integrand d b κ (-2 - i) (thetaAt d γ)) (a (i + 1) γ)
  lead : HasTotal P h (integrand d b κ (-2) (d.label d.test ·)) (d.lead (a 1))

theorem leftScalarRay_mem (a : ℝ) : leftScalarRay a ∈ linearGL n := resGL_ray (n := n) a ▸ restrictScalarsGL_mem n _

namespace Steps
variable {P d} {three : 3 ≤ (Window.sym M).size} [NeZero n] {𝓖 : GA (frank n) (Fld n) → ℂ} {a : ℕ → GA (frank n) (Fld n) → ℂ}

theorem telescope (h : Steps P three d b κ 𝓖 a) :
    (fun γ => (𝓖 γ - a 0 γ) - Complex.exp ((frank n + b - conj s) * Real.log (11 / 10)) • (𝓖 (ray (.log (11 / 10)) * γ) - a 0 (ray (.log (11 / 10)) * γ))) = a 1 := by
  funext γ
  have r (i) : a (i + 2) γ = Complex.exp ((frank n + b - conj s) * Real.log (11 / 10)) * a (i + 1) (ray (.log (11 / 10)) * γ) := by
    have k (v) : kernel (frank n) (-2 - (i + 1 : ℕ)) (Real.exp (.log (11 / 10)) * v) = kernel (frank n) (-2 - i) v := by
      have (j : ℤ) : stepAt j (11 / 10 * v)⁻¹ = stepAt (j + 1) v⁻¹ := by rw [← stepAt_add j 1]; congr 1; ring
      rw [Real.exp_log (by norm_num), kernel, this, this, kernel, show (-2 - (i + 1 : ℕ) + 1 : ℤ) = -2 - i by omega]
    generalize Real.log (11 / 10) = u at k
    rw [(h.eq (i + 1) γ).scale (c := Complex.exp ((b - conj s) * u)) (h.eq i (ray u * γ)) h.dvd (decays_integrand P _ d h.dvd ..) (leftScalarRay_mem u) (finiteGL_leftScalarRay u) fun G _ => ?_]
    · rw [absDet_leftScalarRay]; push_cast; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 2; ring
    have t : thetaAt d γ (leftScalarRay u * G) = thetaAt d (ray u * γ) G := by simp only [thetaAt, theta_ray_mul, (leftScalarRay_comm u G).eq, Units.val_mul, Matrix.mul_assoc]
    rw [integrand, integrand, t, d.label_ray_mul, map_mul absDet, absDet_leftScalarRay, k, Real.mul_rpow (Real.exp_pos u).le (absDet_pos G).le, ← Real.exp_mul, mul_comm u]
    simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, sub_eq_add_neg, add_mul, neg_mul, Complex.exp_add]
    push_cast
    ring
  have := ((hasSum_nat_add_iff' 2).2 (h.hasSum γ)).unique ((((hasSum_nat_add_iff' 1).2 (h.hasSum _)).mul_left _).congr_fun r)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  rw [smul_eq_mul]
  linear_combination this

theorem res_sub (h : Steps P three d b κ 𝓖 a) : d.res (fun γ => 𝓖 γ - a 0 γ) = d.res 𝓖 := by
  rw [Root.res_sub h.entire (h.vanishes 0).entire, (h.vanishes 0).res_eq, sub_zero]

theorem res_eq_zero (h : Steps P three d 0 κ 𝓖 a) (l : s.re < frank n / 2) : d.res 𝓖 = 0 := by
  refine h.res_sub ▸ Root.res_eq_zero_of_dilate (h.entire.sub (h.vanishes 0).entire) (fun e => ?_) (h.telescope ▸ h.vanishes 1)
  have := congrArg (‖·‖) e
  simp only [Complex.norm_exp, Real.exp_eq_exp, Complex.re_mul_ofReal] at this
  have := mul_right_cancel₀ (by norm_num) this
  simp at this
  linarith

theorem res_ne_zero (h : Steps P three d (2 * s.re - frank n) κ 𝓖 a) (k : κ ≠ 0) {G} (m : G ∈ linearGL n) (w : d.label d.test G ≠ 0) : d.res 𝓖 ≠ 0 := by
  have t := h.telescope
  rw [show frank n + (2 * s.re - frank n : ℝ) - conj s = s by push_cast; rw [Complex.re_eq_add_conj]; ring] at t
  have := Root.lead_of_dilate (h.entire.sub (h.vanishes 0).entire) (a := .log (11 / 10)) (by norm_num) (t ▸ h.vanishes 1)
  rw [t, h.res_sub] at this
  refine right_ne_zero_of_smul (this ▸ h.lead.ne_zero (c := κ * -(fdeg n : ℂ)⁻¹) h.dvd (fun G _ => ?_) (mul_mem (leftScalarRay_mem (.log (25 / 26 * (11 / 10) ^ 2 / absDet G))) m) ?_)
  · have := absDet_pos G
    have : 0 ≤ kernel (frank n) (-2) (absDet G) :=
      sub_nonneg.2 (pow_le_pow_left₀ (sub_nonneg.2 (stepAt_le_one ..)) (sub_le_sub_left (stepAt_mono (by positivity) (by omega)) 1) _)
    refine ⟨kernel (frank n) (-2) (absDet G) * absDet G ^ (2 * s.re - frank n) * Complex.normSq (d.label d.test G), mul_nonneg (by positivity) (Complex.normSq_nonneg _), ?_⟩
    simp only [integrand, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, map_mul, map_neg, map_inv₀, map_natCast]
    ring
  have p := absDet_pos G
  rw [integrand, map_mul absDet, absDet_leftScalarRay, Real.exp_log (by positivity), div_mul_cancel₀ _ p.ne', kernel, stepAt_eq_zero (by norm_num), stepAt_eq_one (by norm_num), d.label_ray_mul]
  exact mul_ne_zero (by simp [NeZero.ne (frank n)]) (mul_ne_zero (mul_ne_zero (mul_ne_zero k (Complex.ofReal_ne_zero.2 (by positivity)))
    (by simp [w, (fieldDegree_pos n).ne'])) (by simpa))

end Grand.Zero.Steps
