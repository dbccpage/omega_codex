import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AlgebraicAnalyticLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BandIntegrals

variable {X : Type} [MeasurableSpace X]

def nu (μ : Measure X) : Measure (ℤ × X) := Measure.sum fun n : ℤ => μ.map (Prod.mk n)

theorem nu_sum (μ : Measure X) (G : ℤ × X → ℂ) (h1 : ∀ n, Integrable (fun x => G (n, x)) μ)
    (h2 : Summable fun n => ∫ x, ‖G (n, x)‖ ∂μ) :
    Integrable G (nu μ) ∧ HasSum (fun n => ∫ x, G (n, x) ∂μ) (∫ p, G p ∂nu μ) := by
  have e := fun n : ℤ => (measurableEmbedding_prodMk_left (β := X) n)
  have i : Integrable G (nu μ) := integrable_sum_measure (fun n => ((e n).integrable_map_iff).2 (h1 n))
    (by simpa only [(e _).integral_map] using h2)
  refine ⟨i, ?_⟩
  have := hasSum_integral_measure i
  simp only [(e _).integral_map] at this
  exact this

theorem pt (ρ w M L : ℝ) (hρ : 0 < ρ) (hw : 0 < w) (n : ℤ) (h : |L - n * w| ≤ M) :
    ρ ^ n ≤ Real.exp (-w) ^ n.natAbs * (Real.exp ((|Real.log ρ / w| + 1) * M) *
      (Real.exp ((Real.log ρ / w + 1) * L) + Real.exp ((Real.log ρ / w - 1) * L))) := by
  set t := Real.log ρ / w with ht
  have h1 : ρ ^ n = Real.exp (t * (n * w)) := by
    have : t * (n * w) = Real.log ρ * n := by rw [ht]; field_simp
    rw [this, ← Real.rpow_intCast, Real.rpow_def_of_pos hρ]
  have h2 : Real.exp (-w) ^ n.natAbs = Real.exp (-(|(n : ℝ)| * w)) := by
    rw [← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs]; congr 1; ring
  have key : ∀ s : ℝ, |s| ≤ |t| + 1 → s * (n * w - L) ≤ (|t| + 1) * M := by
    intro s hs
    calc s * (n * w - L) ≤ |s * (n * w - L)| := le_abs_self _
      _ = |s| * |L - n * w| := by rw [abs_mul, abs_sub_comm]
      _ ≤ (|t| + 1) * M := mul_le_mul hs h (abs_nonneg _) (by positivity)
  rw [h1, h2, mul_add, mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  rcases le_total 0 (n : ℝ) with hn | hn
  · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
    have := key (t + 1) ((abs_add_le _ _).trans (by simp))
    rw [abs_of_nonneg hn]; linarith
  · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
    have := key (t - 1) ((abs_sub _ _).trans (by simp))
    rw [abs_of_nonpos hn]; linarith

theorem sum_geo (w : ℝ) (hw : 0 < w) : Summable fun n : ℤ => Real.exp (-w) ^ n.natAbs := by
  have : Summable fun n : ℕ => Real.exp (-w) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; linarith)
  exact Summable.of_nat_of_neg (by simpa using this) (by simpa using this)

def D (l : X → ℝ) (F : X → ℂ) (w ρ M : ℝ) (n : ℤ) (x : X) : ℝ :=
  Set.indicator {x | |l x - n * w| ≤ M} (fun x => ρ ^ n * ‖F x‖) x

variable (μ : Measure X) (l : X → ℝ) (F : X → ℂ) (w ρ M : ℝ)

theorem D_nonneg (hρ : 0 < ρ) (n : ℤ) (x : X) : 0 ≤ D l F w ρ M n x :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

theorem F_int (hF : ∀ σ : ℝ, Integrable (fun x => F x * exp (σ * l x)) μ) : Integrable F μ := by
  simpa using hF 0

theorem D_int (hl : Measurable l) (hF : ∀ σ : ℝ, Integrable (fun x => F x * exp (σ * l x)) μ) (n : ℤ) :
    Integrable (D l F w ρ M n) μ := by
  refine Integrable.indicator ((F_int μ l F hF).norm.const_mul _) ?_
  exact measurableSet_le (by fun_prop) measurable_const

theorem D_sum (hl : Measurable l) (hw : 0 < w) (hρ : 0 < ρ)
    (hF : ∀ σ : ℝ, Integrable (fun x => F x * exp (σ * l x)) μ) :
    Summable fun n : ℤ => ∫ x, D l F w ρ M n x ∂μ := by
  set t := Real.log ρ / w
  set B : X → ℝ := fun x => Real.exp ((|t| + 1) * M) * (‖F x * exp ((t + 1 : ℝ) * l x)‖ + ‖F x * exp ((t - 1 : ℝ) * l x)‖)
  have iB : Integrable B μ := ((hF _).norm.add (hF _).norm).const_mul _
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (D_nonneg l F w ρ M hρ n)) (fun n => ?_)
    ((sum_geo w hw).mul_right (∫ x, B x ∂μ))
  rw [← integral_const_mul]
  refine integral_mono (D_int μ l F w ρ M hl hF n) (iB.const_mul _) fun x => ?_
  have nn : 0 ≤ Real.exp (-w) ^ n.natAbs * B x := by positivity
  simp only [D, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with h
  · have := mul_le_mul_of_nonneg_right (pt ρ w M (l x) hρ hw n h) (norm_nonneg (F x))
    refine this.trans (le_of_eq ?_)
    simp only [B, norm_mul, ← ofReal_mul, Complex.norm_exp, ofReal_re]
    ring
  · exact nn

theorem dom (hl : Measurable l) (hw : 0 < w) (hρ : 0 < ρ)
    (hF : ∀ σ : ℝ, Integrable (fun x => F x * exp (σ * l x)) μ) (K : ℝ) (G : ℤ × X → ℂ)
    (h1 : ∀ n, AEStronglyMeasurable (fun x => G (n, x)) μ) (h2 : ∀ n x, ‖G (n, x)‖ ≤ K * D l F w ρ M n x) :
    Integrable G (nu μ) ∧ HasSum (fun n => ∫ x, G (n, x) ∂μ) (∫ p, G p ∂nu μ) := by
  have i : ∀ n, Integrable (fun x => G (n, x)) μ := fun n =>
    ((D_int μ l F w ρ M hl hF n).const_mul K).mono' (h1 n) (Eventually.of_forall (h2 n))
  refine nu_sum μ G i (Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    ((D_sum μ l F w ρ M hl hw hρ hF).mul_left K))
  rw [← integral_const_mul]
  exact integral_mono (i n).norm ((D_int μ l F w ρ M hl hF n).const_mul K) (h2 n)

end GeneralLinearForms.Proofs₂.BandIntegrals
