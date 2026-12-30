import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.CentralConvolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
set_option autoImplicit false
open Matrix MeasureTheory Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ConvolutionApproximation
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

def frobeniusDistSqOne₂ (x : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (x i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j)

theorem frobeniusDistSq_eq_trace₂ (x : Matrix (Fin N) (Fin N) ℂ) :
    frobeniusDistSqOne₂ x = (Matrix.trace ((x - 1)ᴴ * (x - 1))).re := by
  simp only [frobeniusDistSqOne₂, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.sub_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.normSq_apply]
  ring

theorem frobeniusDistSq_unitaryConj (k : Matrix (Fin N) (Fin N) ℂ) (hk : k ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (x : Matrix (Fin N) (Fin N) ℂ) : frobeniusDistSqOne₂ (k * x * star k) = frobeniusDistSqOne₂ x := by
  have h1 : star k * k = 1 := Unitary.star_mul_self_of_mem hk
  have h2 : k * star k = 1 := Unitary.mul_star_self_of_mem hk
  rw [frobeniusDistSq_eq_trace₂, frobeniusDistSq_eq_trace₂]
  congr 1
  have e : k * x * star k - 1 = k * (x - 1) * star k := by
    rw [mul_sub, sub_mul, mul_one, h2]
  rw [e]
  generalize x - 1 = y
  rw [← star_eq_conjTranspose, ← star_eq_conjTranspose, star_mul, star_mul, star_star]
  rw [show k * (star y * star k) * (k * y * star k) = k * (star y * (star k * k) * y) * star k by
      simp only [mul_assoc],
    h1, mul_one, Matrix.trace_mul_cycle, h1, one_mul]

theorem contDiff_frobeniusDistSq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (frobeniusDistSqOne₂ (N := N)) := by
  unfold frobeniusDistSqOne₂
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : Matrix (Fin N) (Fin N) ℂ => x i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j) :=
    (contDiff_apply_apply ℝ ℂ i j).sub contDiff_const
  simp only [Complex.normSq_eq_norm_sq]
  exact h.norm_sq ℝ

theorem entry_le (x : Matrix (Fin N) (Fin N) ℂ) (r : ℝ) (hr : 0 ≤ r) (h : frobeniusDistSqOne₂ x ≤ r ^ 2) :
    ‖x - 1‖ ≤ r := by
  rw [Matrix.norm_le_iff hr]
  intro i j
  have h1 : Complex.normSq (x i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j) ≤ frobeniusDistSqOne₂ x :=
    le_trans (Finset.single_le_sum (f := fun b => Complex.normSq (x i b - (1 : Matrix (Fin N) (Fin N) ℂ) i b))
        (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun a => ∑ b, Complex.normSq (x a b - (1 : Matrix (Fin N) (Fin N) ℂ) a b))
        (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
  rw [Complex.normSq_eq_norm_sq] at h1
  have := (sq_le_sq₀ (norm_nonneg _) hr).1 (h1.trans h)
  simpa using this

theorem frobeniusDistSq_one : frobeniusDistSqOne₂ (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [frobeniusDistSqOne₂]

theorem isOpen_gl : IsOpen {x : Matrix (Fin N) (Fin N) ℂ | IsUnit x.det} := by
  simp only [isUnit_iff_ne_zero]
  exact isOpen_ne_fun (continuous_id.matrix_det) continuous_const

def bump (c : ℝ) (x : Matrix (Fin N) (Fin N) ℂ) : ℝ := Real.smoothTransition (1 - c * frobeniusDistSqOne₂ x)

theorem bump_smooth (c : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump (N := N) c) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_frobeniusDistSq))

theorem bump_supp (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 0 ≤ r) (hcr : 1 ≤ c * r ^ 2)
    (x : Matrix (Fin N) (Fin N) ℂ) (hx : bump c x ≠ 0) : ‖x - 1‖ ≤ r := by
  refine entry_le x r hr (le_of_not_gt fun h => hx ?_)
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith

theorem bump_tsupp (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 0 ≤ r) (hcr : 1 ≤ c * r ^ 2) :
    tsupport (bump (N := N) c) ⊆ Metric.closedBall 1 r := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact bump_supp c hc r hr hcr x hx

theorem bump_cpt (c : ℝ) (hc : 0 < c) : HasCompactSupport (bump (N := N) c) := by
  obtain ⟨r, hr, hcr⟩ : ∃ r : ℝ, 0 ≤ r ∧ 1 ≤ c * r ^ 2 :=
    ⟨Real.sqrt (1 / c), Real.sqrt_nonneg _, by rw [Real.sq_sqrt (by positivity), mul_one_div, div_self hc.ne']⟩
  have hk : IsCompact (Metric.closedBall (1 : Matrix (Fin N) (Fin N) ℂ) r) :=
    isCompact_closedBall (α := Fin N → Fin N → ℂ) _ _
  exact hk.of_isClosed_subset (isClosed_tsupport _) (bump_tsupp c hc r hr hcr)

def mass (N : ℕ) (c : ℝ) : ℝ := ∫ x : Fin N → Fin N → ℂ, bump c (Matrix.of x)

theorem bump_cont (c : ℝ) : Continuous (fun x : Fin N → Fin N → ℂ => bump c (Matrix.of x)) :=
  (bump_smooth c).continuous

theorem mass_pos (c : ℝ) (hc : 0 < c) : 0 < mass N c := by
  have : (volume : Measure (Fin N → ℂ)).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : Fin N => (volume : Measure ℂ))
  have : (volume : Measure (Fin N → Fin N → ℂ)).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : Fin N => (volume : Measure (Fin N → ℂ)))
  refine (bump_cont c).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := fun i j => (1 : Matrix (Fin N) (Fin N) ℂ) i j)
    ?_ ?_ ?_
  · exact bump_cpt c hc
  · exact fun x => Real.smoothTransition.nonneg _
  · show Real.smoothTransition (1 - c * frobeniusDistSqOne₂ (1 : Matrix (Fin N) (Fin N) ℂ)) ≠ 0
    simp [frobeniusDistSq_one]

def phi (c : ℝ) (x : Matrix (Fin N) (Fin N) ℂ) : ℂ := ((bump c x / mass N c : ℝ) : ℂ)

theorem phi_tsupp (c : ℝ) : tsupport (phi (N := N) c) ⊆ tsupport (bump (N := N) c) := by
  refine closure_mono fun x hx h => hx ?_
  simp [phi, h]

theorem rightConvolution_close (c : ℝ) (hc : 0 < c) (hgl : tsupport (bump (N := N) c) ⊆ {x | IsUnit x.det})
    (v : Matrix (Fin N) (Fin N) ℂ → ℂ) (hv : ContinuousOn v {g | IsUnit g.det})
    (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g.det) (ε : ℝ)
    (hε : ∀ x, bump c x ≠ 0 → ‖v (g * x) - v g‖ ≤ ε) : ‖ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction (phi c) v g - v g‖ ≤ ε := by
  let F : (Fin N → Fin N → ℂ) → ℂ := fun x => phi c (Matrix.of x)
  have hFc : Continuous F := Complex.continuous_ofReal.comp ((bump_cont c).div_const _)
  have hFs : HasCompactSupport F := (bump_cpt c hc).of_isClosed_subset (isClosed_tsupport _) (phi_tsupp c)
  let G : Matrix (Fin N) (Fin N) ℂ → ℂ := fun x => phi c x * v (g * x)
  have hGt : tsupport G ⊆ tsupport (bump (N := N) c) :=
    (tsupport_mul_subset_left).trans (phi_tsupp c)
  have hGc : Continuous G := by
    refine continuous_of_tsupport fun x hx => ?_
    have hx' : IsUnit (g * x).det := by
      rw [Matrix.det_mul]; exact hg.mul (hgl (hGt hx))
    exact (show ContinuousAt (phi (N := N) c) x from hFc.continuousAt).mul (ContinuousAt.comp (g := v) (f := fun y : Matrix (Fin N) (Fin N) ℂ => g * y)
      (hv.continuousAt (isOpen_gl.mem_nhds hx')) (continuous_const.matrix_mul continuous_id).continuousAt)
  have hGi : Integrable (fun x : Fin N → Fin N → ℂ => G (Matrix.of x)) :=
    Continuous.integrable_of_hasCompactSupport (X := Fin N → Fin N → ℂ) (f := fun x : Fin N → Fin N → ℂ => G (Matrix.of x))
      hGc ((bump_cpt c hc).of_isClosed_subset (isClosed_tsupport _) hGt)
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport hFs
  have h1 : ∫ x, F x = 1 := by
    show ∫ x : Fin N → Fin N → ℂ, ((bump c (Matrix.of x) / mass N c : ℝ) : ℂ) = 1
    rw [integral_complex_ofReal, integral_div]
    show ((mass N c / mass N c : ℝ) : ℂ) = 1
    rw [div_self (mass_pos c hc).ne', Complex.ofReal_one]
  have key : ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction (phi c) v g - v g = ∫ x, (G (Matrix.of x) - F x * v g) := by
    rw [integral_sub hGi (hFi.mul_const _), integral_mul_const, h1, one_mul]
    rfl
  rw [key]
  refine (norm_integral_le_of_norm_le (hFi.norm.mul_const ε) (ae_of_all _ fun x => ?_)).trans ?_
  · show ‖F x * v (g * Matrix.of x) - F x * v g‖ ≤ ‖F x‖ * ε
    rw [← mul_sub, norm_mul]
    by_cases hb : bump c (Matrix.of x) = 0
    · simp [F, phi, hb]
    · exact mul_le_mul_of_nonneg_left (hε _ hb) (norm_nonneg _)
  · rw [integral_mul_const]
    have h2 : ∫ x, ‖F x‖ = 1 := by
      have : ∀ x, ‖F x‖ = bump c (Matrix.of x) / mass N c := fun x => by
        show ‖((bump c (Matrix.of x) / mass N c : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real]
        exact Real.norm_of_nonneg (div_nonneg (Real.smoothTransition.nonneg _) (mass_pos c hc).le)
      simp_rw [this]
      rw [integral_div]
      exact div_self (mass_pos c hc).ne'
    rw [h2, one_mul]

end ArtinGaloisProofs.ConvolutionApproximation

open ArtinGaloisProofs.ConvolutionApproximation in
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
theorem ArtinGalois.EllipticWhittakerLocal.centralApproximateIdentityClaim_holds : ArtinGalois.EllipticWhittakerLocal.CentralApproximateIdentityClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.CentralApproximateIdentityClaim ArtinGalois.EllipticWhittakerLocal.UnitaryCentralApproximateIdentity
  intro N _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_gl (N := N)) 1 (by simp)
  let c : ℕ → ℝ := fun n => (2 / r) ^ 2 * ((n : ℝ) + 1)
  have hc : ∀ n, 0 < c n := fun n => by positivity
  have hgl : ∀ n, tsupport (bump (N := N) (c n)) ⊆ {x | IsUnit x.det} := fun n => by
    refine (bump_tsupp (c n) (hc n) (r / 2) (by positivity) ?_).trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hball)
    have : c n * (r / 2) ^ 2 = (n : ℝ) + 1 := by simp only [c]; field_simp
    rw [this]
    simp
  refine ⟨fun n => phi (c n), fun n => ⟨⟨?_, ?_, (phi_tsupp _).trans (hgl n)⟩, ?_⟩, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp ((bump_smooth _).div_const _)
  · exact (bump_cpt _ (hc n)).of_isClosed_subset (isClosed_tsupport _) (phi_tsupp _)
  · intro k hk x
    simp [phi, bump, frobeniusDistSq_unitaryConj k hk x]
  intro v hv g hg
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcv : ContinuousAt (fun y => v (g * y)) (1 : Matrix (Fin N) (Fin N) ℂ) :=
    ContinuousAt.comp (g := v) (f := fun y => g * y)
      (hv.continuousAt (isOpen_gl.mem_nhds (by simpa using hg))) (continuous_const.matrix_mul continuous_id).continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hcv (ε / 2) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ((2 / r) ^ 2 * (δ / 2) ^ 2))
  refine ⟨m, fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine (rightConvolution_close (c n) (hc n) (hgl n) v hv g hg (ε / 2) fun x hx => ?_).trans_lt (by linarith)
  have h0 : 1 ≤ c n * (δ / 2) ^ 2 := by
    have h3 : (m : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity)] at hm
    simp only [c]
    nlinarith [mul_pos (pow_pos (div_pos two_pos hr) 2) (pow_pos (half_pos hδ) 2)]
  have h1 := bump_supp (c n) (hc n) (δ / 2) (by positivity) h0 x hx
  have h2 := hd (x := x) (by rw [dist_eq_norm]; linarith)
  rw [dist_eq_norm, mul_one] at h2
  exact h2.le
