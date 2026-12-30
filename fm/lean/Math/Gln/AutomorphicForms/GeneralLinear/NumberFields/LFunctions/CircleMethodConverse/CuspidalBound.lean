import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.SupremumToL2Bound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.AdelicHeights

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

namespace CuspThetaTotality
open Spectral EigenvectorTotality ActionOperators
variable {𝒜 : Set (Place E → Fin r → ℂ)}

theorem good_int {C : ℝ} {k : GA r E → ℂ} (h : Good C k) : Integrable k .haar :=
  ⟨h.continuous.aestronglyMeasurable, h.mass.trans_lt ENNReal.ofReal_lt_top⟩

theorem good_mass {C : ℝ} {k : GA r E → ℂ} (h : Good C k) : ∫ x, ‖k x‖ ∂.haar ≤ |C| := by
  rw [integral_norm_eq_lintegral_enorm h.continuous.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) (h.mass.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))

theorem rep_ops {a : ℕ → Place E → ℂ} {φ : RealMat r r E → ℂ} {R : ℂ} {ξ : ℕ → Mat r r E}
    (hk : ∀ i, Integrable (ker (a i) φ R (ξ i)) .haar) (n : ℕ) : ∀ (f : GA r E → ℂ) (w : L2 r E), Bc f → Rep w f →
    Rep (((List.range n).map fun i => convolutionOperatorL2 (ker (a i) φ R (ξ i))).prod w) (ops a φ R ξ n f) := by
  induction n with
  | zero => intro f w _ hw; simpa [ops] using hw
  | succ n ih =>
    intro f w hf hw
    rw [List.range_succ, List.map_append, List.prod_append]
    simpa [ops] using ih _ _ (isBoundedContinuous_act (hk n) hf) (rep_act (hk n) hf hw)

theorem rep_weightOperator {f : GA r E → ℂ} {w : L2 r E} (hw : Rep w f) (j : ℝ) : Rep (wtL j w) (wt j * f) := hw.weight _

theorem norm_wt (j : ℝ) (g : GA r E) : ‖wt j g‖ ≤ 1 := by
  change ‖((max (1 - |detPos g - j|) 0 : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [abs_nonneg (detPos g - j)]) zero_le_one

theorem wt_ne {j : ℝ} {g : GA r E} (h : wt j g ≠ 0) : |detPos g - j| < 1 := tent_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 h)

theorem continuous_wt (j : ℝ) : Continuous (wt j : GA r E → ℂ) :=
  Complex.continuous_ofReal.comp ((tentFunction₈ 1).continuous.comp (continuous_detPos.sub continuous_const))

theorem mul_compatibility {u f : GA r E → ℂ} (hu : Continuous u) (h1 : ∀ g, ‖u g‖ ≤ 1) (hf : Bc f) : Bc (u * f) := by
  obtain ⟨hc, C, hC⟩ := hf
  refine ⟨hu.mul hc, C, fun g => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h1 g)).trans (hC g)

theorem boundedContinuous_wt (j : ℝ) {f : GA r E → ℂ} (hf : Bc f) : Bc (wt j * f) := mul_compatibility (continuous_wt j) (norm_wt j) hf

theorem norm_weightOperator_le (j : ℝ) (w : L2 r E) : ‖wtL j w‖ ≤ ‖w‖ := by
  have := norm_le_of_rep (rep_weightOperator (rep w) j) (rep w) zero_le_one fun g => by
    rw [Pi.mul_apply, norm_mul]; exact mul_le_mul_of_nonneg_right (norm_wt j g) (norm_nonneg _)
  rwa [one_mul] at this

theorem small_sqrt {θ : ℝ} {P Q : (ℕ → Mat r r E) → ℝ → ℝ → Prop} {C : ℝ} (hC : 0 < C) (hP : IsSmall n θ P)
    (h : ∀ ξ x ε, 0 < ε → P ξ x ε → Q ξ x √(C * ε)) : IsSmall n θ Q := by
  obtain ⟨B, hB⟩ := hP
  refine ⟨B / 2, fun σ hσ => ?_⟩
  obtain ⟨D, hD, hP⟩ := hB (2 * σ) (by linarith)
  refine ⟨√(C * D), by positivity, fun ξ x => ?_⟩
  have hQ : 0 < hts ξ n := zero_lt_one.trans_le (one_le_heights ξ n)
  convert h ξ x _ (by positivity) (hP ξ x) using 1
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have e1 : hts ξ n ^ (θ * (2 * σ) + B) = hts ξ n ^ (θ * σ + B / 2) * hts ξ n ^ (θ * σ + B / 2) := by
    rw [← Real.rpow_add hQ]; congr 1; ring
  have e2 : Real.exp (-(2 * σ) * |x|) = Real.exp (-σ * |x|) * Real.exp (-σ * |x|) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : √(C * D) * √(C * D) = C * D := Real.mul_self_sqrt (by positivity)
  rw [e1, e2]
  linear_combination -(hts ξ n ^ (θ * σ + B / 2) * Real.exp (-σ * |x|)) ^ 2 * e3

theorem map_closure {S : Set (L2 r E)} {N : Submodule ℂ (L2 r E)} (hN : IsClosed (N : Set (L2 r E))) (A : Op r E)
    (h : ∀ w ∈ S, A w ∈ N) : ∀ w ∈ (Submodule.span ℂ S).topologicalClosure, A w ∈ N :=
  Submodule.topologicalClosure_minimal (t := N.comap (A : L2 r E →ₗ[ℂ] L2 r E)) _ (Submodule.span_le.2 h) (hN.preimage A.continuous)

theorem eq_closure {S : Set (L2 r E)} {A B : Op r E} (h : ∀ w ∈ S, A w = B w) :
    ∀ w ∈ (Submodule.span ℂ S).topologicalClosure, A w = B w := fun w hw => by
  have := map_closure (N := ⊥) isClosed_singleton (A - B) (fun w hw => by
    rw [Submodule.mem_bot]; exact sub_eq_zero.2 (h w hw)) w hw
  exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 this)

theorem small_prods (hk : St_ker E) (hc : St_class E) {a : ℕ → Place E → ℂ} (ha : Bdd a) (hn : 1 ≤ n) (hr : 1 ≤ r) {θ : ℝ}
    (h𝒜 : Twists 𝒜) (H : CuspBound a n θ r 𝒜) : SmallOn a n θ r (Submodule.span ℂ (prodsIn Continuous 𝒜)).topologicalClosure := by
  intro φ R hφ hR
  obtain ⟨C, hC⟩ := hk r hr n hn φ R hφ hR
  let b : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ fun t => (b t : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hbs : HasCompactSupport fun t => (b t : ℂ) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hb1 : ∀ t, ‖(b t : ℂ)‖ ≤ 1 := fun t => by rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]; exact b.le_one
  refine small_sqrt (C := |C| + 1) (by positivity) (H φ R _ hφ hR hb hbs) fun ξ x ε hε h j w hw => ?_
  obtain ⟨hi, k, hk, he⟩ := hC a ξ ha
  have he' : ∀ f, Bc f → ops a φ R ξ n f = act k f := fun f hf => by simpa [power] using he f hf 0 le_rfl
  have hd := continuous_detPos (n := r) (E := E)
  let kx : GA r E → ℂ := fun y => b (detPos y - x) * k y
  have h1 : Continuous kx := (hb.continuous.comp (hd.sub continuous_const)).mul hk.continuous
  have h2 : HasCompactSupport kx := by
    obtain ⟨Ω, hΩ, h⟩ := hk.compact (x + 3)
    refine HasCompactSupport.intro hΩ fun y hy => ?_
    by_contra hne
    refine hy (h y (right_ne_zero_of_mul hne) ?_)
    have : detPos y - x ∈ Function.support b := Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul hne)
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at this
    have := (abs_lt.1 this).2
    change _ < (3 : ℝ) at this
    linarith
  have hkx : Integrable kx .haar := h1.integrable_of_hasCompactSupport h2
  have hcore := core hc h𝒜 h1 h2 (C := |C| + 1) (ε := ε) (by
      obtain ⟨m, hm, h⟩ := hk.level
      refine ⟨m, hm, fun κ hκ y => ?_⟩
      simp only [kx, detPos_mul, detPos_principal hκ, (h κ hκ y).1, (h κ hκ y).2, zero_add, add_zero, and_self])
    (by positivity) hε (by
      refine (integral_mono hkx.norm (good_int hk).norm fun y => ?_).trans ((good_mass hk).trans (by linarith))
      simp only [kx, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb1 _))
    fun α hα f hf hle g => by
      have := h α hα f hf hle g
      rw [he' (fun y => b (detPos y - detPos g - x) * f y)
        (mul_compatibility (hb.continuous.comp ((hd.sub continuous_const).sub continuous_const)) (fun _ => hb1 _) (InClass.bc hf))] at this
      convert this using 2
      simp only [act, kx, detPos_mul, add_sub_cancel_left]
      congr 1; ext y; ring
  have e := eq_closure (A := wtL j * ((List.range n).map fun i => convolutionOperatorL2 (ker (a i) φ R (ξ i))).prod * wtL (j + x))
    (B := wtL j * convolutionOperatorL2 kx * wtL (j + x)) (S := prodsIn Continuous 𝒜) (by
      rintro y ⟨η, α, f, hη, hs, -, hf, hy⟩
      have hF : Bc fun g => η (detPos g) * f g := by
        obtain ⟨hfc, A, hA⟩ := InClass.bc hf
        obtain ⟨D, hD⟩ := Continuous.bounded_above_of_compact_support hη hs
        refine ⟨(Continuous.comp hη hd).mul hfc, D * A, fun g => ?_⟩
        rw [norm_mul]; exact mul_le_mul (hD _) (hA _) (norm_nonneg _) ((norm_nonneg _).trans (hD 0))
      have r1 := rep_weightOperator (rep_ops (fun i => good_int (hi i)) n _ _ (boundedContinuous_wt (j + x) hF) (rep_weightOperator hy _)) j
      have r2 := rep_weightOperator (rep_act hkx (boundedContinuous_wt (j + x) hF) (rep_weightOperator hy _)) j
      refine r1.ext (r2.congr fun g => ?_)
      rw [he' _ (boundedContinuous_wt (j + x) hF), Pi.mul_apply, Pi.mul_apply]
      by_cases h0 : wt j g = 0
      · simp [h0]
      congr 1
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [kx, Pi.mul_apply]
      by_cases h3 : wt (j + x) (g * y) = 0
      · simp [h3]
      have h4 := abs_lt.1 (wt_ne h0)
      have h5 := abs_lt.1 (wt_ne h3)
      rw [detPos_mul] at h5
      rw [b.one_of_mem_closedBall, Complex.ofReal_one, one_mul]
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      change _ ≤ (2 : ℝ)
      rw [abs_le]; constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]) w hw
  have hm := map_closure (Submodule.isClosed_topologicalClosure (Submodule.span ℂ (prodsIn Continuous 𝒜))) (wtL (j + x)) (by
    rintro y ⟨η, α, f, hη, hs, hα, hf, hy⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨fun t => tentFunction₈ 1 (t - (j + x)) * η t, α, f, ?_, hs.mul_left, hα, hf,
      (rep_weightOperator hy _).congr fun g => (mul_assoc _ _ _).symm⟩)
    fun_prop) w hw
  refine (congrArg norm e).trans_le ((norm_weightOperator_le j _).trans ((hcore _ hm).trans ?_))
  exact mul_le_mul_of_nonneg_left (norm_weightOperator_le _ _) (Real.sqrt_nonneg _)

theorem smallOn_mono {a : ℕ → Place E → ℂ} {θ : ℝ} {M N : Submodule ℂ (L2 r E)} (h : M ≤ N) (H : SmallOn a n θ r N) :
    SmallOn a n θ r M := fun φ R hφ hR => by
  obtain ⟨B, hB⟩ := H φ R hφ hR
  refine ⟨B, fun σ hσ => ?_⟩
  obtain ⟨C, hC, H⟩ := hB σ hσ
  exact ⟨C, hC, fun ξ x j w hw => H ξ x j w (h hw)⟩

end CuspThetaTotality

open CuspThetaTotality in
theorem s_cusp (hk : St_ker E) (hc : St_class E) : St_cusp E := fun a ha n hn θ _ r hr H => by
  refine smallOn_mono ((s_total r hr).trans (Submodule.topologicalClosure_mono (Submodule.span_mono ?_)))
    (small_prods hk hc ha hn hr (fun _ _ _ _ => Set.mem_univ _) H)
  rintro w ⟨η, α, f, h1, h2, h3, h4⟩
  exact ⟨η, α, f, h1, h2, trivial, h3, h4⟩

end GeneralLinearForms.Arcs
