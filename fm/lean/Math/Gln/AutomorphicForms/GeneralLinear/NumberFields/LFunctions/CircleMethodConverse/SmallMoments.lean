import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.TailBound

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

namespace SmallMomentOperators
open Spectral EigenvectorTotality ActionOperators CuspThetaTotality TailEstimate

def automorphicClasses (r : ℕ) (E : Type) [Field E] [NumberField E] : Set (L2 r E) := {w | ∃ f, Aut f ∧ Rep w f}

theorem orthogonal_span_auts_eq_bot : (Submodule.span ℂ (automorphicClasses r E))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  refine ext_continuous fun x φ hx hc hl => ?_
  have hφ : MemLp φ 2 (vol r E) := (Lp.memLp (toLp x)).ae_eq hx.ae
  have h3 : MemLp (fn w) 2 (vol r E) := (Lp.memLp (toLp w)).ae_eq (rep w).ae
  let u : ℕ → GA r E → ℂ := fun N g => (clamp (N + 1 - ‖φ g‖) : ℝ)
  have hu : ∀ N, Continuous (u N) := fun N => by
    unfold u clamp
    fun_prop
  have hu1 : ∀ N g, ‖u N g‖ ≤ 1 := fun N g => by
    rw [Complex.norm_real, clamp, Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_right _ _)
  have hle : ∀ N g, ‖u N g * φ g‖ ≤ ‖φ g‖ := fun N g => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hu1 N g)
  have h0 : ∀ N, ∫ g, u N g * φ g * conj (fn w g) ∂vol r E = 0 := fun N => by
    have hl' : ∀ γ g, u N (global γ * g) * φ (global γ * g) = u N g * φ g := fun γ g => by simp only [u, hl]
    obtain ⟨y, hy⟩ := exists_rep (φ := fun g => u N g * φ g) (hφ.of_le ((hu N).mul hc).aestronglyMeasurable (.of_forall (hle N))) hl'
    rw [← hy.inner (rep w), inner_eq_zero_symm]
    refine mem_orthogonal_span.1 hw y ⟨_, ⟨⟨(hu N).mul hc, N + 1, fun g => ?_⟩, hl'⟩, hy⟩
    by_cases h : ‖φ g‖ ≤ N + 1
    · exact (hle N g).trans h
    · have : clamp (N + 1 - ‖φ g‖) = 0 := max_eq_left ((min_le_left _ _).trans (by linarith))
      simp only [Pi.mul_apply, u, this, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
  have hi : Integrable (fun g => φ g * conj (fn w g)) (vol r E) := hφ.integrable_mul h3.star
  have ht := tendsto_integral_of_dominated_convergence (μ := vol r E) (F := fun N g => u N g * φ g * conj (fn w g))
    (f := fun g => φ g * conj (fn w g)) (fun g => ‖φ g * conj (fn w g)‖)
    (fun N => (((hu N).mul hc).aestronglyMeasurable).mul h3.star.aestronglyMeasurable) hi.norm
    (fun N => .of_forall fun g => by
      rw [norm_mul, norm_mul (φ g)]; exact mul_le_mul_of_nonneg_right (hle N g) (norm_nonneg _))
    (.of_forall fun g => tendsto_const_nhds.congr' (by
      obtain ⟨M, hM⟩ := exists_nat_ge ‖φ g‖
      filter_upwards [eventually_ge_atTop M] with N hN
      have : (M : ℝ) ≤ N := Nat.cast_le.2 hN
      have : clamp (N + 1 - ‖φ g‖) = 1 := by rw [clamp, min_eq_right (by linarith), max_eq_right zero_le_one]
      simp [u, this]))
  simp only [h0] at ht
  rw [inner_zero_left, hx.inner (rep w)]
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem op_ext {A B : Op r E} (h : ∀ w ∈ automorphicClasses r E, A w = B w) : A = B :=
  ContinuousLinearMap.ext fun w => eq_closure h w (by
    rw [Submodule.topologicalClosure_eq_top_iff.2 orthogonal_span_auts_eq_bot]; trivial)

theorem aut_wt (j : ℝ) {f : GA r E → ℂ} (hf : Aut f) : Aut (wt j * f) :=
  ⟨boundedContinuous_wt j hf.1, fun γ g => by simp only [Pi.mul_apply, wt, detPos_mul, detPos_global, zero_add, hf.2]⟩

theorem star_weightOperator (j : ℝ) : star (wtL j : Op r E) = wtL j := star_weight

theorem moments (hN : St_norm E) {r r' : ℕ} (hr : 1 ≤ r) (hr' : 1 ≤ r') {k : GA (r + r') E → ℂ} {C ε j j' : ℝ} (hk : Good C k) (hε : 0 < ε)
    (H : ∀ f, IsParabolicAutomorphicFunction f → nP (wt j * act k (wt j' * f)) ≤ .ofReal ε * nP f) {κ : GA (r + r') E → ℝ} (hκ : Bounded.IsKernel κ)
    {y : L2 (r + r') E} (hy : y ∈ automorphicClasses (r + r') E) {D : Op (r + r') E} (hD : D = wtL j * convolutionOperatorL2 k * wtL j') :
    ∃ A, ∀ m : ℕ, ‖⟪y, ((star D * D) ^ m) (constantTermKernel r κ)⟫_ℂ‖ ≤ A * ((|C| + 1) * ε) ^ m := by
  obtain ⟨h1, h2, h3⟩ := hN r hr r' hr'
  obtain ⟨f, hf, hy⟩ := hy
  have hi := good_int hk
  have hs : star D = wtL j' * (convolutionOperatorL2 (fun x => conj (k x⁻¹)) * wtL j) := by
    rw [hD, star_mul, star_mul, star_weightOperator, star_weightOperator, star_convolutionOperatorL2 hi]
  have hm : ∫⁻ x, ‖conj (k x⁻¹)‖ₑ ∂.haar ≤ .ofReal (|C| + 1) := by
    simp only [← ofReal_norm, Complex.norm_conj]
    simp only [ofReal_norm]
    rw [lintegral_inv_eq_self (fun x => ‖k x‖ₑ)]
    exact hk.mass.trans (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self C]))
  have key : ∀ m : ℕ, ∃ F, Aut F ∧ Rep (((star D * D) ^ m) y) F ∧
      nP (constant r F) ≤ .ofReal (((|C| + 1) * ε) ^ m) * nP (constant r f) := by
    intro m
    induction m with
    | zero => exact ⟨f, hf, by simpa using hy, by simp⟩
    | succ m ih =>
      obtain ⟨F, hF, hy, hle⟩ := ih
      have a1 := aut_wt j' hF
      have a2 := aut_act hi a1
      have a3 := aut_wt j a2
      have a4 := aut_wt j a3
      have a5 := aut_act (int_flip hi) a4
      refine ⟨_, aut_wt j' a5, ?_, ?_⟩
      · rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        generalize ((star D * D) ^ m) y = z at hy
        rw [hs, hD]
        simp only [mul_apply_eq_comp]
        exact rep_weightOperator (rep_act (int_flip hi) a4.1 (rep_weightOperator (rep_weightOperator (rep_act hi a1.1 (rep_weightOperator hy _)) _) _)) _
      · have e3 := H _ (h3 F hF).1
        rw [← (h3 F hF).2.1, ← (h3 _ a1).2.2 k hi, ← (h3 _ a2).2.1] at e3
        have e4 := ((h1 _ (h3 _ a3).1).2.2.2 j).2
        rw [← (h3 _ a3).2.1] at e4
        have e5 := ((h1 _ (h3 _ a4).1).2.2.1 _ (int_flip hi)).2
        rw [← (h3 _ a4).2.2 _ (int_flip hi)] at e5
        have e6 := ((h1 _ (h3 _ a5).1).2.2.2 j').2
        rw [← (h3 _ a5).2.1] at e6
        refine e6.trans (e5.trans ((mul_le_mul' hm (e4.trans (e3.trans (mul_le_mul' le_rfl hle)))).trans (le_of_eq ?_)))
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), pow_succ']
  obtain ⟨B, hB⟩ := h2 _ hκ.2.isCompact
  obtain ⟨K, hK⟩ := hκ.1.bounded_above_of_compact_support hκ.2
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 1)
  have hfin := (h1 _ (h3 f hf).1).1
  refine ⟨K * B * (nP (constant r f)).toReal, fun m => ?_⟩
  obtain ⟨F, hF, hy, hle⟩ := key m
  have sa : star ((star D * D) ^ m) = (star D * D) ^ m := by rw [star_pow, star_mul, star_star]
  rw [← inner_star, sa, norm_inner_symm, inner_constantTermKernel hκ hy, constant_conv hκ hF.1.1, Bounded.conv]
  simp only [one_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport κ) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono (g := fun x => .ofReal K * ‖constant r F x‖ₑ) fun x => ?_).trans ?_)
  · rw [enorm_smul, ← ofReal_norm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hK x)) le_rfl
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl ((hB _ (h3 F hF).1).trans (mul_le_mul' le_rfl hle))).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK0, ENNReal.ofReal_toReal hfin.ne,
      ENNReal.ofReal_coe_nnreal]
    ring

def opB (a : ℕ → Place E → ℂ) (φ : RealMat r r E → ℂ) (R : ℝ) (ξ : ℕ → Mat r r E) (n : ℕ) (j x : ℝ) : Op r E :=
  wtL j * ((List.range n).map fun i => convolutionOperatorL2 (ker (a i) φ R (ξ i))).prod * wtL (j + x)

theorem small_moments (hk : St_ker E) (hN : St_norm E) {a : ℕ → Place E → ℂ} (ha : Bdd a) (hn : 1 ≤ n) {θ : ℝ}
    (H : ∀ i ≥ 1, ∀ j ≥ 1, i + j = r → SmallP a n θ i j) {φ : RealMat r r E → ℂ} {R : ℝ} (hφ : Bump φ) (hR : r < R)
    {i : ℕ} (h0 : 0 < i) (hi : i < r) : IsSmall n θ fun ξ x ε => ∀ j κ, Bounded.IsKernel κ → ∀ y ∈ automorphicClasses r E,
      ∃ A, ∀ m : ℕ, ‖⟪y, ((star (opB a φ R ξ n j x) * opB a φ R ξ n j x) ^ m) (constantTermKernel i κ)⟫_ℂ‖ ≤ A * ε ^ m := by
  obtain ⟨r', rfl⟩ : ∃ r', r = i + r' := ⟨r - i, by omega⟩
  obtain ⟨C, hC⟩ := hk _ (by omega) n hn φ R hφ hR
  refine small_mono (C := |C| + 1) (by positivity) (H i h0 r' (by omega) rfl φ R hφ (by exact_mod_cast hR)) fun ξ x ε hε h j κ hκ y hy => ?_
  obtain ⟨hi', k, hk, he⟩ := hC a ξ ha
  have he' : ∀ f, Bc f → ops a φ R ξ n f = act k f := fun f hf => by simpa [power] using he f hf 0 le_rfl
  refine moments hN h0 (by omega) (j := j) (j' := j + x) hk hε (fun f hf => ?_) hκ hy ?_
  · rw [← he' _ (boundedContinuous_wt _ hf.1)]; exact h j f hf
  · rw [opB]
    congr 2
    refine op_ext ?_
    rintro w ⟨f, hf, hw⟩
    refine (rep_ops (fun i => good_int (hi' i)) n _ _ hf.1 hw).ext ?_
    rw [he' f hf.1]
    exact rep_act (good_int hk) hf.1 hw

end SmallMomentOperators

open SmallMomentOperators TailEstimate CuspThetaTotality in
theorem s_rest (hk : St_ker E) (hN : St_norm E) : St_rest E := by
  intro a ha n hn θ _ r _ H φ R hφ hR
  have := small_forall (Finset.Ioo 0 r) (fun i ξ x ε ε' hε h H j κ hκ y hy => by
      obtain ⟨A, hA⟩ := H j κ hκ y hy
      have h0 : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0)
      exact ⟨A, fun m => (hA m).trans (by gcongr)⟩)
    fun i hi => small_moments hk hN ha hn H hφ hR (Finset.mem_Ioo.1 hi).1 (Finset.mem_Ioo.1 hi).2
  refine small_sqrt one_pos this fun ξ x ε hε h j w hw => ?_
  rw [Spectral.cusp, Submodule.orthogonal_orthogonal_eq_closure] at hw
  have := momentBound_holds _ (opB a φ R ξ n j x) ε _ _ hε orthogonal_span_auts_eq_bot (by
    rintro _ ⟨i, κ, h0, hi, hκ, rfl⟩ y hy
    exact h i (Finset.mem_Ioo.2 ⟨h0, hi⟩) j κ hκ y hy) w hw
  rwa [opB, mul_apply_eq_comp, mul_apply_eq_comp, ← one_mul ε] at this

end GeneralLinearForms.Arcs
