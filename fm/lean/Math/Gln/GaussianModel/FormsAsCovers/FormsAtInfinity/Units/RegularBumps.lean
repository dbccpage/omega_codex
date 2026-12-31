import Mathlib
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Defs

noncomputable section

namespace FormsAsCovers.Infinity

open MeasureTheory Set Filter Topology Real
open scoped ContDiff FourierTransform RealInnerProductSpace

namespace Bump

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {φ ψ : V → ℝ}

theorem continuous (h : Bump φ) : Continuous φ := h.smooth.continuous

protected theorem zero : Bump fun _ : V => (0 : ℝ) := ⟨contDiff_const, .zero⟩

protected theorem add (h : Bump φ) (k : Bump ψ) : Bump fun v => φ v + ψ v := ⟨h.1.add k.1, h.2.add k.2⟩

protected theorem mul (h : Bump φ) (k : ContDiff ℝ ∞ ψ) : Bump fun v => ψ v * φ v := ⟨k.mul h.1, h.2.mul_left⟩

theorem const_mul (h : Bump φ) (c : ℝ) : Bump fun v => c * φ v := h.mul contDiff_const

protected theorem sub (h : Bump φ) (k : Bump ψ) : Bump fun v => φ v - ψ v := ⟨h.1.sub k.1, h.2.sub k.2⟩

theorem shift (h : Bump φ) (a : V) : Bump fun v => φ (v + a) := ⟨h.1.comp (by fun_prop), h.2.comp_homeomorph (.addRight a)⟩

theorem comp (h : Bump φ) (e : W ≃L[ℝ] V) : Bump fun v => φ (e v) := ⟨h.1.comp e.contDiff, h.2.comp_homeomorph e.toHomeomorph⟩

theorem exists_radius (h : Bump φ) : ∃ R > 0, ∀ v, φ v ≠ 0 → ‖v‖ ≤ R :=
  have ⟨R, a, b⟩ := h.2.exists_pos_le_norm
  ⟨R, a, fun v n => (not_le.1 (mt (b v) n)).le⟩

theorem exists_deriv_le (h : Bump φ) (k : ℕ) : ∃ C, ∀ v, ‖iteratedFDeriv ℝ k φ v‖ ≤ C :=
  (h.2.iteratedFDeriv k).exists_bound_of_continuous (h.1.continuous_iteratedFDeriv (mod_cast le_top))

theorem deriv_comp_le (h : Bump φ) {k : ℕ} {C K : ℝ} (b : ∀ v, ‖iteratedFDeriv ℝ k φ v‖ ≤ C) (L : W →L[ℝ] V) (l : ‖L‖ ≤ K) (v) :
    ‖iteratedFDeriv ℝ k (fun v => φ (L v)) v‖ ≤ C * K ^ k := by
  have := L.iteratedFDeriv_comp_right h.1 v (i := k) (mod_cast le_top)
  rw [Function.comp_def] at this
  rw [this]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Fin.prod_const]
  exact mul_le_mul (b _) (by gcongr) (by positivity) ((norm_nonneg _).trans (b 0))

end Bump

namespace Unit

section Euclid

open scoped ComplexOrder Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def Rapid (m : E → ℝ) : Prop := ∀ N : ℕ, ∃ C, ∀ ξ, (1 + ‖ξ‖) ^ N * m ξ ≤ C

theorem exists_positive_bump : ∃ κ : E → ℝ, Bump κ ∧ (∀ ξ, 0 ≤ 𝓕 (fun v => (κ v : ℂ)) ξ) ∧
    ∃ b > (0 : ℝ), ∀ᶠ ξ in 𝓝 0, (b : ℂ) ≤ 𝓕 (fun v => (κ v : ℂ)) ξ := by
  let B : ContDiffBump (0 : E) := default
  let ψ := B.normed volume
  have int : Integrable fun v => (ψ v : ℂ) := B.integrable_normed.ofReal
  have re (ξ) : ((𝓕 (fun v => (ψ v : ℂ)) ξ).re : ℂ) = 𝓕 (fun v => (ψ v : ℂ)) ξ := by
    rw [← Complex.conj_eq_iff_re, Real.fourier_eq', ← integral_conj, ← integral_neg_eq_self]
    congr 1; ext v
    simp [ψ, B.normed_neg, ← Complex.exp_conj, map_ofNat]
  have eq (ξ) : 𝓕 (fun v => (((ψ ⋆ ψ : E → ℝ) v : ℝ) : ℂ)) ξ = ((𝓕 (fun v => (ψ v : ℂ)) ξ).re ^ 2 : ℝ) := by
    rw [Complex.ofReal_pow, re, sq, ← Real.fourier_mul_convolution_eq int int]
    refine congrArg (fun f : E → ℂ => 𝓕 f ξ) (funext fun v => ?_)
    simp [convolution, ← integral_complex_ofReal]
  refine ⟨ψ ⋆ ψ, ⟨B.hasCompactSupport_normed.contDiff_convolution_left _ B.contDiff_normed B.integrable_normed.locallyIntegrable,
    B.hasCompactSupport_normed.convolution _ B.hasCompactSupport_normed⟩, fun ξ => by rw [eq]; exact Complex.zero_le_real.2 (sq_nonneg _), 1 / 2, by norm_num, ?_⟩
  simp only [eq, Complex.real_le_real]
  have c : Continuous (𝓕 fun v => (ψ v : ℂ)) := VectorFourier.fourierIntegral_continuous continuous_fourierChar continuous_inner int
  refine (((Complex.continuous_re.comp c).pow 2).tendsto 0).eventually_const_le ?_
  norm_num [Real.fourier_eq, integral_complex_ofReal, ψ, B.integral_normed]

set_option maxHeartbeats 800000 in
theorem Rapid.exists_bump {m : E → ℝ} (h : Rapid m) (z : ∀ ξ, 0 ≤ m ξ) : ∃ β : E → ℝ, Bump β ∧ ∀ ξ, (m ξ : ℂ) ≤ 𝓕 (fun v => (β v : ℂ)) ξ := by
  obtain ⟨κ, hκ, pos, b, hb, ev⟩ := exists_positive_bump (E := E)
  obtain ⟨c, hc, ev⟩ := Metric.eventually_nhds_iff.1 ev
  choose C hC using h
  let a (j : ℕ) := sSup (m '' {ξ | (j : ℝ) ≤ ‖ξ‖})
  have a0 (j) : 0 ≤ a j := Real.sSup_nonneg (forall_mem_image.2 fun ξ _ => z ξ)
  have a1 (j : ℕ) (N) : a j ≤ C N / (j + 1) ^ N := Real.sSup_le (forall_mem_image.2 fun ξ (l : (j : ℝ) ≤ ‖ξ‖) => by
    rw [le_div_iff₀' (by positivity)]; refine le_trans ?_ (hC N ξ); have := z ξ; gcongr ?_ ^ _ * _; linarith)
    (div_nonneg ((z 0).trans (by simpa using hC N 0)) (by positivity))
  let s (j : ℕ) : ℝ := (j + 1) / c
  have s0 (j) : 0 < s j := by positivity
  have sum (k : ℕ) : Summable fun j => a j * s j ^ k := by
    refine .of_nonneg_of_le (fun j => mul_nonneg (a0 j) (by positivity)) (fun j => ?_)
      (((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).mul_left (C (k + 2) / c ^ k))
    refine (mul_le_mul_of_nonneg_right (a1 j (k + 2)) (by positivity)).trans_eq ?_
    simp only [s, div_pow]; push_cast; field_simp; ring
  let d := Module.finrank ℝ E
  let f (j : ℕ) (v : E) := (a j * s j ^ d / b) • κ (s j • v)
  have f0 (j) : 0 ≤ a j * s j ^ d / b := by have := a0 j; positivity
  have sm (j) : ContDiff ℝ ∞ fun v : E => κ (s j • v) := hκ.1.comp (by fun_prop)
  choose D hD using hκ.exists_deriv_le
  obtain ⟨R, -, hR⟩ := hκ.exists_radius
  refine ⟨fun v => ∑' j, f j v, ⟨?_, ?_⟩, fun ξ => ?_⟩
  · refine contDiff_tsum (v := fun k j => a j * s j ^ (d + k) * (D k / b)) (fun j => (sm j).const_smul _) (fun k _ => (sum _).mul_right _) fun k j v _ => ?_
    rw [iteratedFDeriv_const_smul_apply' ((sm j).contDiffAt.of_le (mod_cast le_top)), norm_smul, Real.norm_of_nonneg (f0 j)]
    have := hκ.deriv_comp_le (K := s j) (hD k) (s j • ContinuousLinearMap.id ℝ E)
      (ContinuousLinearMap.opNorm_le_bound _ (s0 j).le fun v => by simp [norm_smul, abs_of_pos (s0 j)]) v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply] at this
    exact (mul_le_mul_of_nonneg_left this (f0 j)).trans_eq (by ring)
  · refine HasCompactSupport.intro (f := fun v => ∑' j, f j v) (isCompact_closedBall (0 : E) (R * c)) fun v hv => ?_
    have this (j : ℕ) : κ (s j • v) = 0 := by
      by_contra n
      have := hR _ n
      rw [norm_smul, Real.norm_of_nonneg (s0 j).le, div_mul_eq_mul_div, div_le_iff₀ hc] at this
      exact hv (mem_closedBall_zero_iff.2 (by nlinarith [mul_nonneg j.cast_nonneg (norm_nonneg v)]))
    simp [f, this]
  have ik : Integrable κ := hκ.continuous.integrable_of_hasCompactSupport hκ.2
  have each (j) : 𝓕 (fun v => (f j v : ℂ)) ξ = (a j / b : ℝ) * 𝓕 (fun v => (κ v : ℂ)) ((s j)⁻¹ • ξ) := by
    have := Measure.integral_comp_smul_of_nonneg volume (fun v : E => 𝐞 (-⟪v, (s j)⁻¹ • ξ⟫) • (κ v : ℂ)) (s j) (hR := (s0 j).le)
    rw [eq_inv_smul_iff₀ (by positivity)] at this
    rw [Real.fourier_eq, Real.fourier_eq, ← this, ← integral_smul, ← integral_const_mul]
    congr 1; ext v
    simp [f, Circle.smul_def, real_inner_smul_left, real_inner_smul_right, (s0 j).ne']; ring
  have hs : HasSum (fun j => 𝓕 (fun v => (f j v : ℂ)) ξ) (𝓕 (fun v => ((∑' j, f j v : ℝ) : ℂ)) ξ) := by
    have := hasSum_integral_of_summable_integral_norm (μ := volume) (F := fun j (v : E) => 𝐞 (-⟪v, ξ⟫) • (f j v : ℂ))
      (fun j => (Real.fourierIntegral_convergent_iff _).2 ((ik.comp_smul (s0 j).ne').const_mul _).ofReal)
      (((sum 0).mul_right ((∫ v, ‖κ v‖) / b)).congr fun j => by
        simp only [Circle.norm_smul, Complex.norm_real, f, norm_smul, integral_const_mul, Real.norm_of_nonneg (f0 j)]
        rw [Measure.integral_comp_smul_of_nonneg volume (fun v => ‖κ v‖) (s j) (hR := (s0 j).le), smul_eq_mul]
        have := s0 j; simp only [d]; field_simp)
    simpa only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, tsum_mul_left, Complex.ofReal_tsum] using this
  have q (j) : (0 : ℂ) ≤ (a j / b : ℝ) := by exact_mod_cast div_nonneg (a0 j) hb.le
  refine le_trans ?_ (le_hasSum hs ⌊‖ξ‖⌋₊ fun j _ => by rw [each]; exact mul_nonneg (q j) (pos _))
  rw [each]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ev ?_) (q _))
  · rw [← Complex.ofReal_mul, Complex.real_le_real, div_mul_cancel₀ _ hb.ne']
    exact le_csSup ⟨C 0, forall_mem_image.2 fun ξ _ => by simpa using hC 0 ξ⟩ ⟨ξ, Nat.floor_le (norm_nonneg _), rfl⟩
  · rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (s0 _).le, inv_mul_lt_iff₀ (s0 _), div_mul_cancel₀ _ hc.ne']
    exact Nat.lt_floor_add_one _

end Euclid

variable {n K : ℕ} {p : Vec n} {φ ψ : Vec n → ℝ}

def nabla (p : Vec n) (ψ : Vec n → ℝ) (v : Vec n) : ℝ := 2 * ψ v - ψ (v + p) - ψ (v + -p)

def Regular (p : Vec n) : ℕ → (Vec n → ℝ) → Prop
  | 0, φ => Bump φ
  | K + 1, φ => ∃ ψ, Regular p K ψ ∧ φ = nabla p ψ

namespace Regular

theorem bump (h : Regular p K φ) : Bump φ := by
  induction K generalizing φ with
  | zero => exact h
  | succ K ih => obtain ⟨ψ, h, rfl⟩ := h; exact (((ih h).const_mul 2).sub ((ih h).shift _)).sub ((ih h).shift _)

theorem pred (h : Regular p (K + 1) φ) : Regular p K φ := by
  induction K generalizing φ with
  | zero => exact h.bump
  | succ K ih => obtain ⟨ψ, h, e⟩ := h; exact ⟨ψ, ih h, e⟩

theorem add (h : Regular p K φ) (k : Regular p K ψ) : Regular p K fun v => φ v + ψ v := by
  induction K generalizing φ ψ with
  | zero => exact Bump.add h k
  | succ K ih => obtain ⟨_, h, rfl⟩ := h; obtain ⟨_, k, rfl⟩ := k; exact ⟨_, ih h k, by ext; simp only [nabla]; ring⟩

theorem const_mul (h : Regular p K φ) (c : ℝ) : Regular p K fun v => c * φ v := by
  induction K generalizing φ with
  | zero => exact Bump.const_mul h c
  | succ K ih => obtain ⟨_, h, rfl⟩ := h; exact ⟨_, ih h, by ext; simp only [nabla]; ring⟩

theorem shift (h : Regular p K φ) (a : Vec n) : Regular p K fun v => φ (v + a) := by
  induction K generalizing φ with
  | zero => exact Bump.shift h a
  | succ K ih => obtain ⟨_, h, rfl⟩ := h; exact ⟨_, ih h, by ext v; simp only [nabla, add_right_comm v a]⟩

theorem comp (h : Regular p K φ) (B : Vec n ≃ₗ[ℂ] Vec n) (e : B p = p) : Regular p K fun v => φ (B v) := by
  induction K generalizing φ with
  | zero => exact Bump.comp h (B.restrictScalars ℝ).toContinuousLinearEquiv
  | succ K ih => obtain ⟨_, h, rfl⟩ := h; exact ⟨_, ih h, by ext v; simp [nabla, e]⟩

end Regular

theorem exists_regular (hp : p ≠ 0) (K : ℕ) {f : Vec n → ℝ} (hf : ContDiff ℝ ∞ f) (R : ℝ) :
    ∃ φ, Regular p K φ ∧ ∀ v, ‖v‖ ≤ R → φ v = f v := by
  have cut {f : Vec n → ℝ} (hf : ContDiff ℝ ∞ f) (R : ℝ) : ∃ φ, Bump φ ∧ ∀ v, ‖v‖ ≤ R → φ v = f v := by
    let B : ContDiffBump (0 : Vec n) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
    exact ⟨_, Bump.mul ⟨B.contDiff, B.hasCompactSupport⟩ hf, fun v l => by
      rw [B.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by simp only [B]; linarith [le_abs_self R])), mul_one]⟩
  have one {q : Vec n} (hq : q ≠ 0) {f : Vec n → ℝ} (hf : ContDiff ℝ ∞ f) (R : ℝ) :
      ∃ g : Vec n → ℝ, ContDiff ℝ ∞ g ∧ ∀ v, ‖v‖ ≤ R → g v - g (v + q) = f v := by
    obtain ⟨φ, b, e⟩ := cut hf R
    obtain ⟨S, -, hS⟩ := b.exists_radius
    obtain ⟨N, hN⟩ := exists_nat_gt ((S + R) / ‖q‖)
    rw [div_lt_iff₀ (norm_pos_iff.2 hq)] at hN
    refine ⟨fun v => ∑ j ∈ Finset.range N, φ (v + (j : ℝ) • q), .sum fun j _ => b.1.comp (by fun_prop), fun v l => ?_⟩
    have z : φ (v + (N : ℝ) • q) = 0 := by
      by_contra z
      have := norm_sub_le (v + (N : ℝ) • q) v
      rw [add_sub_cancel_left, norm_smul, Real.norm_natCast] at this
      linarith [hS _ z]
    have := Finset.sum_range_sub' (fun j : ℕ => φ (v + (j : ℝ) • q)) N
    simpa [z, e v l, add_smul, add_assoc, add_comm q] using this
  induction K generalizing f R with
  | zero => exact cut hf R
  | succ K ih =>
    obtain ⟨g, hg, a⟩ := one hp hf R
    obtain ⟨k, hk, b⟩ := one (neg_ne_zero.2 hp) hg (R + ‖p‖)
    obtain ⟨φ, h, c⟩ := ih hk (R + ‖p‖)
    refine ⟨_, ⟨φ, h, rfl⟩, fun v l => ?_⟩
    have l0 : ‖v‖ ≤ R + ‖p‖ := by linarith [norm_nonneg p]
    have l1 := norm_add_le_of_le l (le_refl ‖p‖)
    rw [nabla, c _ l0, c _ l1, c _ (norm_add_le_of_le l (norm_neg p).le), ← a v l, ← b _ l0, ← b _ l1, add_neg_cancel_right]; ring

abbrev FrequencySpace (n : ℕ) := EuclideanSpace ℝ (Fin (Module.finrank ℝ (Vec n)))

def angle : FrequencySpace n →L[ℝ] Vec n →L[ℝ] ℝ := (2 * π) • ((innerSL ℝ).comp (toEuclidean (E := Vec n)).toContinuousLinearMap).flip

theorem angle_apply (ξ : FrequencySpace n) (v) : angle ξ v = 2 * π * ⟪ξ, toEuclidean v⟫ := by rw [real_inner_comm]; rfl

def expMulI (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

@[simp] theorem norm_expMulI (θ) : ‖expMulI θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

@[simp] theorem expMulI_zero : expMulI 0 = 1 := by simp [expMulI]

theorem expMulI_add (a b) : expMulI (a + b) = expMulI a * expMulI b := by simp [expMulI, add_mul, Complex.exp_add]

@[fun_prop] theorem continuous_expMulI : Continuous expMulI := by unfold expMulI; fun_prop

structure HasSpectrum (f : Vec n → ℝ) (F : FrequencySpace n → ℂ) : Prop where
  integrable : Integrable F
  eq : ∀ v, (f v : ℂ) = ∫ ξ, expMulI (angle ξ v) * F ξ

namespace HasSpectrum

variable {F G : FrequencySpace n → ℂ}

theorem int (h : HasSpectrum φ F) (v) : Integrable fun ξ => expMulI (angle ξ v) * F ξ :=
  h.1.bdd_mul (c := 1) (by fun_prop) (by simp)

theorem add (h : HasSpectrum φ F) (k : HasSpectrum ψ G) : HasSpectrum (fun v => φ v + ψ v) fun ξ => F ξ + G ξ :=
  ⟨h.1.add k.1, fun v => by simp only [mul_add, integral_add (h.int v) (k.int v), Complex.ofReal_add, h.2, k.2]⟩

theorem const_mul (h : HasSpectrum φ F) (c : ℝ) : HasSpectrum (fun v => c * φ v) fun ξ => c * F ξ :=
  ⟨h.1.const_mul _, fun v => by simp only [mul_left_comm _ (c : ℂ), integral_const_mul, Complex.ofReal_mul, h.2]⟩

theorem shift (h : HasSpectrum φ F) (a) : HasSpectrum (fun v => φ (v + a)) fun ξ => expMulI (angle ξ a) * F ξ :=
  ⟨h.int a, fun v => by simp only [h.2, map_add, expMulI_add, mul_assoc]⟩

theorem nabla (h : HasSpectrum φ F) (p) : HasSpectrum (nabla p φ) fun ξ => (2 - 2 * cos (angle ξ p) : ℝ) * F ξ := by
  convert (h.const_mul 2).add (((h.shift p).add (h.shift (-p))).const_mul (-1)) using 2
  · simp only [Unit.nabla]; ring
  · simp [expMulI, Complex.cos]; ring

end HasSpectrum

theorem spectrum_of_bump {β : FrequencySpace n → ℝ} (h : Bump β) : HasSpectrum (fun v => β (toEuclidean v)) (𝓕 fun v => (β v : ℂ)) ∧
    Continuous (𝓕 fun v => (β v : ℂ)) ∧ Rapid fun ξ => ‖𝓕 (fun v => (β v : ℂ)) ξ‖ := by
  let S : SchwartzMap (FrequencySpace n) ℂ := (h.2.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp h.1)
  refine ⟨⟨(𝓕 S).integrable, fun v => ?_⟩, (𝓕 S).continuous, fun N => ?_⟩
  · have := congrFun (S.continuous.fourierInv_fourier_eq S.integrable (𝓕 S).integrable) (toEuclidean v)
    rw [Real.fourierInv_eq'] at this
    simp only [angle_apply]; exact this.symm
  · have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) le_rfl le_rfl (𝓕 S)
    simp only [norm_iteratedFDeriv_zero] at this
    exact ⟨_, this⟩

theorem Regular.exists_spectrum (h : Regular p K φ) :
    ∃ F : FrequencySpace n → ℂ, Rapid (‖F ·‖) ∧ HasSpectrum φ fun ξ => ((2 - 2 * cos (angle ξ p)) ^ K : ℝ) * F ξ := by
  induction K generalizing φ with
  | zero =>
    obtain ⟨a, -, b⟩ := spectrum_of_bump (Bump.comp h (toEuclidean (E := Vec n)).symm)
    exact ⟨_, b, by simpa using a⟩
  | succ K ih =>
    obtain ⟨ψ, h, rfl⟩ := h
    obtain ⟨F, a, b⟩ := ih h
    exact ⟨F, a, by simpa only [pow_succ', Complex.ofReal_mul, mul_assoc] using b.nabla p⟩

theorem Rapid.exists_majorant {m : FrequencySpace n → ℝ} (h : Rapid m) (z : ∀ ξ, 0 ≤ m ξ) (p : Vec n) : ∃ B : FrequencySpace n → ℝ, Continuous B ∧ (∀ ξ, m ξ ≤ B ξ) ∧
    ∀ K, ∃ β, Regular p K β ∧ HasSpectrum β fun ξ => ((2 - 2 * cos (angle ξ p)) ^ K * B ξ : ℝ) := by
  obtain ⟨β, b, l⟩ := h.exists_bump z
  obtain ⟨s, c, -⟩ := spectrum_of_bump b
  refine ⟨fun ξ => (𝓕 (fun v => (β v : ℂ)) ξ).re, Complex.continuous_re.comp c, fun ξ => (l ξ).1, fun K => ?_⟩
  induction K with
  | zero =>
    refine ⟨_, b.comp (toEuclidean (E := Vec n)), ?_⟩
    convert s using 2 with ξ
    exact Complex.ext (by simp) (by simpa using (l ξ).2)
  | succ K ih =>
    obtain ⟨β, a, b⟩ := ih
    exact ⟨_, ⟨β, a, rfl⟩, by simpa only [pow_succ', Complex.ofReal_mul, mul_assoc] using b.nabla p⟩

end Unit

end FormsAsCovers.Infinity
