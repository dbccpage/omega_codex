import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspidalBound

set_option linter.deprecated false
noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

namespace LeviProductBound
open ActionOperators CuspThetaTotality

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

theorem sq_eq {F : X → ℂ} (hF : Measurable F) : eLpNorm F 2 μ ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) two_ne_zero hF.aestronglyMeasurable
  simpa using this

theorem prod_snd [SFinite ν] {F G : X × Y → ℂ} {u : X → ℂ} {c : ℝ≥0∞} (hu : Measurable u) (hF : Measurable F) (hG : Measurable G)
    (h : ∀ x, eLpNorm (fun y => F (x, y)) 2 ν ≤ c * eLpNorm (fun y => G (x, y)) 2 ν) :
    eLpNorm (fun p => u p.1 * F p) 2 (μ.prod ν) ≤ c * eLpNorm (fun p => u p.1 * G p) 2 (μ.prod ν) := by
  have hF' : Measurable fun p => u p.1 * F p := (hu.comp measurable_fst).mul hF
  have hG' : Measurable fun p => u p.1 * G p := (hu.comp measurable_fst).mul hG
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, sq_eq hF', sq_eq hG',
    lintegral_prod _ (hF'.enorm.pow_const 2).aemeasurable, lintegral_prod _ (hG'.enorm.pow_const 2).aemeasurable,
    ← lintegral_const_mul _ (hG'.enorm.pow_const 2).lintegral_prod_right']
  refine lintegral_mono fun x => ?_
  have f1 : Measurable fun y => F (x, y) := hF.comp measurable_prodMk_left
  have g1 : Measurable fun y => G (x, y) := hG.comp measurable_prodMk_left
  simp only [enorm_mul, mul_pow]
  rw [lintegral_const_mul _ (f1.enorm.pow_const 2), lintegral_const_mul _ (g1.enorm.pow_const 2), ← sq_eq f1, ← sq_eq g1,
    mul_left_comm, ← mul_pow c]
  gcongr
  exact h x

theorem swap_eq [SFinite μ] [SFinite ν] {F : X × Y → ℂ} (hF : Measurable F) :
    eLpNorm F 2 (μ.prod ν) = eLpNorm (fun p : Y × X => F p.swap) 2 (ν.prod μ) :=
  (eLpNorm_comp_measurePreserving hF.aestronglyMeasurable Measure.measurePreserving_swap).symm

theorem prod_fst [SFinite μ] [SFinite ν] {F G : X × Y → ℂ} {u : Y → ℂ} {c : ℝ≥0∞} (hu : Measurable u) (hF : Measurable F) (hG : Measurable G)
    (h : ∀ y, eLpNorm (fun x => F (x, y)) 2 μ ≤ c * eLpNorm (fun x => G (x, y)) 2 μ) :
    eLpNorm (fun p => u p.2 * F p) 2 (μ.prod ν) ≤ c * eLpNorm (fun p => u p.2 * G p) 2 (μ.prod ν) := by
  rw [swap_eq (F := fun p => u p.2 * F p) ((hu.comp measurable_snd).mul hF), swap_eq (F := fun p => u p.2 * G p) ((hu.comp measurable_snd).mul hG)]
  exact prod_snd (F := fun p => F p.swap) (G := fun p => G p.swap) hu (hF.comp measurable_swap) (hG.comp measurable_swap) h
end

instance instSFiniteGAVol_automorphicForms : SFinite (vol r E) := by unfold vol; infer_instance

theorem cont_act {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] {k : GA r E → ℂ} (hk : Integrable k .haar) {F : Z × GA r E → ℂ}
    (hF : Continuous F) {C : ℝ} (hC : ∀ p, ‖F p‖ ≤ C) : Continuous fun p : Z × GA r E => act k (fun g => F (p.1, g)) p.2 := by
  refine continuous_of_dominated (bound := fun x => ‖k x‖ * C)
    (fun p => (int_mul hk (f := fun g => F (p.1, g)) ⟨hF.comp (continuous_const.prodMk continuous_id), C, fun _ => hC _⟩ p.2).1)
    (fun g => .of_forall fun x => ?_) (hk.norm.mul_const C)
    (.of_forall fun x => continuous_const.mul (hF.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))))
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

def ex (σ j : ℝ) (g : GA r E) : ℂ := Real.exp (-σ * |detPos g - j|)

theorem continuous_ex (σ j : ℝ) : Continuous (ex σ j : GA r E → ℂ) := by
  have := continuous_detPos (n := r) (E := E)
  unfold ex
  fun_prop

theorem norm_ex (σ j : ℝ) (g : GA r E) : ‖ex σ j g‖ = Real.exp (-σ * |detPos g - j|) := by
  rw [ex, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem two_le {k₁ : GA r E → ℂ} {k₂ : GA r' E → ℂ} (h₁ : Integrable k₁ .haar) (h₂ : Integrable k₂ .haar) {σ j j' : ℝ} {c₁ c₂ : ℝ≥0∞}
    (t₁ : ∀ f, Aut f → n2 (wt j * act k₁ f) ≤ c₁ * n2 fun g => ex σ j g * f g)
    (t₂ : ∀ f, Aut f → n2 (wt j' * act k₂ f) ≤ c₂ * n2 fun g => ex σ j' g * f g)
    {F : GA r E × GA r' E → ℂ} (hF : Continuous F) {C : ℝ} (hC : ∀ p, ‖F p‖ ≤ C)
    (i₁ : ∀ γ x y, F (global γ * x, y) = F (x, y)) (i₂ : ∀ γ x y, F (x, global γ * y) = F (x, y)) :
    nj j j' (fun m => act k₁ (fun m₁ => act k₂ (fun m₂ => F (m₁, m₂)) m.2) m.1) ≤
      c₁ * c₂ * eLpNorm (fun m : GA r E × GA r' E => ex σ j m.1 * (ex σ j' m.2 * F m)) 2 ((vol r E).prod (vol r' E)) := by
  obtain ⟨G, hG⟩ : ∃ G : GA r E × GA r' E → ℂ, G = fun p => act k₂ (fun g => F (p.1, g)) p.2 := ⟨_, rfl⟩
  have cG : Continuous G := hG ▸ cont_act h₂ hF hC
  have bG : ∀ p, ‖G p‖ ≤ (∫ x, ‖k₂ x‖ ∂.haar) * C := fun p => by
    rw [hG]; exact le_act h₂ (f := fun g => F (p.1, g)) (fun _ => hC _) p.2
  obtain ⟨H, hH⟩ : ∃ H : GA r' E × GA r E → ℂ, H = fun p => act k₁ (fun g => G (g, p.1)) p.2 := ⟨_, rfl⟩
  have cH : Continuous H := hH ▸ cont_act h₁ (F := fun p : GA r' E × GA r E => G (p.2, p.1)) (by fun_prop) fun _ => bG _
  have w₁ := continuous_wt (r := r) (E := E) j
  have w₂ := continuous_wt (r := r') (E := E) j'
  have e₁ := continuous_ex (r := r) (E := E) σ j
  have e₂ := continuous_ex (r := r') (E := E) σ j'
  have s1 := prod_fst (μ := vol r E) (ν := vol r' E) (c := c₁) w₂.measurable
    (F := fun p => wt j p.1 * H (p.2, p.1)) (G := fun p => ex σ j p.1 * G p)
    (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop)) fun y => by
      rw [hH]
      exact t₁ (fun g => G (g, y)) ⟨⟨by fun_prop, _, fun _ => bG _⟩, fun γ g => by simp only [hG, i₁]⟩
  have s2 := prod_snd (μ := vol r E) (ν := vol r' E) (c := c₂) e₁.measurable
    (F := fun p => wt j' p.2 * G p) (G := fun p => ex σ j' p.2 * F p)
    (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop)) fun x => by
      rw [hG]
      exact t₂ (fun g => F (x, g)) ⟨⟨by fun_prop, _, fun _ => hC _⟩, fun γ g => i₂ γ x g⟩
  rw [mul_assoc]
  refine le_trans (le_of_eq ?_) (s1.trans (mul_le_mul_right (le_trans (le_of_eq ?_) s2) _))
  · unfold nj
    refine congrArg (eLpNorm · 2 _) (funext fun m => ?_)
    simp only [hH, hG]
    ring
  · exact congrArg (eLpNorm · 2 _) (funext fun m => mul_left_comm _ _ _)

def cf (t : ℤ) : ℝ≥0∞ := .ofReal (4 * Real.exp 1 * Real.exp (-|(t : ℝ)|))

theorem tsum_coefficient_ne_top : ∑' t, cf t ≠ ⊤ := by
  have : Summable fun t : ℤ => 4 * Real.exp 1 * Real.exp (-|(t : ℝ)|) :=
    (Summable.of_nat_of_neg (f := fun t : ℤ => Real.exp (-|(t : ℝ)|)) (by simpa using Real.summable_exp_neg_nat)
      (by simpa using Real.summable_exp_neg_nat)).mul_left (4 * Real.exp 1)
  unfold cf
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) this]
  exact ENNReal.ofReal_ne_top

theorem ex_le (j : ℝ) (g : GA r E) : ∃ t : ℤ, ‖ex 1 j g‖ₑ ^ 2 ≤ cf t * ‖wt (j + t) g‖ₑ ^ 2 := by
  set s := detPos g - j with hs
  refine ⟨round s, ?_⟩
  have h1 := abs_sub_round s
  have h2 : 1 / 2 ≤ ‖wt (j + round s) g‖ := by
    change _ ≤ ‖((max (1 - |detPos g - (j + round s)|) 0 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _), ← sub_sub]
    exact le_max_of_le_left (by linarith)
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _), cf,
    ← ENNReal.ofReal_mul (by positivity), norm_ex, ← hs]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : |(round s : ℝ)| ≤ |s| + 1 / 2 := by
    have := abs_sub_abs_le_abs_sub (round s : ℝ) s
    rw [abs_sub_comm _ s] at this
    linarith
  calc _ ≤ Real.exp 1 * Real.exp (-|(round s : ℝ)|) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [abs_nonneg s])
    _ = 4 * Real.exp 1 * Real.exp (-|(round s : ℝ)|) * (1 / 2) ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem sum_le {F : GA r E × GA r' E → ℂ} (hF : Continuous F) {N : ℝ≥0∞} (hN : ∀ j j', nj j j' F ≤ N) (j j' : ℝ) :
    eLpNorm (fun m : GA r E × GA r' E => ex 1 j m.1 * (ex 1 j' m.2 * F m)) 2 ((vol r E).prod (vol r' E)) ≤ (∑' t, cf t) * N := by
  have hm : ∀ i i' : ℝ, Measurable fun m : GA r E × GA r' E => wt i m.1 * wt i' m.2 * F m := fun i i' =>
    ((((continuous_wt i).comp continuous_fst).mul ((continuous_wt i').comp continuous_snd)).mul hF).measurable
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero,
    sq_eq (F := fun m : GA r E × GA r' E => ex 1 j m.1 * (ex 1 j' m.2 * F m)) (((continuous_ex 1 j).comp continuous_fst).mul (((continuous_ex 1 j').comp continuous_snd).mul hF)).measurable]
  calc _ ≤ ∫⁻ m : GA r E × GA r' E, ∑' t : ℤ × ℤ, cf t.1 * cf t.2 * ‖wt (j + t.1) m.1 * wt (j' + t.2) m.2 * F m‖ₑ ^ 2
        ∂(vol r E).prod (vol r' E) := by
        refine lintegral_mono fun m => ?_
        obtain ⟨t, ht⟩ := ex_le j m.1
        obtain ⟨t', ht'⟩ := ex_le j' m.2
        refine le_trans ?_ (ENNReal.le_tsum (t, t'))
        simp only [enorm_mul, mul_pow]
        refine (mul_le_mul' ht (mul_le_mul_left ht' _)).trans_eq ?_
        ring
    _ = ∑' t : ℤ × ℤ, cf t.1 * cf t.2 * nj (j + t.1) (j' + t.2) F ^ 2 := by
        rw [lintegral_tsum fun t => (((hm _ _).enorm.pow_const 2).const_mul _).aemeasurable]
        refine tsum_congr fun t => ?_
        rw [lintegral_const_mul _ ((hm _ _).enorm.pow_const 2), ← sq_eq (hm _ _)]
        rfl
    _ ≤ ∑' t : ℤ × ℤ, cf t.1 * cf t.2 * N ^ 2 := by gcongr with t; exact hN _ _
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_prod']
        simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        ring

theorem detPos_levi (m : Levi r r' E) : detPos (levi m) = detPos m.1 + detPos m.2 := by
  unfold detPos
  rw [Constant.det_levi, QuotientGroup.mk_mul, pos_mul]

theorem far_le {σ j x j₁ j₂ L : ℝ} (hσ : 0 ≤ σ) (hj : |j₁ + j₂ - j| ≤ L + 3) {κ : GA (r + r') E} (hκ : |detPos κ| ≤ L)
    (m : Levi r r' E) (z : ℂ) : ‖ex (σ + 1) j₁ m.1 * (ex (σ + 1) j₂ m.2 * (wt (j + x) (levi m * κ) * z))‖ ≤
      Real.exp (σ * (2 * L + 4)) * Real.exp (-σ * |x|) * ‖ex 1 j₁ m.1 * (ex 1 j₂ m.2 * z)‖ := by
  by_cases h0 : wt (j + x) (levi m * κ) = 0
  · rw [h0, zero_mul, mul_zero, mul_zero, norm_zero]; positivity
  have h1 := wt_ne h0
  rw [detPos_mul, detPos_levi] at h1
  have h2 : |x| ≤ |detPos m.1 - j₁| + |detPos m.2 - j₂| + (2 * L + 4) := by
    rw [abs_lt] at h1
    rw [abs_le] at hj hκ ⊢
    constructor <;> linarith [h1.1, h1.2, hj.1, hj.2, hκ.1, hκ.2, le_abs_self (detPos m.1 - j₁), neg_abs_le (detPos m.1 - j₁),
      le_abs_self (detPos m.2 - j₂), neg_abs_le (detPos m.2 - j₂)]
  simp only [norm_mul, norm_ex, ← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Real.exp_pos _).le (norm_wt _ _)).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
  linarith [mul_le_mul_of_nonneg_left h2 hσ]

theorem near {j j₁ j₂ L : ℝ} (hj : ¬|j₁ + j₂ - j| ≤ L + 3) {κ : GA (r + r') E} (hκ : |detPos κ| ≤ L) (f : GA (r + r') E → ℂ) :
    nj j₁ j₂ (fun m : Levi r r' E => (wt j * f : GA (r + r') E → ℂ) (levi m * κ)) = 0 := by
  unfold nj
  convert eLpNorm_zero' with m
  by_contra h
  simp only [Pi.mul_apply, mul_eq_zero, not_or] at h
  have h1 := abs_lt.1 (wt_ne h.1.1)
  have h2 := abs_lt.1 (wt_ne h.1.2)
  have h3 := abs_lt.1 (wt_ne h.2.1)
  rw [detPos_mul, detPos_levi] at h3
  rw [abs_le] at hj hκ
  exact hj ⟨by linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hκ.1, hκ.2], by linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hκ.1, hκ.2]⟩

theorem exists_act (hk : St_ker E) {a : ℕ → Place E → ℂ} (ha : Bdd a) (hn : 1 ≤ n) (hr : 1 ≤ r) {φ : RealMat r r E → ℂ} {R : ℝ}
    (hφ : Bump φ) (hR : r < R) (ξ : ℕ → Mat r r E) : ∃ k, Integrable k .haar ∧ ∀ f, Bc f → ops a φ R ξ n f = act k f := by
  obtain ⟨C, hC⟩ := hk r hr n hn φ R hφ hR
  obtain ⟨-, k, hk, he⟩ := hC a ξ ha
  exact ⟨k, good_int hk, fun f hf => by simpa [power] using he f hf 0 le_rfl⟩

theorem cont_at {f : GA (r + r') E → ℂ} (hf : Continuous f) (κ : GA (r + r') E) : Continuous fun m : GA r E × GA r' E => f (levi m * κ) :=
  hf.comp (Constant.continuous_levi.mul continuous_const)

theorem two_eq {O₁ : (GA r E → ℂ) → GA r E → ℂ} {O₂ : (GA r' E → ℂ) → GA r' E → ℂ} {k₁ : GA r E → ℂ} {k₂ : GA r' E → ℂ}
    (h₂ : Integrable k₂ .haar) (e₁ : ∀ f, Bc f → O₁ f = act k₁ f) (e₂ : ∀ f, Bc f → O₂ f = act k₂ f)
    {F : GA r E × GA r' E → ℂ} (hF : Continuous F) {C : ℝ} (hC : ∀ p, ‖F p‖ ≤ C) (m : Levi r r' E) :
    O₁ (fun m₁ => O₂ (fun m₂ => F (m₁, m₂)) m.2) m.1 = act k₁ (fun m₁ => act k₂ (fun m₂ => F (m₁, m₂)) m.2) m.1 := by
  have e : ∀ m₁, O₂ (fun m₂ => F (m₁, m₂)) = act k₂ fun m₂ => F (m₁, m₂) := fun m₁ => e₂ _ ⟨by fun_prop, C, fun _ => hC _⟩
  obtain ⟨G, hG⟩ : ∃ G : GA r E × GA r' E → ℂ, G = fun p => act k₂ (fun g => F (p.1, g)) p.2 := ⟨_, rfl⟩
  have cG : Continuous G := hG ▸ cont_act h₂ hF hC
  have bG : ∀ p, ‖G p‖ ≤ (∫ x, ‖k₂ x‖ ∂.haar) * C := fun p => by
    rw [hG]; exact le_act h₂ (f := fun g => F (p.1, g)) (fun _ => hC _) p.2
  have := e₁ (fun g => G (g, m.2)) ⟨by fun_prop, _, fun _ => bG _⟩
  simp only [hG] at this
  simp only [e, this]

end LeviProductBound
open LeviProductBound CuspThetaTotality ActionOperators

theorem s_levi (hk : St_ker E) (hi : St_iwasawa E) (hd : St_descent E) (hN : St_norm E) : St_levi E := by
  intro a ha n hn θ hθ r hr r' hr' T₁ T₂ φ R hφ hR
  obtain ⟨Ω, hΩ⟩ := hi r hr r' hr'
  obtain ⟨φ₁, φ₂, b₁, b₂, hd⟩ := hd r hr r' hr' Ω φ hΩ hφ
  have hN := (hN r hr r' hr').1
  have R₁ : (r : ℝ) < R - r' := by linarith
  have R₂ : (r' : ℝ) < R := by linarith [Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨B₁, T₁⟩ := T₁ φ₁ _ b₁ R₁
  obtain ⟨B₂, T₂⟩ := T₂ φ₂ _ b₂ R₂
  obtain ⟨L, hL⟩ := hΩ.1.exists_bound_of_continuousOn (continuous_detPos (n := r + r') (E := E)).continuousOn
  refine ⟨θ + (|B₁| + |B₂|), fun σ hσ => ?_⟩
  obtain ⟨C₁, T₁⟩ := T₁ (σ + 1) (by linarith)
  obtain ⟨C₂, T₂⟩ := T₂ (σ + 1) (by linarith)
  have hθ0 : 0 ≤ θ := by linarith
  set A := θ * σ + (θ + (|B₁| + |B₂|)) with hA
  obtain ⟨C, hd⟩ := hd R A n hR (by positivity)
  set D := |C₁| * |C₂| * Real.exp (σ * (2 * L + 4)) * (∑' t, cf t).toReal with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨|C| * D + 1, by positivity, fun ξ x j f hf => ?_⟩
  have hf' := ((hN f hf).2.2.2 (j + x)).1
  obtain ⟨k, ik, ek⟩ := exists_act hk ha hn (by omega) hφ (by exact_mod_cast hR) ξ
  have hg : IsParabolicAutomorphicFunction (ops a φ R ξ n (wt (j + x) * f)) := by rw [ek _ hf'.1]; exact ((hN _ hf').2.2.1 k ik).1
  have hw := ((hN _ hg).2.2.2 j).1
  have hQ := one_le_heights ξ n
  rw [(hN _ hw).2.1 Ω hΩ]
  refine iSup₂_le fun κ hκ => iSup_le fun j₁ => iSup_le fun j₂ => ?_
  by_cases hj : |j₁ + j₂ - j| ≤ L + 3
  swap
  · rw [near hj (hL κ hκ)]; exact zero_le
  have hfin := (hN f hf).1.ne
  refine le_trans ?_ ((hd a _ j₁ j₂ (D * Real.exp (-σ * |x|) * (nP f).toReal) ha hf' (by positivity) ?_ κ hκ ξ).trans ?_)
  · refine eLpNorm_mono ((((continuous_wt j₁).comp continuous_fst).mul ((continuous_wt j₂).comp continuous_snd)).mul
      (cont_at hw.1.1 κ)).measurable.aestronglyMeasurable fun m => ?_
    simp only [norm_mul, Pi.mul_apply]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (norm_wt _ _)) (by positivity)
  · intro κ hκ ξ₁ ξ₂
    obtain ⟨k₁, i₁, e₁⟩ := exists_act hk ha hn hr b₁ R₁ ξ₁
    obtain ⟨k₂, i₂, e₂⟩ := exists_act hk ha hn hr' b₂ R₂ ξ₂
    have Q₁ := one_le_heights ξ₁ n
    have Q₂ := one_le_heights ξ₂ n
    have cF := cont_at hf'.1.1 κ
    obtain ⟨M, hM⟩ := hf'.1.2
    have key := two_le i₁ i₂ (σ := σ + 1) (fun f hf => e₁ f hf.1 ▸ T₁ ξ₁ j₁ f hf) (fun f hf => e₂ f hf.1 ▸ T₂ ξ₂ j₂ f hf) cF (fun _ => hM _)
      (fun γ x y => by
        have := hf'.2.2 γ 1 (levi (x, y) * κ)
        rwa [← mul_assoc, ← map_mul, map_one, Prod.mk_mul_mk, one_mul] at this)
      (fun γ x y => by
        have := hf'.2.2 1 γ (levi (x, y) * κ)
        rwa [← mul_assoc, ← map_mul, map_one, Prod.mk_mul_mk, one_mul] at this)
    have k2 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := (vol r E).prod (vol r' E))
      (((continuous_ex (σ + 1) j₁).comp continuous_fst).mul (((continuous_ex (σ + 1) j₂).comp continuous_snd).mul cF)).measurable.aestronglyMeasurable
      (.of_forall fun m => far_le (x := x) hσ hj (hL κ hκ) m (f (levi m * κ))) 2
    have k3 := sum_le (cont_at hf.1.1 κ) (N := nP f) (fun i i' => by
      rw [(hN f hf).2.1 Ω hΩ]
      exact le_iSup₂_of_le κ hκ (le_iSup₂_of_le i i' le_rfl)) j₁ j₂
    refine le_trans (le_of_eq ?_) ((key.trans (mul_le_mul_right (k2.trans (mul_le_mul_right k3 _)) _)).trans ?_)
    · push_cast at e₁
      exact congrArg (nj j₁ j₂) (funext fun m => two_eq i₂ e₁ e₂ cF (fun _ => hM _) m)
    · have p₁ : C₁ * hts ξ₁ n ^ (θ * (σ + 1) + B₁) ≤ |C₁| * hts ξ₁ n ^ A := by
        gcongr
        · exact le_abs_self _
        · linarith [le_abs_self B₁, abs_nonneg B₂]
      have p₂ : C₂ * hts ξ₂ n ^ (θ * (σ + 1) + B₂) ≤ |C₂| * hts ξ₂ n ^ A := by
        gcongr
        · exact le_abs_self _
        · linarith [le_abs_self B₂, abs_nonneg B₁]
      refine (mul_le_mul_left (mul_le_mul' (ENNReal.ofReal_le_ofReal p₁) (ENNReal.ofReal_le_ofReal p₂)) _).trans_eq ?_
      conv_lhs => rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal tsum_coefficient_ne_top]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) (by positivity), hD]
      congr 1
      ring
  · conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = C * D * hts ξ n ^ A * Real.exp (-σ * |x|) * (nP f).toReal := by ring
      _ ≤ _ := by
        gcongr
        linarith [mul_le_mul_of_nonneg_right (le_abs_self C) hD0]

end GeneralLinearForms.Arcs
