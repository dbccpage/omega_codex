import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision.Cartan
open Filter Topology
open scoped NNReal

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]

section Valuation
variable {v : Valuation Ω ℝ≥0} {δ η : ℝ≥0} {f f' g g' h k : Ω}

theorem map_mul_le (hf : v f ≤ δ) (hg : v g ≤ η) : v (f * g) ≤ δ * η :=
  (v.map_mul f g).trans_le (mul_le_mul' hf hg)

theorem map_mul_le_of_le_one (hf : v f ≤ 1) (hg : v g ≤ η) : v (f * g) ≤ η :=
  (map_mul_le hf hg).trans_eq (one_mul η)

theorem le_one_of_near (hδ : δ ≤ 1) (hf : v (f - 1) ≤ δ) : v f ≤ 1 := by
  simpa using v.map_add_le (hf.trans hδ) v.map_one.le

theorem eq_one_of_pow_near {n : ℕ} (hn : n ≠ 0) (hf : v (f ^ n - 1) < 1) : v f = 1 := by
  have := v.map_one_add_of_lt hf
  rwa [add_sub_cancel, map_pow, pow_eq_one_iff_left hn] at this

theorem near_mul (hδ : δ ≤ 1) (hf : v (f - 1) ≤ δ) (hg : v (g - 1) ≤ δ) : v (f * g - 1) ≤ δ := by
  rw [show f * g - 1 = f * (g - 1) + (f - 1) by ring]
  exact v.map_add_le (map_mul_le_of_le_one (le_one_of_near hδ hf) hg) hf

theorem near_pow (hδ : δ ≤ 1) (hf : v (f - 1) ≤ δ) (n : ℕ) : v (f ^ n - 1) ≤ δ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact near_mul hδ ih hf

structure IsVariation (v : Valuation Ω ℝ≥0) (δ η : ℝ≥0) (f f' h : Ω) : Prop where
  near : v (f - 1) ≤ δ
  small : v h ≤ η
  error : v (f' - f - h) ≤ δ * η

theorem isVariation_add (hf : v (f - 1) ≤ δ) (hh : v h ≤ η) : IsVariation v δ η f (f + h) h :=
  ⟨hf, hh, by simp⟩

theorem IsVariation.sub_le (hf : IsVariation v δ η f f' h) (hδ : δ ≤ 1) : v (f' - f) ≤ η := by
  simpa using v.map_add_le (hf.error.trans (mul_le_of_le_one_left' hδ)) hf.small

theorem IsVariation.mul (hf : IsVariation v δ η f f' h) (hg : IsVariation v δ η g g' k) (hδ : δ ≤ 1)
    (hη : η ≤ δ) : IsVariation v δ η (f * g) (f' * g') (h + k) := by
  refine ⟨near_mul hδ hf.near hg.near, v.map_add_le hf.small hg.small, ?_⟩
  rw [show f' * g' - f * g - (h + k) = (f - 1) * (g' - g) + (g - 1) * (f' - f) +
    (f' - f) * (g' - g) + (f' - f - h) + (g' - g - k) by ring]
  exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (map_mul_le hf.near (hg.sub_le hδ))
    (map_mul_le hg.near (hf.sub_le hδ))) (map_mul_le ((hf.sub_le hδ).trans hη) (hg.sub_le hδ)))
    hf.error) hg.error

theorem IsVariation.pow (hf : IsVariation v δ η f f' h) (hδ : δ ≤ 1) (hη : η ≤ δ) (n : ℕ) :
    IsVariation v δ η (f ^ n) (f' ^ n) (n • h) := by
  induction n with
  | zero => constructor <;> simp
  | succ n ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul hf hδ hη

end Valuation

variable [Algebra ℚ_[p] Ω] {n : ℕ}

variable (p Ω) in
abbrev Extension := {v : Valuation Ω ℝ≥0 // ∀ c : ℚ_[p], v (algebraMap ℚ_[p] Ω c) = ‖c‖₊}

theorem map_padic_smul (v : Extension p Ω) (c : ℚ_[p]) (f : Ω) : v.1 (c • f) = ‖c‖₊ * v.1 f := by
  rw [Algebra.smul_def, map_mul, v.2]

theorem exists_nsmul_eq_neg (hn : ¬ p ∣ n) {G : Submodule ℚ_[p] Ω} {f : Ω} (hf : f ∈ G) :
    ∃ h ∈ G, n • h = -f ∧ ∀ v : Extension p Ω, v.1 h = v.1 f := by
  have h1 : ‖(n : ℚ_[p])‖₊ = 1 := NNReal.eq <|
    Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hn)
  refine ⟨(n : ℚ_[p])⁻¹ • -f, G.smul_mem _ (neg_mem hf), ?_, fun v => by simp [map_padic_smul, h1]⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_inv_smul₀ fun h => by simp [h] at h1]

theorem exists_limit (v₀ : Extension p Ω) {G : Submodule ℚ_[p] Ω} (hG : G.FG) (U : Ultrafilter ℕ)
    {f : ℕ → Ω} (hf : ∀ k, f k ∈ G) (hb : ∀ k, v₀.1 (f k) ≤ 1) :
    ∃ g, ∀ v : Extension p Ω, ∀ ε > 0, ∀ᶠ k in U, v.1 (g - f k) ≤ ε := by
  have : FiniteDimensional ℚ_[p] G := Module.Finite.iff_fg.2 hG
  let B := Module.finBasis ℚ_[p] G
  let _ : NormedField Ω := AbsoluteValue.toNormedField
    { toFun a := v₀.1 a
      map_mul' := by simp
      nonneg' := by simp
      eq_zero' := by simp
      add_le' a b := by exact_mod_cast v₀.1.map_add_le le_self_add le_add_self }
  let _ : NormedSpace ℚ_[p] Ω := ⟨fun c a => NNReal.coe_le_coe.2 (map_padic_smul v₀ c a).le⟩
  have := FiniteDimensional.proper ℚ_[p] G
  let u (k : ℕ) : G := ⟨f k, hf k⟩
  obtain ⟨g, -, hg⟩ := (isCompact_closedBall (0 : G) 1).ultrafilter_le_nhds' (U.map u)
    (Ultrafilter.mem_map.2 (univ_mem' fun k => mem_closedBall_zero_iff.2 (hb k)))
  refine ⟨g, fun v ε hε => ?_⟩
  have key (i) : Tendsto (fun k => ‖B.coord i (g - u k)‖₊ * v.1 (B i)) U (𝓝 0) := by
    simpa using ((((B.coord i).continuous_of_finiteDimensional.tendsto _).comp
      (Tendsto.const_sub g (show Tendsto u U (𝓝 g) from hg))).nnnorm).mul_const (v.1 (B i))
  filter_upwards [eventually_all.2 fun i => (key i).eventually_le_const hε] with k hk
  change v.1 ((g - u k : G) : Ω) ≤ ε
  rw [← B.sum_repr (g - u k), Submodule.coe_sum]
  exact v.1.map_sum_le fun i _ => (map_padic_smul v _ _).trans_le (hk i)

theorem exists_accurate_root (hn : ¬ p ∣ n) {A : Subalgebra ℚ_[p] Ω} {ρ : Ω} (hρ : ρ ∈ A) {δ : ℝ≥0}
    (hδ : δ < 1) (k : ℕ) : ∃ y ∈ A, ∀ v : Extension p Ω, v.1 (ρ ^ n - 1) ≤ δ →
      v.1 (y - 1) ≤ δ ∧ v.1 ((ρ * y) ^ n - 1) ≤ δ ^ (k + 1) := by
  induction k with
  | zero => exact ⟨1, A.one_mem, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy, ih⟩ := ih
    obtain ⟨h, hA, hnh, hh⟩ := exists_nsmul_eq_neg hn (G := A.toSubmodule)
      (A.sub_mem (A.pow_mem (A.mul_mem hρ hy) n) A.one_mem)
    refine ⟨y * (1 + h), A.mul_mem hy (A.add_mem A.one_mem hA), fun v hv => ?_⟩
    obtain ⟨h₁, h₂⟩ := ih v hv
    have hk : δ ^ (k + 1) ≤ δ := pow_le_of_le_one δ.2 hδ.le k.succ_ne_zero
    refine ⟨near_mul hδ.le h₁ (by simpa [hh v] using h₂.trans hk), ?_⟩
    have := ((isVariation_add (h := 0) (h₂.trans hk) (by simp)).mul
      ((isVariation_add (f := 1) (by simp) ((hh v).trans_le h₂)).pow hδ.le hk n) hδ.le hk).error
    rw [hnh, ← pow_succ'] at this
    refine le_of_eq_of_le (congrArg v.1 ?_) this
    simp only [mul_pow]
    ring

structure Splitting (t : Ω) (r : ℝ≥0) (A : Subalgebra ℚ_[p] Ω) where
  (inner outer middle : Submodule ℚ_[p] Ω)
  inner_le : inner ≤ A.toSubmodule
  outer_le : outer ≤ A.toSubmodule
  middle_le : middle ≤ A.toSubmodule
  middle_fg : middle.FG
  inf_fg : ∀ G ≤ A.toSubmodule, G.FG → (inner ⊓ G * (1 ⊔ outer)).FG
  bound : ℝ≥0
  one_le_bound : 1 ≤ bound
  split : ∀ f ∈ A, ∀ C, (∀ v : Extension p Ω, v.1 t = r → v.1 f ≤ C) →
    ∃ a ∈ inner, ∃ b ∈ outer, f - a - b ∈ middle ∧
      (∀ v : Extension p Ω, v.1 t ≤ r → v.1 a ≤ bound * C) ∧
      ∀ v : Extension p Ω, r ≤ v.1 t → v.1 b ≤ bound * C

namespace Splitting
variable {t g a b e : Ω} {r δ η : ℝ≥0} {A : Subalgebra ℚ_[p] Ω} {S : Splitting t r A}

variable (S) in
structure Small (δ : ℝ≥0) (a b e : Ω) : Prop where
  mem_inner : a ∈ S.inner
  mem_outer : b ∈ S.outer
  mem_middle : e ∈ S.middle
  inside (v : Extension p Ω) : v.1 t ≤ r → v.1 a ≤ δ
  outside (v : Extension p Ω) : r ≤ v.1 t → v.1 b ≤ δ
  circle (v : Extension p Ω) : v.1 t = r → v.1 e ≤ δ

theorem Small.mono (h : S.Small η a b e) (hη : η ≤ δ) : S.Small δ a b e :=
  ⟨h.1, h.2, h.3, fun v hv => (h.4 v hv).trans hη, fun v hv => (h.5 v hv).trans hη,
    fun v hv => (h.6 v hv).trans hη⟩

theorem Small.add {a' b' e' : Ω} (h : S.Small δ a b e) (h' : S.Small δ a' b' e') :
    S.Small δ (a + a') (b + b') (e + e') :=
  ⟨add_mem h.1 h'.1, add_mem h.2 h'.2, add_mem h.3 h'.3,
    fun v hv => v.1.map_add_le (h.4 v hv) (h'.4 v hv),
    fun v hv => v.1.map_add_le (h.5 v hv) (h'.5 v hv),
    fun v hv => v.1.map_add_le (h.6 v hv) (h'.6 v hv)⟩

variable (S) in
theorem exists_small {f : Ω} (hf : f ∈ A) (h : ∀ v : Extension p Ω, v.1 t = r → v.1 f ≤ δ) :
    ∃ a b e, S.Small (S.bound * δ) a b e ∧ f = a + b + e := by
  obtain ⟨a, ha, b, hb, he, h₁, h₂⟩ := S.split f hf δ h
  exact ⟨a, b, _, ⟨ha, hb, he, h₁, h₂, fun v hv => v.1.map_sub_le (v.1.map_sub_le
    ((h v hv).trans (le_mul_of_one_le_left' S.one_le_bound)) (h₁ v hv.le)) (h₂ v hv.ge)⟩, by ring⟩

theorem exists_approximation (hn : ¬ p ∣ n) (hδ : S.bound * δ = 2⁻¹) (h1 : δ ≤ 1) (hg : g ∈ A)
    (hv : ∀ v : Extension p Ω, v.1 t = r → v.1 (g - 1) ≤ δ * δ) (k : ℕ) :
    ∃ a b e a' b' e', S.Small δ a b e ∧ S.Small (2⁻¹ ^ k * δ) a' b' e' ∧
      g * (1 + e) ^ n * (1 + b) - (1 + a) = a' + b' + e' := by
  have half : (2⁻¹ : ℝ≥0) ≤ 1 := inv_le_one_of_one_le₀ one_le_two
  induction k with
  | zero =>
    obtain ⟨a, b, e, h, eq⟩ := S.exists_small (A.sub_mem hg A.one_mem) hv
    refine ⟨0, 0, 0, a, b, e, by constructor <;> simp, h.mono ?_, by simpa using eq⟩
    rw [← mul_assoc, hδ, pow_zero]
    gcongr
  | succ k ih =>
    obtain ⟨a, b, e, a', b', e', s, s', eq⟩ := ih
    have hk : 2⁻¹ ^ k * δ ≤ δ := mul_le_of_le_one_left' (pow_le_one' half k)
    obtain ⟨h, hE, hnh, hh⟩ := exists_nsmul_eq_neg hn s'.mem_middle
    have step : S.Small (2⁻¹ ^ k * δ) a' (-b') h := ⟨s'.1, neg_mem s'.2, hE, s'.4,
      fun v hv => (v.1.map_neg _).trans_le (s'.5 v hv), fun v hv => (hh v).trans_le (s'.6 v hv)⟩
    have new := s.add (step.mono hk)
    obtain ⟨a₂, b₂, e₂, s₂, eq₂⟩ := S.exists_small (δ := δ * (2⁻¹ ^ k * δ))
      (A.sub_mem (A.mul_mem (A.mul_mem hg (A.pow_mem (A.add_mem A.one_mem (S.middle_le new.3)) n))
        (A.add_mem A.one_mem (S.outer_le new.2))) (A.add_mem A.one_mem (S.inner_le new.1)))
      fun v ht => by
        have vg := isVariation_add (h := 0) (η := 2⁻¹ ^ k * δ)
          ((hv v ht).trans (mul_le_of_le_one_left' h1)) (by simp)
        have ve := isVariation_add (f := 1 + e) (δ := δ) (by simpa using s.6 v ht) (step.6 v ht)
        have vb := isVariation_add (f := 1 + b) (δ := δ) (by simpa using s.5 v ht.ge) (step.5 v ht.ge)
        refine le_of_eq_of_le (congrArg v.1 ?_) ((vg.mul (ve.pow h1 hk n) h1 hk).mul vb h1 hk).error
        rw [hnh]
        linear_combination eq
    exact ⟨_, _, _, a₂, b₂, e₂, new, s₂.mono (by rw [← mul_assoc, hδ, pow_succ', mul_assoc]), eq₂⟩

variable (S) in
theorem exists_fg (hg : g ∈ A) (n : ℕ) : ∃ G : Submodule ℚ_[p] Ω, G.FG ∧ ∀ {δ η a b e a' b' e'},
    S.Small δ a b e → S.Small η a' b' e' → g * (1 + e) ^ n * (1 + b) - (1 + a) = a' + b' + e' →
    a + a' ∈ G := by
  have one {N : Submodule ℚ_[p] Ω} : (1 : Ω) ∈ 1 ⊔ N := Submodule.one_le.1 le_sup_left
  have add {N : Submodule ℚ_[p] Ω} {f : Ω} (h : f ∈ N) : 1 + f ∈ 1 ⊔ N :=
    add_mem one (Submodule.mem_sup_right h)
  have hE : (1 ⊔ S.middle).FG :=
    .sup (by rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton _) S.middle_fg
  refine ⟨_, S.inf_fg (((ℚ_[p] ∙ g) * (1 ⊔ S.middle) ^ n ⊔ (1 ⊔ S.middle)) ⊓ A.toSubmodule)
    inf_le_right ((((Submodule.fg_span_singleton g).mul (hE.pow n)).sup hE).of_le inf_le_left), ?_⟩
  intro δ η a b e a' b' e' s s' eq
  refine ⟨add_mem s.1 s'.1, ?_⟩
  rw [show a + a' = g * (1 + e) ^ n * (1 + b) - 1 * (1 + b') - e' * 1 by linear_combination -eq]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.mul_mem_mul ⟨?_, ?_⟩ (add s.2))
    (Submodule.mul_mem_mul ⟨Submodule.mem_sup_right one, A.one_mem⟩ (add s'.2)))
    (Submodule.mul_mem_mul ⟨Submodule.mem_sup_right (Submodule.mem_sup_right s'.3),
      S.middle_le s'.3⟩ one)
  · exact Submodule.mem_sup_left (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self g)
      (Submodule.pow_mem_pow _ (add s.3) n))
  · exact A.mul_mem hg (A.pow_mem (A.add_mem A.one_mem (S.middle_le s.3)) n)

theorem exists_solution (S : Splitting t r A) (hn : ¬ p ∣ n) {v₀ : Extension p Ω} (h₀ : v₀.1 t = r) :
    ∃ ε > 0, ∀ g ∈ A, (∀ v : Extension p Ω, v.1 t = r → v.1 (g - 1) ≤ ε) →
      ∃ β y : Ω, ∀ v : Extension p Ω, (v.1 t ≤ r → v.1 (g * y ^ n * β - 1) ≤ 2⁻¹) ∧
        (r ≤ v.1 t → v.1 (β - 1) ≤ 2⁻¹) ∧ (v.1 t = r → v.1 (y - 1) ≤ 2⁻¹) := by
  have half : (2⁻¹ : ℝ≥0) < 1 := inv_lt_one_of_one_lt₀ one_lt_two
  have hM := zero_lt_one.trans_le S.one_le_bound
  obtain ⟨δ, pos, hδ⟩ : ∃ δ > 0, S.bound * δ = 2⁻¹ := ⟨2⁻¹ / S.bound, by positivity, by field_simp⟩
  have h2 : δ ≤ 2⁻¹ := hδ ▸ le_mul_of_one_le_left' S.one_le_bound
  have h1 := h2.trans_lt half
  refine ⟨δ * δ, mul_pos pos pos, fun g hg hv => ?_⟩
  choose a b e a' b' e' s s' eq using exists_approximation hn hδ h1.le hg hv
  have sδ (k) := (s' k).mono (mul_le_of_le_one_left' (pow_le_one' half.le k))
  obtain ⟨G, hG, mem⟩ := S.exists_fg hg n
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have small : ∀ ε > 0, ∀ᶠ k in U, 2⁻¹ ^ k * δ ≤ ε := fun ε hε => Ultrafilter.of_le _ <|
    ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one half).mul_const δ).eventually_le_const
      (by simpa using hε)
  obtain ⟨α, hα⟩ := exists_limit v₀ hG U (fun k => mem (s k) (s' k) (eq k))
    fun k => (((s k).add (sδ k)).inside v₀ h₀.le).trans h1.le
  obtain ⟨y, hy⟩ := exists_limit v₀ S.middle_fg U (fun k => (s k).mem_middle)
    fun k => ((s k).circle v₀ h₀).trans h1.le
  obtain ⟨z, hz⟩ := exists_limit v₀ S.middle_fg U (fun k => (s' k).mem_middle)
    fun k => ((sδ k).circle v₀ h₀).trans h1.le
  obtain rfl : z = 0 := v₀.1.zero_iff.1 <| nonpos_iff_eq_zero.1 <|
    le_of_forall_gt_imp_ge_of_dense fun ε hε => by
      obtain ⟨k, k₁, k₂⟩ := ((hz v₀ ε hε).and (small ε hε)).exists
      simpa using v₀.1.map_add_le k₁ (((s' k).circle v₀ h₀).trans k₂)
  have circle (v : Extension p Ω) (ht : v.1 t = r) : v.1 (1 + y - 1) ≤ δ := by
    obtain ⟨k, hk⟩ := (hy v δ pos).exists
    simpa using v.1.map_add_le hk ((s k).circle v ht)
  have ne {f : Ω} (h : v₀.1 (f - 1) ≤ δ) : f ≠ 0 := by
    rintro rfl
    simpa using h.trans_lt h1
  have y0 := ne (circle v₀ h₀)
  have g0 := ne ((hv v₀ h₀).trans (mul_le_of_le_one_left' h1.le))
  have d0 := mul_ne_zero g0 (pow_ne_zero n y0)
  refine ⟨(1 + α) / (g * (1 + y) ^ n), 1 + y, fun v =>
    ⟨fun ht => le_trans ?_ h2, fun ht => le_trans ?_ h2, fun ht => (circle v ht).trans h2⟩⟩
  · obtain ⟨k, hk⟩ := (hα v δ pos).exists
    rw [mul_div_cancel₀ _ d0]
    simpa using v.1.map_add_le hk (((s k).add (sδ k)).inside v ht)
  · have dpos := v.1.pos_iff.2 d0
    have ypos := v.1.pos_iff.2 y0
    have hε := mul_pos pos dpos
    obtain ⟨k, k₁, k₂, k₃, k₄⟩ :=
      ((hα v _ hε).and ((hz v _ hε).and ((small _ hε).and (hy v _ (mul_pos pos ypos))))).exists
    have : (1 + α) / (g * (1 + y) ^ n) - 1 = (α - (a k + a' k) + (0 - e' k) - b' k) /
        (g * (1 + y) ^ n) + (((1 + e k) / (1 + y)) ^ n * (1 + b k) - 1) := by
      rw [div_pow]
      field_simp
      linear_combination -eq k
    rw [this]
    refine v.1.map_add_le ?_
      (near_mul h1.le (near_pow h1.le ?_ n) (by simpa using (s k).outside v ht))
    · rw [map_div₀, div_le_iff₀ dpos]
      exact v.1.map_sub_le (v.1.map_add_le k₁ k₂) (((s' k).outside v ht).trans k₃)
    · rwa [div_sub_one y0, add_sub_add_left_eq_sub, map_div₀, div_le_iff₀ ypos, v.1.map_sub_swap]

end Splitting
end MainClauses.AnabelianReciprocity.PadicSection.Excision.Cartan
