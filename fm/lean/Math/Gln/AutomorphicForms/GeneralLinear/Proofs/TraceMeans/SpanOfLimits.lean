import Gln.AutomorphicForms.GeneralLinear.TraceMeans.Statement

open Filter Topology Complex
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.TraceMeansStoneWeierstrass

variable {ι α X : Type} [TopologicalSpace X] [CompactSpace X]

def L (y : ι → X) (u : ι → ℝ) (h : C(X, ℂ)) : ℂ := ∑' v, h (y v) * (u v : ℂ)

lemma pt (y : ι → X) (u : ι → ℝ) (hu0 : ∀ v, 0 ≤ u v) (h : C(X, ℂ)) (v : ι) :
    ‖h (y v) * (u v : ℂ)‖ ≤ ‖h‖ * u v := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu0 v)]
  exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm _) (hu0 v)

lemma summable_norm_continuousMap_mul (y : ι → X) (u : ι → ℝ) (hu0 : ∀ v, 0 ≤ u v) (hu : Summable u) (h : C(X, ℂ)) :
    Summable fun v => ‖h (y v) * (u v : ℂ)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (pt y u hu0 h) (hu.mul_left ‖h‖)

lemma L_bd (y : ι → X) (u : ι → ℝ) (hu0 : ∀ v, 0 ≤ u v) (hu : Summable u) (h : C(X, ℂ)) :
    ‖L y u h‖ ≤ ‖h‖ * ∑' v, u v := by
  calc ‖L y u h‖ ≤ ∑' v, ‖h (y v) * (u v : ℂ)‖ := norm_tsum_le_tsum_norm (summable_norm_continuousMap_mul y u hu0 hu h)
    _ ≤ ∑' v, ‖h‖ * u v := (summable_norm_continuousMap_mul y u hu0 hu h).tsum_le_tsum (pt y u hu0 h) (hu.mul_left _)
    _ = _ := tsum_mul_left

lemma L_add (y : ι → X) (u : ι → ℝ) (hu0 : ∀ v, 0 ≤ u v) (hu : Summable u) (f g : C(X, ℂ)) :
    L y u (f + g) = L y u f + L y u g := by
  unfold L
  rw [← (summable_norm_continuousMap_mul y u hu0 hu f).of_norm.tsum_add (summable_norm_continuousMap_mul y u hu0 hu g).of_norm]
  exact tsum_congr fun v => by simp [add_mul]

lemma L_sub (y : ι → X) (u : ι → ℝ) (hu0 : ∀ v, 0 ≤ u v) (hu : Summable u) (f g : C(X, ℂ)) :
    L y u (f - g) = L y u f - L y u g := by
  unfold L
  rw [← (summable_norm_continuousMap_mul y u hu0 hu f).of_norm.tsum_sub (summable_norm_continuousMap_mul y u hu0 hu g).of_norm]
  exact tsum_congr fun v => by simp [sub_mul]

lemma L_smul (y : ι → X) (u : ι → ℝ) (a : ℂ) (f : C(X, ℂ)) :
    L y u (a • f) = a * L y u f := by
  unfold L
  rw [← tsum_mul_left]
  exact tsum_congr fun v => by simp [mul_assoc]

lemma L_one (y : ι → X) (u : ι → ℝ) : L y u 1 = ((∑' v, u v : ℝ) : ℂ) := by
  unfold L
  simp [Complex.ofReal_tsum]

def P (y : ι → X) (w : α → ι → ℝ) (l : Filter α) (f : C(X, ℂ)) : Prop :=
  ∃ c, Tendsto (fun σ => L y (w σ) f) l (𝓝 c)

lemma core (y : ι → X) (w : α → ι → ℝ) (l : Filter α)
    (hw : ∀ᶠ σ in l, (∀ v, 0 ≤ w σ v) ∧ Summable (w σ))
    (S : Set C(X, ℂ)) (h1 : P y w l 1) (hS : ∀ g ∈ S, P y w l g) (f : C(X, ℂ))
    (hf : f ∈ closure S) : P y w l f := by
  by_cases hl : l = ⊥
  · exact ⟨0, by simp [hl]⟩
  have : NeBot l := ⟨hl⟩
  obtain ⟨c1, hc1⟩ := h1
  have hM : ∀ᶠ σ in l, ∑' v, w σ v < ‖c1‖ + 1 := by
    filter_upwards [hc1.norm.eventually_lt_const (lt_add_one _)] with σ h
    rw [L_one, Complex.norm_real] at h
    exact lt_of_le_of_lt (Real.le_norm_self _) h
  have hC : 0 < ‖c1‖ + 1 := by positivity
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / (4 * (‖c1‖ + 1))) (by positivity)
  obtain ⟨c, hc⟩ := hS g hg
  have hcl : ∀ᶠ σ in l, dist (L y (w σ) g) c < ε / 4 :=
    hc.eventually (Metric.ball_mem_nhds c (by positivity))
  have key : ∀ᶠ σ in l, dist (L y (w σ) f) c < ε / 2 := by
    filter_upwards [hw, hM, hcl] with σ h1 h2 h3
    have e1 : dist (L y (w σ) f) (L y (w σ) g) ≤ ε / 4 := by
      rw [dist_eq_norm, ← L_sub y _ h1.1 h1.2]
      refine (L_bd y _ h1.1 h1.2 _).trans ?_
      rw [dist_eq_norm] at hfg
      have h0 : 0 ≤ ∑' v, w σ v := tsum_nonneg h1.1
      calc ‖f - g‖ * ∑' v, w σ v ≤ (ε / (4 * (‖c1‖ + 1))) * (‖c1‖ + 1) :=
            mul_le_mul hfg.le h2.le h0 (by positivity)
        _ = ε / 4 := by field_simp
    have := dist_triangle (L y (w σ) f) (L y (w σ) g) c
    linarith
  refine ⟨_, image_mem_map key, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
  have := dist_triangle_right (L y (w σ) f) (L y (w τ) f) c
  have h1 : dist (L y (w σ) f) c < ε / 2 := hσ
  have h2 : dist (L y (w τ) f) c < ε / 2 := hτ
  linarith

lemma P_span (y : ι → X) (w : α → ι → ℝ) (l : Filter α)
    (hw : ∀ᶠ σ in l, (∀ v, 0 ≤ w σ v) ∧ Summable (w σ))
    (T : Set C(X, ℂ)) (hT : ∀ g ∈ T, P y w l g) (f : C(X, ℂ))
    (hf : f ∈ Submodule.span ℂ T) : P y w l f := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hT g hg
  | zero => exact ⟨0, by simpa [L] using tendsto_const_nhds⟩
  | add f g _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨a + b, (ha.add hb).congr' ?_⟩
    filter_upwards [hw] with σ h
    exact (L_add y _ h.1 h.2 f g).symm
  | smul a f _ hf =>
    obtain ⟨b, hb⟩ := hf
    exact ⟨a * b, (hb.const_mul a).congr fun σ => (L_smul y _ a f).symm⟩

end GeneralLinearForms.Proofs₂.TraceMeansStoneWeierstrass
