import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckePolynomials
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.PolynomialOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClosurePreservation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem act_eq {H : Type} [Group H] (μ : H →₀ ℂ) (φ : H → ℂ) (g : H) :
    act μ φ g = ∑ y ∈ μ.support, μ y * φ (g * y) := rfl

theorem comm (c : St_cmp) {n : ℕ} {x y : G k n} (h0 : glInfiniteComponent x = 1 ∨ glInfiniteComponent y = 1)
    (hv : ∀ v, gv v x = 1 ∨ gv v y = 1) : x * y = y * x := by
  refine (c k n).ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul]; rcases h0 with h | h <;> rw [h, one_mul, mul_one]
  · rw [map_mul, map_mul]; rcases hv w with h | h <;> rw [h, one_mul, mul_one]

theorem sup_inf {S' : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ} (hμ : IsSupportedOnEmbeddedSubgroup S' μ) {y : G k (m + 1)}
    (hy : y ∈ μ.support) : glInfiniteComponent y = 1 ∧ (∀ v ∉ S', gv v y = 1) ∧ ∃ h : G k m, y = uh h := by
  obtain ⟨h, hh, rfl⟩ := hμ y hy
  exact ⟨by rw [archComponent_adelicBlockEmbed, hh.1, map_one],
    fun v hv => by rw [localComponent_adelicBlockEmbed₂, hh.2 v (by simpa using hv), map_one], h, rfl⟩

theorem comm_sup (c : St_cmp) {S' : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ} (hμ : IsSupportedOnEmbeddedSubgroup S' μ)
    {x : G k (m + 1)} (hx : ∀ u ∈ S', gv u x = 1) {y : G k (m + 1)} (hy : y ∈ μ.support) :
    x * y = y * x :=
  comm c (Or.inr (sup_inf hμ hy).1) fun v => by
    by_cases hv : v ∈ S'
    · exact Or.inl (hx v hv)
    · exact Or.inr ((sup_inf hμ hy).2.1 v hv)

theorem locallyCentreMirabolic_mul_blockEmbed {S : Finset (Pl k)} {g : G k (m + 1)} (hg : g ∈ CentreMirabolicLocus S) (h : G k m) : g * uh h ∈ CentreMirabolicLocus S := by
  refine ⟨?_, fun u hu => ?_⟩
  · rw [map_mul, archComponent_adelicBlockEmbed]; exact GeneralLinearForms.Proofs₂.HeckeSeriesPolynomialOperators.centreMirabolic_mul_blockEmbed₂ hg.1 _
  · rw [map_mul, localComponent_adelicBlockEmbed₂]; exact GeneralLinearForms.Proofs₂.HeckeSeriesPolynomialOperators.centreMirabolic_mul_blockEmbed₂ (hg.2 u hu) _

theorem bound (ht : St_ht) (μ : G k (m + 1) →₀ ℂ) (r : ℕ) (C : ℝ) :
    ∃ C' : ℝ, ∀ (T : G k (m + 1) → ℂ) (A : ℝ) (g : G k (m + 1)), 0 ≤ A → (∀ x, ‖T x‖ ≤ C * A * hh x ^ r) →
      ‖∑ y ∈ μ.support, μ y * T (g * y)‖ ≤ C' * A * hh g ^ r := by
  refine ⟨∑ y ∈ μ.support, ‖μ y‖ * |C| * hh y ^ r, fun T A g hA hT => ?_⟩
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul]
  have h1 := ((ht k (m + 1)).one g).1
  have h2 := ((ht k (m + 1)).one y).1
  have h3 := ((ht k (m + 1)).one g).2.2.2 y
  have h4 := ((ht k (m + 1)).one (g * y)).1
  calc ‖μ y‖ * ‖T (g * y)‖ ≤ ‖μ y‖ * (|C| * A * (hh g * hh y) ^ r) := by
        refine mul_le_mul_of_nonneg_left ((hT _).trans ?_) (norm_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) hA)
          (pow_le_pow_left₀ (le_trans zero_le_one h4) h3 r) (pow_nonneg (le_trans zero_le_one h4) r)
          (mul_nonneg (abs_nonneg C) hA)
    _ = _ := by rw [mul_pow]; ring

theorem act_cont (μ : G k (m + 1) →₀ ℂ) {F : G k (m + 1) → ℂ} (hF : Continuous F) : Continuous (act μ F) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (hF.comp (continuous_id.mul continuous_const))

theorem moderateGrowth_act (ht : St_ht) (μ : G k (m + 1) →₀ ℂ) {F : G k (m + 1) → ℂ} {r : ℕ} (h : HasModerateGrowthOfOrder r F) : HasModerateGrowthOfOrder r (act μ F) := by
  obtain ⟨hc, C, hC⟩ := h
  obtain ⟨C', h'⟩ := bound ht μ r C
  refine ⟨act_cont μ hc, C', fun g => ?_⟩
  have := h' F 1 g zero_le_one (fun x => by rw [mul_one]; exact hC x)
  rwa [mul_one] at this

theorem smoothGrowthCondition_act (c : St_cmp) (ht : St_ht) {S' : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ} (hμ : IsSupportedOnEmbeddedSubgroup S' μ)
    {F : G k (m + 1) → ℂ} {r : ℕ} (h : SmW r F) : SmW r (act μ F) := by
  intro N
  obtain ⟨C, hC⟩ := h N
  obtain ⟨C', h'⟩ := bound ht μ r C
  refine ⟨C', fun y g hy => ?_⟩
  have := h' (fun x => ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * F (x * jE (y ^ j)))
    (‖y.val - 1‖ ^ N) g (by positivity) (fun x => hC y x hy)
  refine le_of_eq_of_le (congrArg _ ?_) this
  simp only [act_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc g, mul_assoc g, comm c (Or.inr (sup_inf hμ hx).1) fun v => Or.inl (((c k (m + 1)).jE (y ^ j)).2 v)]
  ring

theorem c_tr (c : St_cmp) {S' : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ} (hμ : IsSupportedOnEmbeddedSubgroup S' μ) {F : G k (m + 1) → ℂ}
    (x : G k (m + 1)) (hx : ∀ u ∈ S', gv u x = 1) (w : ℂ) (h : ∀ g, F (g * x) = w * F g) (g : G k (m + 1)) :
    act μ F (g * x) = w * act μ F g := by
  rw [act_eq, act_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [mul_assoc, comm_sup c hμ hx hy, ← mul_assoc, h]; ring

theorem c_van {S S' : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ} (hμ : IsSupportedOnEmbeddedSubgroup S' μ) {F : G k (m + 1) → ℂ}
    (h : VanishesForLargeDet S F) : VanishesForLargeDet S (act μ F) := by
  intro g hg
  have h1 : ∀ y, ∃ b : ℝ, y ∈ μ.support → ∀ (h : G k m) (x : Fin m → Ad k), b < lnd h →
      F (uh h * (col m x * (g * y))) = 0 := fun y => by
    by_cases hy : y ∈ μ.support
    · obtain ⟨h', rfl⟩ := (sup_inf hμ hy).2.2
      obtain ⟨b, hb⟩ := h _ (locallyCentreMirabolic_mul_blockEmbed hg h')
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun e => absurd e hy⟩
  choose bf hbf using h1
  obtain ⟨b, hb⟩ := (μ.support.image bf).exists_le
  refine ⟨b, fun h x hl => ?_⟩
  rw [act_eq]
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [mul_assoc, mul_assoc, hbf y hy h x (lt_of_le_of_lt (hb _ (Finset.mem_image_of_mem _ hy)) hl), mul_zero]

end GeneralLinearForms.Proofs₂.ClosurePreservation
