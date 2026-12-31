import Gln.GaussianModel.FiniteCovers.Rigidity.Frames
import Gln.GaussianModel.FiniteCovers.Rigidity.Superrigidity.Main

noncomputable section
namespace FiniteCoverTheory.Rigid.Purity
open GaussianFoundations GaussianFoundations.Motives Filter Topology MeasureTheory
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {E : Subfield ℝ}

theorem exists_integral_frame {T : SlidingFunctions.Tower D Z} {ι : Type} [Finite ι] {d β} (Θ : Z →ₜ* Matrix (Fin d) (Fin d) ℂ)
    (w : ∀ t, Θ (Z.real t) = Real.exp (β * t) • 1) (φ : ι → Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ) (h : ∀ i, IsIntegralIn T E fun z => φ i (Θ z)) :
    ∃ M : Frame Z, M.Integral T ∧ Function.Injective M.val ∧ ∀ i, ∃ x, M.val x = fun z => φ i (Θ z) := by
  obtain ⟨M, -, inj, x, b⟩ := exists_frame (f := fun i z => φ i (Θ z)) β (fun i => (φ i).continuous_of_finiteDimensional.comp Θ.continuous)
    (by simp [w]) fun i => Submodule.finiteDimensional_of_le (S₂ := (LinearMap.pi fun ζ => φ i ∘ₗ .mulLeft ℝ (Θ ζ)).range)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun z => ⟨Θ z, by ext; simp⟩))
  refine ⟨M, fun l => ?_, inj, x⟩
  obtain ⟨i, g, e⟩ := b l
  exact ⟨E, g, by simpa only [e] using h i⟩

theorem isFractional_real : IsFractional (QuotientAddGroup.mk' _ : ℝ →+ UnitAddCircle) :=
  ⟨fun _ => QuotientAddGroup.norm_mk_le_norm, (QuotientAddGroup.mk'_surjective _).denseRange, 2, by norm_num⟩

@[fun_prop] theorem measurable_indicator [NumberField E] (σ : ℝ → ℝ) : Measurable (Set.indicator E σ) :=
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  (measurable_const (a := 0)).measurable_of_countable_ne ((Set.countable_coe_iff.1 this).mono fun _ h => Set.mem_of_indicator_ne_zero (Ne.symm h))

theorem exists_limits (S : Stage L Z) {M : Frame Z} (h : M.Integral S.T) {x y} (a : IsIntegralIn S.T E (M.val x)) (b : IsIntegralIn S.T E (M.val y)) :
    ∃ 𝒮 : Submodule ℝ C(Z, ℝ), FiniteDimensional ℝ 𝒮 ∧ (∀ Φ ∈ 𝒮, ∀ g, Φ.comp (.mulRight g) ∈ 𝒮) ∧
      ∀ ξ (ψ : ℕ → Z → ℝ) (σ τ : ℕ → ℝ →+ ℝ), Tendsto ξ atTop atTop →
        (∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver S.Θ.primes p, ∀ j, ψ j (S.T.θ (p, v)) = σ j (M.val x (S.T.θ (p, v))) + τ j (M.val y (S.T.θ (p, v)))) →
        (∀ B, ∃ C, Rarely S.Θ.primes ξ B fun j ω => C < |ψ j (S.T.θ ω)|) → ∃ Φ ∈ 𝒮, ∃ e : ℕ → ℕ, StrictMono e ∧ ConvergesTo S.T (ξ ∘ e) (ψ ∘ e) Φ := by
  obtain ⟨𝒮, fin, st, k⟩ := S.superrigid h isFractional_real
  refine ⟨𝒮, fin, st, fun ξ ψ σ τ r eq bd => ?_⟩
  have := a.field
  let φ j z := Set.indicator E (σ j) (M.val x z) + Set.indicator E (τ j) (M.val y z)
  have same {ξ} (r : Tendsto ξ atTop atTop) (B) := usual_of_primes (B := B) (P := fun ω => ∀ j, ψ j (S.T.θ ω) = φ j (S.T.θ ω)) (D := S.Θ.primes) r <| by
    filter_upwards [eq, a.small.choose_spec, b.small.choose_spec] with p eq a b
    filter_upwards [eq, a, b] with v eq a b j
    simp only [eq, φ, Set.indicator_of_mem (SetLike.mem_coe.2 a.1), Set.indicator_of_mem (SetLike.mem_coe.2 b.1)]
  have reach {x} (a : IsIntegralIn S.T E (M.val x)) (σ : ℕ → ℝ →+ ℝ) (u : ℝ) : M.Reaches S.T ξ fun j z => ↑(u * Set.indicator E (σ j) (M.val x z)) :=
    a.reaches r (fun j => (QuotientAddGroup.mk' _).comp (u • σ j)) fun _ _ m _ => by simp [m]
  obtain ⟨Φ, m, e, mono, c⟩ := k ξ φ ⟨r, fun j => by fun_prop, fun B => (bd B).imp fun C l => rarely_iff.2 (by
    filter_upwards [rarely_iff.1 l, same r B] with x l e using e _ ▸ l)⟩ fun u => by simpa [φ, mul_add] using (reach a σ u).add (reach b τ u) r
  refine ⟨Φ, m, e, mono, fun B ε p => rarely_iff.2 ?_⟩
  filter_upwards [rarely_iff.1 (c B ε p), same (r.comp mono.tendsto_atTop) B] with x l e
  simpa only [Function.comp_apply, e] using l

end FiniteCoverTheory.Rigid.Purity
