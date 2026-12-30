import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.Generators
import Gln.AnabelianGeometry.Foundations.RigidGeometry.Weierstrass.RingOfIntegers
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.Main
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.Main
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime]

theorem ax_mem_of_fixed (k₂ : FinitePadicSubfield l) (x : ℂ_[l]) (hx : ∀ σ : Au l, IsIsometryFixingField k₂ σ → σ x = x) : x ∈ k₂.1 := by
  obtain ⟨c, hc⟩ := axLemma_of_G0 G0_holds l
  haveI : FiniteDimensional ℚ_[l] k₂.1 := k₂.2
  have halg : Algebra.IsAlgebraic ℚ_[l] k₂.1 := Algebra.IsAlgebraic.of_finite ℚ_[l] k₂.1
  suffices hcl : x ∈ closure (k₂.1 : Set ℂ_[l]) by
    rw [(isClosed_finite_extension_padicComplex k₂).closure_eq] at hcl; exact hcl
  rw [Metric.mem_closure_iff]
  intro ε hε
  set Δ : ℝ := ε / (2 * (|c| + 1)) with hΔ
  have hΔ0 : 0 < Δ := by positivity
  obtain ⟨y, hy, hxy⟩ := hc k₂.1 halg x Δ hΔ0 (fun σ hσ hfix => by
    rw [hx σ ⟨hσ, hfix⟩, sub_self, norm_zero]; exact hΔ0.le)
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm]
  calc ‖x - y‖ ≤ c * Δ := hxy
    _ ≤ |c| * Δ := mul_le_mul_of_nonneg_right (le_abs_self c) hΔ0.le
    _ < ε := by
      rw [hΔ]
      have h1 : 0 < |c| + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg c]
end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
  {C : PolarGapLaurentChart D ℂ_[l] K} (X : ModelInDiscsAtInfinity M τ C)

theorem coordinates_mem_field (hL1 : L1) (hU : IndependentOverTateAlgebra) {N : ℕ} {e : Fin N → F} (he : ∀ s, e s ∈ IntegralOverChart b M.t)
    (hind : ∀ p : Fin N → Polynomial κ, (∀ i, ∑ s, Polynomial.aeval (M.red i M.t) (p s) * M.red i (e s) = 0) → p = 0)
    (k₂ : FinitePadicSubfield l) (hk : k.1 ≤ k₂.1) (hfix : ∀ σ, IsIsometryFixingField k₂ σ → ∀ s, (τ σ).σ (e s) = e s)
    {y : K} (hy : ∀ j n, C.co y j n ∈ k₂.1) {g : Fin N → ℕ → ℂ_[l]} (hg : ∀ s, Tendsto (g s) atTop (nhds 0))
    (hyg : y = ∑ s, TateSeriesEval C.toLr (X.ex M.t) (g s) * X.ex (e s)) : ∀ s n, g s n ∈ k₂.1 := by
  haveI : IsUltrametricDist K := C.um.1
  haveI : CompleteSpace K := C.um.2.1
  have h1K : ‖(1 : K)‖ ≤ 1 := C.um.2.2.1
  have hz := norm_ex_t_le_one X
  have hfx : ∀ σ : Au l, IsIsometryFixingField k₂ σ → ∀ s n, σ (g s n) = g s n := by
    intro σ hσ
    have hσk : IsIsometryFixingField k σ := ⟨hσ.1, fun a ha => hσ.2 a (hk ha)⟩
    obtain ⟨ψ, hψ⟩ := (hL1 r ℂ_[l] K C.toLr).2.2.2 ℂ_[l] K C.toLr σ.toRingHom (fun s => le_of_eq (hσ.1 s))
    have hψc : ∀ x j i, C.co (ψ x) j i = σ (C.co x j i) := hψ
    have hψb : ∀ x, ‖ψ x‖ ≤ 1 * ‖x‖ := fun x => by
      rw [one_mul]
      refine (C.nr _ _ (norm_nonneg _)).2 fun j i => ?_
      rw [hψc, hσ.1]; exact norm_co_le_norm₂ C.toLr x j i
    have hψcont : Continuous ψ := AddMonoidHomClass.continuous_of_bound ψ 1 hψb
    have hψC : ∀ s, ψ (C.c s) = C.c (σ s) := fun s => eq_of_laurent_co_eq C.toLr (by
      funext j i
      rw [hψc, C.cs, C.cs]
      split_ifs <;> simp)
    have hψex : ∀ a, ψ (X.ex a) = X.ex ((τ σ).σ a) := fun a => eq_of_laurent_co_eq C.toLr (by
      funext j i
      rw [hψc, (X.xp.2.2 a).2.2.1 σ hσk j i])
    have hψz : ψ (X.ex M.t) = X.ex M.t := by rw [hψex, (X.pl.1.2 σ hσk).1]
    have hψy : ψ y = y := eq_of_laurent_co_eq C.toLr (by
      funext j i
      rw [hψc, hσ.2 _ (hy j i)])
    have hσg : ∀ s, Tendsto (fun n => σ (g s n)) atTop (nhds 0) := fun s =>
      tendsto_zero_iff_norm_tendsto_zero.2 (by
        simpa [hσ.1] using tendsto_zero_iff_norm_tendsto_zero.1 (hg s))
    have hψT : ∀ s, ψ (TateSeriesEval C.toLr (X.ex M.t) (g s)) =
        TateSeriesEval C.toLr (X.ex M.t) (fun n => σ (g s n)) := fun s => by
      unfold TateSeriesEval
      rw [(summable_const_mul_pow C.toLr h1K hz (hg s)).map_tsum ψ hψcont]
      congr 1; funext n
      rw [map_mul, map_pow, hψC, hψz]
    have h2 : y = ∑ s, TateSeriesEval C.toLr (X.ex M.t) (fun n => σ (g s n)) * X.ex (e s) := by
      conv_lhs => rw [← hψy, hyg]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, hψT, hψex, hfix σ hσ s]
    have hdt : ∀ s, Tendsto ((fun s n => g s n - σ (g s n)) s) atTop (nhds 0) := fun s => by
      have := (hg s).sub (hσg s); rwa [sub_zero] at this
    have h0 : ∑ s, (∑' n, C.c ((fun s n => g s n - σ (g s n)) s n) * X.ex M.t ^ n) * X.ex (e s) = 0 := by
      have : ∀ s, (∑' n, C.c ((fun s n => g s n - σ (g s n)) s n) * X.ex M.t ^ n) =
          TateSeriesEval C.toLr (X.ex M.t) (g s) - TateSeriesEval C.toLr (X.ex M.t) (fun n => σ (g s n)) :=
        fun s => tateSeriesEval_sub C.toLr h1K hz (hg s) (hσg s)
      simp_rw [this, sub_mul, Finset.sum_sub_distrib, ← hyg, ← h2, sub_self]
    have := hU l Ω κ F b M k r D K τ C X N e he hind _ hdt h0
    intro s n
    have h3 := congrFun (congrFun this s) n
    simp only [Pi.zero_apply] at h3
    exact (sub_eq_zero.1 h3).symm
  intro s n
  exact ax_mem_of_fixed k₂ _ fun σ hσ => hfx σ hσ s n
end
end PadicSections.G.LocalCurveModels
