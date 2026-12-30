import Gln.GaussianModel.Corollaries.Claims
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

namespace ModelCorollaries.Statement

open NumberField IsDedekindDomain Filter Topology
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Pointwise

variable {E : Type} [Field E] [NumberField E] (M : Type) [Field M] [NumberField M] [Algebra E M] [IsGalois E M]

theorem eventually_isConj_artin : ∀ᶠ v in cofinite, ∀ σ τ : Gal(M/E), IsArtin v σ → IsArtin v τ → IsConj σ τ := by
  have unramified (σ τ : Gal(M/E)) : ∀ᶠ v : HeightOneSpectrum (𝓞 E) in cofinite,
      ∀ w : Ideal (𝓞 M), w.LiesOver v.asIdeal → (∀ x, σ • x - τ • x ∈ w) → σ = τ := by
    by_cases! same : ∀ x : 𝓞 M, σ • x = τ • x
    · have := IsGaloisGroup.faithful (G := Gal(M/E)) (𝓞 E) (B := 𝓞 M)
      exact .of_forall fun _ _ _ _ => eq_of_smul_eq_smul same
    obtain ⟨x, ne⟩ := same
    have : (Ideal.span {σ • x - τ • x}).under (𝓞 E) ≠ ⊥ := Ideal.under_ne_bot _ (by simpa [sub_eq_zero])
    filter_upwards [(Ideal.finite_factors this).eventually_cofinite_notMem] with v out w lies m
    exact (out (Ideal.dvd_iff_le.2 (lies.1 ▸ Ideal.comap_mono ((w.span_singleton_le_iff_mem).2 (m x))))).elim
  filter_upwards [eventually_all.2 fun σ => eventually_all.2 (unramified σ)] with v h σ τ ⟨w, _, _, a⟩ ⟨w', _, lies, b⟩
  obtain ⟨g, e⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w w' Gal(M/E)
  refine isConj_iff.2 ⟨g, h _ _ w' lies fun x => ?_⟩
  simpa [smul_sub, mul_smul] using sub_mem (e.le (Ideal.smul_mem_pointwise_smul g _ _ (a (g⁻¹ • x)))) (b x)

variable {M}

theorem Galois.eventually_fixes (j : M →+* Qbar) : ∀ᶠ σ : GalQ in 𝓝 1, ∀ x, σ (j x) = j x := by
  let b := Module.finBasis ℚ M
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : ∀ᶠ σ : GalQ in 𝓝 1, ∀ i, σ (j (b i)) = j (b i) := eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := ℚ) (j (b i))).mem_nhds rfl
  refine this.mono fun σ h x => ?_
  rw [← b.sum_repr x]
  simp only [map_sum, map_rat_smul, h]

theorem Galois.exists_restriction {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (j : M →+* Qbar) (γ : H →ₜ* GalQ)
    (fixes : ∀ z x, γ z (j (algebraMap E M x)) = j (algebraMap E M x)) : ∃ ρ : H →ₜ* Gal(M/E), ∀ z x, j (ρ z x) = γ z (j x) := by
  have each (z) : ∃ τ : Gal(M/E), ∀ x, j (τ x) = γ z (j x) := by
    let _ := j.toAlgebra
    let _ := (j.comp (algebraMap E M)).toAlgebra
    have : IsScalarTower E M Qbar := .of_algebraMap_eq' rfl
    exact ⟨_, (AlgEquiv.ofRingEquiv (R := E) (f := (γ z).toRingEquiv) (fixes z)).restrictNormal_commutes M⟩
  choose r e using each
  let ρ : H →* Gal(M/E) := .mk' r fun a b => AlgEquiv.ext fun x => j.injective (by simp [e])
  refine ⟨⟨ρ, continuous_of_continuousAt_one ρ (EventuallyEq.continuousAt (y := 1) ?_)⟩, e⟩
  filter_upwards [(γ.continuous.tendsto' 1 1 (map_one γ)).eventually (eventually_fixes j)] with z h
  exact AlgEquiv.ext fun x => j.injective ((e z x).trans (h x))

end ModelCorollaries.Statement
