import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OuterActionOfCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedQuotientStatement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
section
variable (p : ℕ) (P : Set ℕ) {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (𝓘 : Set (Set Q)) {k κ : Type} [Field k] [Field κ] [Algebra k κ]
def IsHyperbolicCurveProGroup {Ω : Type} [Field Ω] [Algebra k Ω] (M : IntermediateField k Ω) (C : Set (ValuationSubring M)) (h : Ge M →* Q) : Prop :=
  Cv M C ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = NuS M C P ∧ (∃ x y : Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M C {p}) ∧
    𝓘 = {H | ∃ V, IsPlaceTrivialOnConstants k V ∧ H = h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1}}
def IsHyperbolicCurveOuterAction (R : (κ ≃ₐ[k] κ) → (Q → Q) → Prop) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (M : IntermediateField k Ω) (C : _) (θ : κ →ₐ[k] Ω) (h : Ge M →* Q), IsHyperbolicCurveProGroup p P 𝓘 M C h ∧
    ∀ (s : Ω ≃ₐ[M] Ω) σ c, (∀ y, θ (σ y) = s (θ y)) → R σ c → ∃ q, ∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → h v = q * c (h u) * q⁻¹
def IsHyperbolicCurveArithmeticGroup (j : Q →* E) (π : E →* (κ ≃ₐ[k] κ)) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (M : IntermediateField k Ω) (C : _) (θ : κ →ₐ[k] Ω) (h : Ge M →* Q) (i : (Ω ≃ₐ[M] Ω) →* E), IsHyperbolicCurveProGroup p P 𝓘 M C h ∧
    Continuous i ∧ Function.Surjective i ∧ (∀ s, j (h s) = i s.1) ∧ ∀ s y, θ (π (i s) y) = s (θ y)
end
def ForAllHyperbolicExtensions (T : ∀ (_ : ℕ) (_ : Set ℕ) (Q E : Type) [Group Q] [Group E], Set (Set Q) → (Q →* E) → Subgroup E → Prop → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q E : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (𝓘 : Set (Set Q)) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) (V : ValuationSubring Ω) (k : IntermediateField K (algebraicClosure K Ω)),
    p ≠ 2 → p ∈ P → Cv F D → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ U, LiesOverPointOutsideDivisor D U → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) → (∀ e, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) → LiesOverPointOutsideDivisor D V → FiniteDimensional K k →
    (IsHyperbolicCurveOuterAction p P 𝓘 fun (σ : algebraicClosure K Ω ≃ₐ[k] algebraicClosure K Ω) c => ∃ e, (∀ y, π e y ∈ V ↔ y ∈ V) ∧ (∀ y, (σ y : Ω) = π e y) ∧ ∀ q, j (c q) = e * j q * e⁻¹) →
    T p P Q E 𝓘 j ((Ge F).comap π) (IsHyperbolicCurveArithmeticGroup p P 𝓘 j π)
def HyperbolicOneFibreCriterion : Prop := ForAllHyperbolicExtensions fun _ _ _ _ _ _ _ _ _ c => c
def MM : Prop := ∀ (q : ℕ) (P₀ : Set ℕ), q.Prime → q ≠ 2 → q ∈ P₀ → ¬ ForAllHyperbolicExtensions fun p P _ _ _ _ 𝓘 j G _ => p = q → P = P₀ → ∀ x ∈ ⋃₀ 𝓘, x ≠ 1 → ∀ e ∈ G, ∃ u, ∀ y, e * j y * e⁻¹ = j (u * y * u⁻¹)
end ProPGrothendieck.SurfaceActionLimitTower
