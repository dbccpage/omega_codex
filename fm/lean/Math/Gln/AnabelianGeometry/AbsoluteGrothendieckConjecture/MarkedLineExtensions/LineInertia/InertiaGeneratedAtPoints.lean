import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaGenerated

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem inertia_generated_at_finite_point : Pui_Cut := by
  intro K _ _ Ω _ _ _ _ _ O a ν ζ hO hν hζ hνr γ
  obtain ⟨a', rfl, hne, -, hu⟩ := ge_at hO
  exact inertia_iff_mem_closedCyclic hO.2.1 hne hu hν hζ (fun M r hr ↦ hνr M r (by rw [hr, algebraMap_xm_eq_X_sub])) γ

theorem inertia_iff_mem_closedCyclic_at_infinity : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω)
    (ν : Ω ≃ₐ[RatFunc K] Ω) (ζ : ℕ+ → Ω),
    ((∀ c : K, algebraMap K Ω c ∈ O) ∧ algebraMap (RatFunc K) Ω RatFunc.X ∉ O) → Ine K O ν →
    (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) →
    (∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → ν r = ζ M * r) →
    ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ ↔ γ ∈ ClosedCyclicSubgroup₂ ν := by
  intro K _ _ Ω _ _ _ _ _ O ν ζ hO hν hζ hνr γ
  obtain ⟨hne, hu⟩ := ge_inf hO.1 hO.2
  exact inertia_iff_mem_closedCyclic hO.1 hne hu hν hζ (fun M r hr ↦ hνr M r (by rw [hr, map_inv₀, ge_phi_X])) γ

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
