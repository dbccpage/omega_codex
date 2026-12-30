import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaOnRoots

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem ge_inf {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O)
    (hX : algebraMap (RatFunc K) Ω RatFunc.X ∉ O) :
    ∃ hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤, IsUnif (pl O hK hne) (RatFunc.X⁻¹) := by
  have hXc : (RatFunc.X : RatFunc (AA K Ω)) ∉ O.comap (algebraMap (RatFunc (AA K Ω)) Ω) := by
    rw [ValuationSubring.mem_comap, ge_phi_X]; exact hX
  have hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤ := fun e ↦ hXc (by rw [e]; trivial)
  refine ⟨hne, isUnif_of_ord _ ?_⟩
  have hlt : ord (pl O hK hne) (RatFunc.X : RatFunc (AA K Ω)) < 0 :=
    not_le.1 fun h ↦ hXc ((mem_iff_ord (pl O hK hne) _).2 h)
  rw [ord_inv, (in_pole hlt).1]; rfl

theorem inertia_iota_of_stabilizes {O : ValuationSubring Ω} {γ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω} (h : ∀ z, z ∈ O ↔ γ z ∈ O) :
    Ine K O (iota K Ω γ) := ⟨ge_iota_geo γ, h⟩

theorem exists_inertia_root_X_sub_eq_mul : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (a : Ω) (M : ℕ+) (ζ : Ω),
    IsPlaceOverPoint K O a → IsPrimitiveRoot ζ (M : ℕ) → ∃ ν : Ω ≃ₐ[RatFunc K] Ω, Ine K O ν ∧
      ∀ r : Ω, r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - a → ν r = ζ * r := by
  intro K _ _ Ω _ _ _ _ _ O a M ζ hO hζ
  obtain ⟨a', rfl, hne, -, hu⟩ := ge_at hO
  obtain ⟨γ, hγO, hγr⟩ := exists_stabiliser_root_eq_mul_primitiveRoot hO.2.1 hne hu M.pos hζ
  exact ⟨iota K Ω γ, inertia_iota_of_stabilizes hγO, fun r hr ↦ hγr r (by rw [algebraMap_xm_eq_X_sub]; exact hr)⟩

theorem exists_inertia_root_X_inv_eq_mul : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (M : ℕ+) (ζ : Ω),
    ((∀ c : K, algebraMap K Ω c ∈ O) ∧ algebraMap (RatFunc K) Ω RatFunc.X ∉ O) → IsPrimitiveRoot ζ (M : ℕ) →
    ∃ ν : Ω ≃ₐ[RatFunc K] Ω, Ine K O ν ∧
      ∀ r : Ω, r ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → ν r = ζ * r := by
  intro K _ _ Ω _ _ _ _ _ O M ζ hO hζ
  obtain ⟨hne, hu⟩ := ge_inf hO.1 hO.2
  obtain ⟨γ, hγO, hγr⟩ := exists_stabiliser_root_eq_mul_primitiveRoot hO.1 hne hu M.pos hζ
  exact ⟨iota K Ω γ, inertia_iota_of_stabilizes hγO, fun r hr ↦ hγr r (by rw [map_inv₀, ge_phi_X]; exact hr)⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
