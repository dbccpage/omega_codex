import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Statement

namespace AbsoluteGrothendieck.LocalLinesDensityOne
noncomputable section

def Geo (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] :
    Subgroup (Ω ≃ₐ[RatFunc K] Ω) where
  carrier := {γ | ∀ z : Ω, IsAlgebraic K z → γ z = z}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb z hz => by rw [AlgEquiv.mul_apply, hb z hz, ha z hz]
  inv_mem' := fun {a} ha z hz => by
    have h : a⁻¹ (a z) = z := a.symm_apply_apply z
    rwa [ha z hz] at h

def Kum_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (n : ℕ) (y : Fin n → K) (M : ℕ+) (ζ : Ω)
    (χ : (Ω ≃ₐ[RatFunc K] Ω) → ZMod M) (r : Fin n → Ω) (ν : Fin n → (Ω ≃ₐ[RatFunc K] Ω))
    (O : Fin n → ValuationSubring Ω), Function.Injective y → IsPrimitiveRoot ζ (M : ℕ) → IsCharacterModOn (Geo K Ω) M χ →
    (∀ (O' : ValuationSubring Ω) (a : Ω), IsPlaceOverPoint K O' a → (∀ c : Fin n, a ≠ algebraMap K Ω (y c)) →
      ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O' γ → χ γ = 0) →
    (∀ c : Fin n, IsPlaceOverPoint K (O c) (algebraMap K Ω (y c)) ∧ Ine K (O c) (ν c) ∧
      r c ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c) ∧ ν c (r c) = ζ * r c) →
    ∀ γ ∈ Geo K Ω, γ (∏ c : Fin n, r c ^ (χ (ν c)).val) = ζ ^ (χ γ).val * ∏ c : Fin n, r c ^ (χ (ν c)).val
def Dec_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (b : K)
    (τ : Ω ≃ₐ[RatFunc K] Ω), IsPlaceOverPoint K O (algebraMap K Ω b) →
    ∃ δ : Ω ≃ₐ[RatFunc K] Ω, (∀ z : Ω, z ∈ O ↔ δ z ∈ O) ∧ ∀ z : Ω, IsAlgebraic K z → δ z = τ z
def Pui_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (a : Ω)
    (ν : Ω ≃ₐ[RatFunc K] Ω) (ζ : ℕ+ → Ω), IsPlaceOverPoint K O a → Ine K O ν → (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) →
    (∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - a → ν r = ζ M * r) →
    ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ ↔ γ ∈ ClosedCyclicSubgroup₂ ν

end
end AbsoluteGrothendieck.LocalLinesDensityOne
