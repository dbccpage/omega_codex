import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.Defs

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def crossedHomAtFiniteLevel : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (Φ : Type) [Group Φ] [TopologicalSpace Φ]
    [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ]
    (g : ℕ) (s : ProPSurfaceGroupDuality.Gen g 0 → G) (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (pr : Φ →* G) (N U : Subgroup G) (c : ℕ)
    (P : Type) [AddCommGroup P] [Finite P] [DistribMulAction Φ P] (γ : Φ → P),
    Cvr p s x pr → N.Normal → IsClosed (N : Set G) → IsOpen (U : Set G) → N ≤ U → BB p N c →
    (∃ k : ℕ, ∀ a : P, p ^ k • a = 0) → (∀ v ∈ U.comap pr, ∀ a : P, v • a = a) →
    IsLocallyConstant (fun r : N.comap pr => γ r) →
    (∀ r ∈ N.comap pr, ∀ r' ∈ N.comap pr, γ (r * r') = γ r + γ r') →
    (∀ y : Φ, ∀ r ∈ N.comap pr, γ (y * r * y⁻¹) = y • γ r) →
    ∃ T : Φ → P, IsLocallyConstant T ∧ (∀ y z : Φ, T (y * z) = T y + y • T z) ∧
      ∀ r ∈ N.comap pr, p ^ c • γ r - T r ∈ AddSubgroup.closure (Set.range fun y : Φ => y • γ (ProPSurfaceGroupDuality.surfaceRelator₄ x))

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ]

def isContinuousCrossedHomToFun (C : Φ → Φ → ℤ_[p]) : Prop :=
  (∀ q : Φ, Continuous fun y : Φ => C y q) ∧ (∀ y z q : Φ, C (y * z) q = C y q + C z (y⁻¹ * q))

def functionalsComeFromCrossedHoms (R : Subgroup Φ) (V : ℕ → Subgroup Φ) (L : Φ → (Φ → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]) : Prop :=
  ∀ (i : ℕ) (y : Φ), ∃ C : Φ → Φ → ℤ_[p], isContinuousCrossedHomToFun p C ∧ (∀ z q : Φ, ∀ v ∈ V i, C z (q * v) = C z q) ∧
    ∀ r ∈ R, ∀ q : Φ, C r q = L r fun t : Φ => cosetIndicator₂ p (V i) y (t⁻¹ * q) - cosetIndicator₂ p (V i) 1 (t⁻¹ * q)
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
