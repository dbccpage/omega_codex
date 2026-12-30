import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.UltrametricStatement

open Filter Topology
open scoped NNReal ENNReal

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices

section Mat

variable {S : Type} [NormedCommRing S] {I : Type}

def isNullColMatrix (a : I → I → S) : Prop :=
  (∃ C : ℝ, ∀ i j, ‖a i j‖ ≤ C) ∧ ∀ j, Tendsto (fun i => a i j) cofinite (𝓝 0)

noncomputable def tsumMatrixMul (a b : I → I → S) : I → I → S :=
  fun i j => ∑' k, a i k * b k j

open Classical in
noncomputable def infiniteIdentityMatrix : I → I → S :=
  fun i j => if i = j then 1 else 0

noncomputable def matrixSupNorm (a : I → I → S) : ℝ :=
  ⨆ i, ⨆ j, ‖a i j‖

end Mat

def NullColNearOneCocycleCoboundary : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    (S : Type) [NormedCommRing S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
    [MulSemiringAction G S] (I : Type) [Nonempty I] (C₁ ε : ℝ) (U : G → I → I → S),
    (∀ (g : G) (x : S), ‖g • x‖ = ‖x‖) →
    (∀ H : Subgroup G, IsOpen (H : Set G) → H.Normal →
      ∃ α : S, (∀ h ∈ H, h • α = α) ∧ ‖α‖ ≤ C₁ ∧
        ∃ Q : Finset G, (∀ g : G, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H) ∧ ∑ q ∈ Q, q • α = 1) →
    (∀ σ, isNullColMatrix (U σ)) →
    (∀ σ₀ : G, ∀ δ > 0, ∀ᶠ σ in 𝓝 σ₀, matrixSupNorm (U σ - U σ₀) < δ) →
    (∀ σ τ, U (σ * τ) = tsumMatrixMul (U σ) (fun i j => σ • U τ i j)) →
    (∀ σ, matrixSupNorm (U σ - infiniteIdentityMatrix) ≤ ε) →
    0 ≤ ε → C₁ * ε < 1 →
    ∃ B B' : I → I → S, isNullColMatrix B ∧ isNullColMatrix B' ∧
      tsumMatrixMul B B' = infiniteIdentityMatrix ∧ tsumMatrixMul B' B = infiniteIdentityMatrix ∧
      matrixSupNorm (B - infiniteIdentityMatrix) ≤ C₁ * ε ∧
      ∀ σ, U σ = tsumMatrixMul B (fun i j => σ • B' i j)

def nullColProjectionDescent : Prop :=
  ∀ (S : Type) [NormedCommRing S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
    (I : Type) [Nonempty I] (γ : S ≃+* S) (Sm : Subring S) (R : S →+ S) (C₂ C₃ β : ℝ)
    (U : I → I → S),
    (∀ x, ‖γ x‖ = ‖x‖) → IsClosed (Sm : Set S) →
    (∀ x, R x ∈ Sm) → (∀ x, ‖R x‖ ≤ C₂ * ‖x‖) →
    (∀ x, ∃ V, x - R x = V - γ V ∧ ‖V‖ ≤ C₂ * C₃ * ‖x‖) →
    1 ≤ C₂ → 1 ≤ C₃ → 0 ≤ β → C₂ ^ 2 * C₃ ^ 2 * β < 1 →
    isNullColMatrix U → matrixSupNorm (U - infiniteIdentityMatrix) ≤ β →
    ∃ X Y : I → I → S, isNullColMatrix X ∧ matrixSupNorm X ≤ C₂ * C₃ * β ∧
      (∃ X' : I → I → S, isNullColMatrix X' ∧ tsumMatrixMul ((infiniteIdentityMatrix : I → I → S) + X) X' = infiniteIdentityMatrix ∧
        tsumMatrixMul X' ((infiniteIdentityMatrix : I → I → S) + X) = infiniteIdentityMatrix) ∧
      isNullColMatrix Y ∧ (∀ i j, Y i j ∈ Sm) ∧
      tsumMatrixMul ((infiniteIdentityMatrix : I → I → S) + X) Y = tsumMatrixMul U (fun i j => γ (((infiniteIdentityMatrix : I → I → S) + X) i j)) ∧
      matrixSupNorm (Y - infiniteIdentityMatrix) ≤ C₂ * β

def TopNilpotentVectorProjectionZero : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] (T P : X →+ X) (C r s K : ℝ) (v : X),
    (∀ x, ‖P x‖ ≤ C * ‖x‖) → (∀ x, P (P x) = P x) → (∀ x, P (T x) = T (P x)) →
    (∀ x, P x = x → ‖x‖ ≤ r * ‖T x‖) →
    0 ≤ r → 0 ≤ s → r * s < 1 →
    (∀ i : ℕ, ‖(⇑T)^[i] v‖ ≤ K * s ^ i) → P v = 0

def wittAbsMultiplicative : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [CharP L p] [PerfectRing L p]
    (v : Valuation L ℝ≥0) (n : ℕ) (x y : WittVector p L),
    x ∈ AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity.AA v → y ∈ AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity.AA v →
    AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity.wAbs v n (x * y) = AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity.wAbs v n x * AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity.wAbs v n y

end AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices
