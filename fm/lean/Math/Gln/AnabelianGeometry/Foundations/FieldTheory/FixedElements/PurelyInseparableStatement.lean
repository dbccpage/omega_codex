import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def FixedElementHasPowerInField : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (F L : IntermediateField K Ω) (z : Ω),
    k0 K k Ω ≤ F → F ≤ L → z ∈ L → Algebra.trdeg K L < Cardinal.aleph0 →
    (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ F, σ c = c) → σ z = z) → ∃ e : ℕ, z ^ p ^ e ∈ F

end PadicSections.G.Mv
