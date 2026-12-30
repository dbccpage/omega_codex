import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EquivariantHomTrace.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FiniteLevelTraceAlgebra

open PadicSections.G.ConjugationTraceFormula

def Stmt : Prop :=
  ∀ (A k : Type) [CommRing A] [IsDomain A] [CharZero A] [CommRing k] [Algebra A k]
    (G : Type) [Group G]
    (P N M : Type) [AddCommGroup P] [Module A P] [AddCommGroup N] [Module A N]
    [Module.Free A N] [Module.Finite A N]
    [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower A k M] [Module.Free k M] [Module.Finite k M]
    (Γ : Subgroup G) [Fintype Γ] (hΓ : Γ.Normal)
    (ρP : Representation A G P) (ρN : Representation A G N) (ρM : Representation k G M)
    (σ : G) (Q : ℕ) (n : Γ → ℕ), FreeOver Γ ρP →
    (∀ γ : Γ, LinearMap.trace A P (ρP (σ * γ)⁻¹) =
      LinearMap.trace A N (ρN (σ * γ)⁻¹) - 1 +
        (open Classical in if ∃ δ : Γ, (δ : G) * (σ * γ) * (δ : G)⁻¹ = σ
          then (Nat.card (centralizerIn₂ Γ (σ * γ)) : A) else 0)) →
    (∀ γ : Γ, (Q : A) * (1 - LinearMap.trace A N (ρN (σ * γ)⁻¹)) =
      (Nat.card (centralizerIn₂ Γ (σ * γ)) : A) * (n γ : A)) →
    ∀ S : Finset Γ, Reps Γ σ S →
      (Q : k) * (LinearMap.trace k M (ρM σ) - LinearMap.trace k _ (conjHom hΓ ρP ρM σ)) =
        ∑ s ∈ S, (n s : k) * LinearMap.trace k M (ρM (σ * s))

end FiniteLevelTraceAlgebra
end G
end PadicSections
