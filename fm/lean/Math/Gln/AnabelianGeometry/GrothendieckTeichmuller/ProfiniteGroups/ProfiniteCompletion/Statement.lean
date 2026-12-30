import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

def Iso : Prop := ∀ j : Qb →+* ℂ, (∃ π, Mark j π) ∧ ∀ π, Mark j π → ∃ s : (Qb ≃ₐ[ℚ] Qb) → ProfiniteInt₃ × F2,
  Set.BijOn s Set.univ {p | IsGrothendieckTeichmullerPair p.1 p.2} ∧ (∀ σ, Ind π σ (act (s σ).1 (s σ).2)) ∧ Continuous s ∧
  (∀ σ τ, act (s (σ * τ)).1 (s (σ * τ)).2 = (act (s σ).1 (s σ).2).comp (act (s τ).1 (s τ).2)) ∧
  ∀ σ (N k : ℕ) (z : Qb), 0 < N → z ^ N = 1 →
    (∃ w : ProfiniteInt₃, (s σ).1 = Hat.of (Multiplicative.ofAdd (k : ℤ)) * w ^ N) → σ z = z ^ (2 * k + 1)

end PadicSections.GrothendieckTeichmullerTheory
