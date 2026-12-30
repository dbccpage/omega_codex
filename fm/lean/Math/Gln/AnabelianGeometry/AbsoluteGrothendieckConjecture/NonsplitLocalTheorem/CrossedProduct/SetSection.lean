import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement

namespace AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem compactSpace_open_padicGalois_subgroup (Γ : Subgroup (padicAbsGaloisGroup p)) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) : CompactSpace Γ :=
  isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen Γ hΓ).isCompact

def rdC (Γ : Subgroup (padicAbsGaloisGroup p)) : Set Γ := {σ | (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p}

def rdI {Γ : Subgroup (padicAbsGaloisGroup p)} (σ : rdC p Γ) : InertiaOfOpenSubgroup p Γ := ⟨⟨((σ : Γ) : padicAbsGaloisGroup p), σ.2⟩, (σ : Γ).2⟩

theorem isClosed_inertiaSet (Γ : Subgroup (padicAbsGaloisGroup p)) : IsClosed (rdC p Γ) :=
  (padicInertiaSubgroup_closed p).preimage continuous_subtype_val

theorem continuous_toInertia (Γ : Subgroup (padicAbsGaloisGroup p)) : Continuous (rdI p : rdC p Γ → InertiaOfOpenSubgroup p Γ) :=
  Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_subtype_val.comp continuous_subtype_val) _) _

theorem exists_continuous_section_extending_inertia (hS : Sec_Cut) {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ)
    (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π) (hsurj : Function.Surjective π)
    (s0 : InertiaOfOpenSubgroup p Γ →* E) (hs0c : Continuous s0)
    (hs0 : ∀ σ, ((π (s0 σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) :
    ∃ s : Γ → E, Continuous s ∧ (∀ σ, π (s σ) = σ) ∧ ∀ σ : rdC p Γ, s σ = s0 (rdI p σ) := by
  have := compactSpace_open_padicGalois_subgroup p Γ hΓ
  exact hS E Γ π (rdC p Γ) (fun c => s0 (rdI p c)) hπ hsurj (isClosed_inertiaSet p Γ)
    (hs0c.comp (continuous_toInertia p Γ)) (fun c => Subtype.ext (hs0 (rdI p c)))

theorem toInertia_one {Γ : Subgroup (padicAbsGaloisGroup p)} (h : (1 : Γ) ∈ rdC p Γ) : rdI p ⟨1, h⟩ = 1 := rfl

theorem toInertia_mul {Γ : Subgroup (padicAbsGaloisGroup p)} (σ τ : rdC p Γ) (h : (σ : Γ) * (τ : Γ) ∈ rdC p Γ) :
    rdI p ⟨(σ : Γ) * (τ : Γ), h⟩ = rdI p σ * rdI p τ := rfl

theorem one_mem_inertiaSet (Γ : Subgroup (padicAbsGaloisGroup p)) : (1 : Γ) ∈ rdC p Γ := (padicInertiaSubgroup p).one_mem

theorem mul_mem_inertiaSet {Γ : Subgroup (padicAbsGaloisGroup p)} (σ τ : rdC p Γ) : (σ : Γ) * (τ : Γ) ∈ rdC p Γ :=
  (padicInertiaSubgroup p).mul_mem σ.2 τ.2

end
end AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
