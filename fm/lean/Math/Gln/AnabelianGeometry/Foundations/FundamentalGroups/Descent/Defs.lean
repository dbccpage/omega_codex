import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData

namespace PadicSections
namespace G
namespace DatumProjection

open LabelledGroupData

def groupFrattiniSeries (G : Type) [Group G] (l : ℕ) : ℕ → Subgroup G
  | 0 => ⊤
  | j + 1 => Subgroup.normalClosure ({x | ∃ y ∈ groupFrattiniSeries G l j, x = y ^ l} ∪
      {x | ∃ a ∈ groupFrattiniSeries G l j, ∃ c ∈ groupFrattiniSeries G l j, x = a * c * a⁻¹ * c⁻¹})

def stabilizerNormalClosure {Q : Type} [Group Q] (D : Dat Q) (i : ℕ) : Subgroup D.Gp :=
  Subgroup.normalClosure (⋃ H ∈ D.stab i, (H : Set D.Gp))

variable {Q : Type} [Group Q]

structure Down (D₁ D₀ : Dat Q) (π : D₁.Gp →* D₀.Gp) (K : Subgroup D₁.Gp) (Old : Set ℕ) : Prop where
  onto : Function.Surjective π
  ker : π.ker = K
  stab : ∀ i ∈ Old, ∀ H : Subgroup D₀.Gp, H ∈ D₀.stab i ↔ ∃ H₁ ∈ D₁.stab i, H = H₁.map π
  stabNew : ∀ i ∉ Old, D₀.stab i = ∅
  can : ∀ i ∈ Old, ∀ y : D₀.Gp, y ∈ D₀.can i ↔ ∃ x ∈ D₁.can i, y = π x
  canNew : ∀ i ∉ Old, D₀.can i = ∅
  nu : ∀ x, D₀.nu (π x) = D₁.nu x
  rk : ∀ H : Subgroup D₀.Gp, D₀.rk H = D₁.rk (H.comap π)

def IsoDescendsAlongProjections : Prop :=
  ∀ (Q : Type) [Group Q] (D₁ D₀ D₁' D₀' : Dat Q) (π : D₁.Gp →* D₀.Gp) (π' : D₁'.Gp →* D₀'.Gp)
    (K : Subgroup D₁.Gp) (K' : Subgroup D₁'.Gp) (Old : Set ℕ),
    Down D₁ D₀ π K Old → Down D₁' D₀' π' K' Old →
    ∀ e ∈ IsoSet D₁ D₁', K.map e.toMonoidHom = K' →
    ∃ e' ∈ IsoSet D₀ D₀', ∀ x, e' (π x) = π' (e x)

def FrattiniSeriesMapEquiv : Prop :=
  ∀ (G G' : Type) [Group G] [Group G'] (e : G ≃* G') (l j : ℕ),
    (groupFrattiniSeries G l j).map e.toMonoidHom = groupFrattiniSeries G' l j

def StabilizerNormalClosureMap : Prop :=
  ∀ (Q : Type) [Group Q] (D D' : Dat Q), ∀ e ∈ IsoSet D D', ∀ i,
    (stabilizerNormalClosure D i).map e.toMonoidHom = stabilizerNormalClosure D' i

end DatumProjection
end G
end PadicSections
