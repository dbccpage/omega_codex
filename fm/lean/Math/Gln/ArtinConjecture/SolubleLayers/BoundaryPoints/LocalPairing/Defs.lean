import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Propositions
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingDefs
noncomputable section
namespace ArtinSoluble.D.Tests
open Lines Matrix Filter
open PadicHodge (Qp Γ)
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {B W : Finset (Marked p)} {q : Marked p}
  {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {Z : Zeta Y C} {𝒯 𝒯' : Torus Y L} {τ : ZMod D.f}
  {ξ : P.Chars p (Fin 𝒯.k)} {μ : Γ p → (Qp p)ˣ}
variable {R : Type} [CommRing R]

variable (L) in
def atW {X : Type} (α : Γ p → X) (g : Tate.Loc L.K.toSubgroup D.w) : X := α (Function.invFun D.loc g)

def dual (β : Matrix (ZMod p) (ZMod p) R) (a : L.G → ZMod p → R) (g : L.G) : ZMod p → R := β *ᵥ a (L.isConj.θ g)

def localTatePairing (A : Type) [CommRing A] [Algebra A R] (β : Matrix (ZMod p) (ZMod p) R) (α : Γ p → ZMod p → R)
    (a : L.G → ZMod p → R) : R := Tate.pair A (atW L α) (Tate.loc D.w (dual β a))

variable (Y) in
def nu (U : MatRep L.G (ZMod p) R) (β : Matrix (ZMod p) (ZMod p) R) (q : Marked p) (a : L.G → ZMod p → R) : R :=
  a (inK _ q.φ) ⬝ᵥ Y.nu U β q *ᵥ a (inK _ q.φ)

variable (Y L μ) in
def Permitted : Prop := P.AlwaysGeneric (L.H 1) (P.twist (P.ofMatrix Y.vert.mat) μ)

variable (𝒯 τ μ) in
def fibre : Set (P.Chars p (Fin 𝒯.k)) := {ξ | ξ ∈ 𝒯.X τ ∧ Set.EqOn (𝒯.twist ξ ∘ L.loc 1) μ (L.H 1)}

variable (𝒯 ξ) in
abbrev seed : MatRep L.G (ZMod p) (Qp p) := (Y.rep L Y.x₀.toRingHom).twist (𝒯.twist ξ)

variable (Z 𝒯 τ ξ) in
structure IsPower (B : Finset (Marked p)) (u : C) (s : L.G → ZMod p → Qp p) : Prop where
  mem : s ∈ (seed 𝒯 ξ).cocycles ℤ_[p] (lev L.K 𝒯.S B)
  eq : ∀ q, Y.Probes L (insert q B) → q ∉ B →
    (Z.sys L τ Y.x₀ (𝒯.twist ξ)).raw 𝒯.S (insert q B) ^ 2 = nu Y (seed 𝒯 ξ) (Y.polAt Y.x₀.toRingHom) q s ^ 2 • u

end ArtinSoluble.D.Tests
