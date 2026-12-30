import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Boundary
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q : Marked p}
  {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {Z : Zeta Y C} {𝒯 𝒯' : Torus Y L} {η : L.G →* (Qp p)ˣ}

variable (Z)

def Torus.Katz (𝒯 : Torus Y L) : Prop := ∀ (R : Type) [CommRing R] [Algebra 𝒯.Λ R], (∀ r ∉ 𝒯.𝔔, IsUnit (algebraMap _ R r)) →
  ∀ E ∈ ({D.E, D.E.star} : Set _), (𝒯.U (algebraMap _ R)).selmerDetIdeal 𝒯.Λ 𝒯.S (𝒯.S \ E.P) = ⊤

variable (Y) in
def KatzTorusEnlargement : Prop := ∀ L (𝒯 : Torus Y L), 𝒯.Full → ∃ 𝒯', 𝒯.TorusEnlargement 𝒯' ∧ ∀ 𝒯'', 𝒯'.TorusEnlargement 𝒯'' →
  ∀ L' (h : L.Abelian L'), UnramOutside L.K L'.K (pPlaces p) → (𝒯''.res h.1).Katz

def SpanningTorusLayerExistence : Prop := ∀ L (𝒯 : Torus Y L), 𝒯.Full → 𝒯.Spans → ∀ B q, Y.Probes L (insert q B) → q ∉ B → Odd B.card → ∀ m : ℕ,
  ∃ (L' : D.TotallyRealLayer) (h : L.Abelian L'), (∀ g, g ∈ L'.K ↔ g ∈ L.K ∧ (p : ℤ_[p]) ^ m ∣ eps p g - 1) ∧ UnramOutside L.K L'.K (pPlaces p) ∧
  ∃ (𝒯' : Torus Y L) (B' : _) (s : Seq Y), 𝒯.TorusEnlargement 𝒯' ∧ (𝒯'.res h.1).Full ∧ Y.Above L L' B B' ∧ s.Generic ∧
    (Val p C).valuation ((Z.flat (𝒯'.res h.1) s 1).raw 𝒯'.S (insert q B')) = 1

structure Torus.Clean (𝒯 : Torus Y L) (ξ : P.Chars p (Fin 𝒯.k)) (η : L.G →* (Qp p)ˣ) : Prop where
  scalar : ¬ IsOfFinOrder (𝒯.twist ξ 𝒯.σ)
  regular : L.Regular ((Y.rep L Y.x₀.toRingHom).twist (𝒯.twist ξ * η)) (𝒯.S ∪ L.ram η)

def CleanTwistIsGalois : Prop := ∀ L (𝒯 : Torus Y L) τ, ∀ ξ ∈ 𝒯.X τ, ∀ η, L.IsReal η → 𝒯.Clean ξ η → ∃ u ≠ 0,
  (Z.sys L τ Y.x₀ (𝒯.twist ξ * η)).IsGalois (𝒯.S ∪ L.ram η) 𝒯.Lines ((Y.rep L Y.x₀.toRingHom).twist (𝒯.twist ξ * η)) (algebraMap _ C) u

def NontrivialRealTwistGalois : Prop := ∀ L (𝒯 : Torus Y L) τ, ∀ ξ ∈ 𝒯.X τ, ∀ η ≠ 1, L.IsReal η → 𝒯.Clean ξ η → ∀ B, Y.Probes L B →
  ∃ (𝒯' : Torus Y L) (h : 𝒯.TorusEnlargement 𝒯') (κ : P.Chars p (Fin 𝒯'.k)), (∀ i : Fin 𝒯'.k, i < 𝒯.k → P.coord κ i = 0) ∧
    (Z.sys L τ Y.x₀ (𝒯'.twist (ξ.comp (Torus.first h.le.k) * κ) * η)).raw (𝒯'.S ∪ L.ram η) B ≠ 0

def GenericSequenceStatement : Prop := ∀ L (𝒯 : Torus Y L) (s : Seq Y) (m : ℕ), 𝒯.Full → 𝒯.Katz → s.Generic → 0 < m →
  (∀ g ∈ L.K, (p : ℤ_[p]) ^ m ∣ eps p g - 1) → ∀ [Algebra 𝒯.Λ (Val p C)], Z.IsBd 𝒯 s (algebraMap _ _) →
  ∀ B W, Y.Probes L (B ∪ W) → Disjoint B W → Odd B.card →
  ∃ u : (Val p C)ˣ, ∃ a ∈ (𝒯.U (algebraMap _ (Val p C))).cocycles 𝒯.Λ (lev L.K 𝒯.S B), ∀ q ∈ W, ∃ d : Val p C,
    (Z.flat 𝒯 s 1).raw 𝒯.S (insert q B) = d ∧ (p : Val p C) ^ m ∣ 𝒯.ν (algebraMap _ _) q a ^ 2 - u * d ^ 2

def SpanningTorusRelation : Prop := ∀ L (𝒯 : Torus Y L), 𝒯.Full → 𝒯.Spans → ∀ B W, Odd B.card → (∀ q ∈ W, Y.Probes L (insert q B) ∧ q ∉ B) →
  ∀ b : Marked p → 𝒯.Λ, (∀ (R : Type) [CommRing R] (f : 𝒯.Λ →+* R), (∀ r ∉ 𝒯.𝔔, IsUnit (f r)) → 𝒯.Rel f B W (f ∘ b)) →
  ∀ (A : Y.Jet) τ, ∀ ξ ∈ 𝒯.X τ, ∀ f, 𝒯.IsPoint f A.x (fun g => algebraMap (Qp p) _ (ξ g)) →
    ∑ q ∈ W, f (b q) • (Z.jet L τ A (𝒯.twist ξ)).raw 𝒯.S (insert q B) ^ 2 = 0

end ArtinSoluble.D
