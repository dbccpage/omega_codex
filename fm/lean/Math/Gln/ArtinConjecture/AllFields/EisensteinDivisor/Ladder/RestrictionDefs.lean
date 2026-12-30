import Gln.ArtinConjecture.AllFields.GaloisPoints.Restriction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TowerDefs
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {n : ℕ} {R : Type} [CommRing R] (A : Set (Place p)) (S : F.Lev)

structure ResStep (ψ : F.G → ZMod p) (P : GPt F n R) (P' : GPt F' n R) : Prop where
  step : F.IsStep F' ψ
  restricts : Restricts F' (.std F A) P
  res : IsRes step.le (.std F A) P P'

structure Over [IsLocalRing R] (P : GPt F n R) (P' : GPt F' n R) : Prop where
  le : F' ≤ F
  pt : IsLocPt (.std F' A) (S.above le) P'
  t : P'.t = P.t
  x : ∀ g, P'.x g = P.x (Fld.res le g)
  η : ∀ (w : F'.Prime) (j : ℕ), p ^ j ∣ ramDeg w.place F F' → P'.ηIdeal w ≤ maximalIdeal R ^ j

inductive ResTo [IsLocalRing R] (P : GPt F n R) : ∀ F' : Fld E, GPt F' n R → Prop
  | refl : ResTo P F P
  | step {F₁ F₂ : Fld E} {P₁ : GPt F₁ n R} {P₂ : GPt F₂ n R} {ψ} :
      ResTo P F₁ P₁ → ResStep A ψ P₁ P₂ → Over A S P P₂ → ResTo P F₂ P₂

structure Still (P D : GPt F n R) : Prop where
  t : D.t = 0
  y : ∀ g, (D.x g).y = 0
  η : D.η = 0
  k : ∀ v, D.k v = 0 ∨ ∀ g ∈ Dec v, (P.x g).y = 1

structure IsMarked (P D : GPt F n R) (V : Option (Place p)) : Prop where
  t : D.t = 0
  thin : ∀ v, Wild v → ∃ g ∈ Dec v, F.σ g ≠ 0 ∧ (P.x g).y = 1 ∧ (D.x g).y = 0
  marked : ∀ v ∈ V, D.η (F.prime v) = 0 ∧ ∀ g : F.G, ↑g ∈ v.D → (D.x g).y = 0
  flag : ∀ v ∈ V, v ∈ pPlaces p → v = (F.prime v).place ∧ D.k (F.prime v) = 0

structure Sees (D : GPt F n R) (V : Option (Place p)) (F' : Fld E) : Prop where
  lift : ∀ g : F.G, (D.x g).y = 0 → ∃ g' ∈ F'.G, (g : 𝔾 p)⁻¹ * g' ∈ pKer S
  split : ∀ v ∈ V, v.Split F.G F'.G

end ArtinAllFields.EisensteinLadder
