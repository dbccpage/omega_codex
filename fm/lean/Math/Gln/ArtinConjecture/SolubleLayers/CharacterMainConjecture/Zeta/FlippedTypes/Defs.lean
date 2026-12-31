import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Types
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardData

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip
open Z PadicHodge Rec
variable {p : ℕ} [Fact p.Prime]

variable (p) in
structure Leg : Type 1 where
  K : IntermediateField ℚ_[p] (PadicAlgCl p)
  [fin : FiniteDimensional ℚ_[p] K]
  𝒢 : Type
  [group : CommGroup 𝒢] [top : TopologicalSpace 𝒢] [zp : IsFiniteZpModule p 𝒢]
  A : Ab K 𝒢
  U : Unif p K
  m : ℕ
  G : Cover p K (Fin m)
  s : Fin m → Γ p
  v : G.X
  base : G.IsBase (Rec.emb K ∘ s) v
  ind : ∃ f r b r₀, G.IsInd f r b ∧ ∀ τ, τ ∈ Set.range (Rec.emb K ∘ s) ↔ r τ ≡ r₀ [MOD f]

attribute [instance] Leg.fin Leg.group Leg.top Leg.zp

namespace Leg
variable (L : Leg p)

def Crit (χ : Rec.Char p L.𝒢) (k : Emb p L.K → ℤ) : Prop :=
  HasIntegerWeights (χ.on L.A.art) k ∧ ∀ τ, 1 ≤ k τ ↔ τ ∈ Set.range (Rec.emb L.K ∘ L.s)

def vec (z : P.Roots p) (χ : Rec.Char p L.𝒢) (k : Emb p L.K → ℤ) (j : ℤ) : M p (Fin L.m) :=
  χ.on L.A.art (L.U.π ^ j) • L.G.act (L.U.π ^ j) (L.G.bracket z (Rec.emb L.K ∘ L.s) L.v (onUnits (smooth (χ.on L.A.art) k)) k)

structure IsAt {B : Base p} (t : Typ B) (star : Bool) (G : Subgroup GQ) (g : GQ) : Prop where
  field : ∀ s, s ∈ L.K.fixingSubgroup ↔ B.loc g s ∈ G
  type : ∀ s, Rec.emb L.K s ∈ Set.range (Rec.emb L.K ∘ L.s) ↔ (g * B.loc g s ∈ t.Φ ↔ B.inducedPlace g ∉ B.P star)

structure IsCoc (h : Γ p → Iwasawa ℤ_[p] L.𝒢) : Prop where
  mul : ∀ a b : L.K.fixingSubgroup, h (a * b) = h a + Iwasawa.of ℤ_[p] (L.A.gal a) * h b
  cont : ∀ n : ℕ, IsLocallyConstant fun a : L.K.fixingSubgroup => Ideal.Quotient.mk (Ideal.jacobson ⊥ ^ n) (h a)

end Leg

def pair {ι R : Type} [Fintype ι] [NormedField R] [Algebra ℂ_[p] R] {m : ι → ℕ} (μ : (∀ i, Rec.Pole p (Fin (m i))) → R)
    (α : ∀ i, M p (Fin (m i))) : R := ∑' a, (∏ i, α i (a i)) • μ a

def IsFlip {B : Base p} (t : Typ B) (star : Bool) : Prop :=
  B.IsStd ∧ ∃ (F : Z.Flip B) (τ : GQ), F.IsStd ∧ F.Induces τ ∧ t = if star then (Typ.flip F τ).bar else .flip F τ

end ArtinSoluble.C.Zeta.Flip
