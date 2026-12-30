import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.PointCoordinates
import Gln.AnabelianGeometry.Foundations.Statements.MarkedLines.Main
import Gln.AnabelianGeometry.Foundations.Statements.OrbifoldLevels.InductiveStep
import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

namespace PadicSections
namespace G
namespace Sa

open B HR AffineCurveCorrespondences PuncturedLineSections Classical

noncomputable section

structure AmbientTower₂ (K : Type) [Field K] where
  T : Type
  [f : Field T]
  c : HE.Cl K →+* T
  X : Cv K
  s : X.G →* RingAut T
  nn : ValuationSubring T
attribute [instance] AmbientTower₂.f
structure MarkedLine₂ {K : Type} [Field K] (A : AmbientTower₂ K) where
  n : ℕ
  a : Fin n → Option (HE.Cl K)
  o : Fin n → ℕ
  M : Subfield A.T
  y : M
  j : M →+* MarkedLineTower 2 a
section
variable {K : Type} [Field K] (p : ℕ) {A : AmbientTower₂ K} (L L' : MarkedLine₂ A)
def AmbientTower₂.nz (A : AmbientTower₂ K) (g : A.X.G) : ValuationSubring A.T := A.nn.comap (A.s g).toRingHom
def AmbientTower₂.IsAdmissibleAmbient (A : AmbientTower₂ K) : Prop := FiniteDimensional K A.X.F ∧ A.X.S.Finite ∧ (∀ g x, A.s g (A.c x) = A.c (g.1 x)) ∧ (∀ f, IsOpen {g : A.X.G | A.s g f = f}) ∧ Gd A.X.F A.X.S (A.nn.comap A.c) ∧
  ∀ g : A.X.G, (A.nz g).comap A.c = A.nn.comap A.c → A.nz g = A.nn
def AmbientTower₂.ConstantAdjoinField (A : AmbientTower₂ K) (f : A.T) : Subfield A.T := Subfield.closure (Set.range A.c ∪ {f})
def AmbientTower₂.IsPlaceOverConstants₃ (A : AmbientTower₂ K) (P : ValuationSubring A.T) : Prop := P ≠ ⊤ ∧ ∀ x, A.c x ∈ P
def AmbientTower₂.HasValueAtPlace₇ (A : AmbientTower₂ K) (P : ValuationSubring A.T) (f : A.T) (v : Option (HE.Cl K)) : Prop := v.elim (f ∉ P) fun x => P.valuation (f - A.c x) < 1
def MarkedLine₂.B : Prop := 3 ≤ L.n ∧ PtNorm L.a ∧ (∀ i, ∃ e ≥ 1, L.o i = 2 ^ e) ∧ (2 : ℚ) < ∑ i, (1 - 1 / (L.o i : ℚ)) ∧ L.j L.y = tM 2 L.a ∧ (∀ x, ∃ h : A.c x ∈ L.M, L.j ⟨_, h⟩ = cM 2 L.a x) ∧
  (∀ z, z ∈ L.j.range ↔ ∀ σ ∈ OrbifoldRelations 2 L.a L.o, σ z = z) ∧ ∀ f : A.T, IsAlgebraic L.M f
def MarkedLine₂.P : Set (RingAut L.M) := {σ | σ L.y = L.y ∧ ∀ f : L.M, (f : A.T) ∈ A.c.range → σ f = f}
def MarkedLine₂.G : Set A.X.G := {g | A.s g L.y = L.y ∧ ∀ x ∈ FiniteMarkedPoints L.a, g.1 x = x}
def MarkedLine₂.CommutesWithTowerGroup (θ : RingAut A.T) : Prop := ∀ σ ∈ L.P, ∀ f f' : L.M, (f' : A.T) = θ f → θ (σ f : L.M) = (σ f' : L.M)
def MarkedLine₂.IsAdmissibleLine : Prop := L.B ∧ (∀ w, Gd A.X.F A.X.S w → PointsDistinctAtPlace L.a w) ∧ (∀ w (i : A.X.G), w ≠ ⊤ → HE.InertAt i.1 w → (Gd A.X.F A.X.S w ∨ ∀ x, ∃ e : ℕ, (i.1 ^ p ^ e) x = x) → i ∈ L.G ∧ L.CommutesWithTowerGroup (A.s i)) ∧
  ∀ g, ∃ v, IsTwoPowerDegreeConstant p v ∧ VanishesLessThanConstants A.c (A.nz g) (L.y - A.c v) ∧ ∀ x ∈ FiniteMarkedPoints L.a, (A.nz g).valuation (A.c (x - v)) = 1 ∧ ∃ v', IsTwoPowerDegreeConstant p v' ∧ (A.nz g).valuation (A.c (x - v')) < 1
def MarkedLine₂.HasMarkedOrderAt (P : ValuationSubring A.T) (m : ℕ) : Prop := (∃ i, A.HasValueAtPlace₇ P L.y (L.a i) ∧ L.o i = m) ∨ (m = 1 ∧ ∀ i, ¬ A.HasValueAtPlace₇ P L.y (L.a i))
def MarkedLine₂.IsProperPoint (x : HE.Cl K) : Prop := (∀ g ∈ L.G, g.1 x = x) ∧ ∀ g, (A.nz g).valuation (L.y - A.c x) < 1
def MarkedLine₂.IsReductionPlaceForElement (g : A.X.G) (P : ValuationSubring A.T) : Prop := A.IsPlaceOverConstants₃ P ∧ (L.y : A.T) ∈ P ∧ ∀ f ∈ L.M, ∀ x, IsIntegral (Subring.closure ((A.c.range ∩ A.nz g : Set A.T) ∪ {(L.y : A.T)})) f → A.HasValueAtPlace₇ P f (some x) →
  (A.nz g).valuation (f - A.c x) < 1
def MarkedLine₂.IsPlaceKeptBySet (H : Set A.X.G) (P : ValuationSubring A.T) : Prop := A.IsPlaceOverConstants₃ P ∧ ∀ g ∈ H ∩ L.G, ∀ f ∈ L.M, A.s g f ∈ P ↔ f ∈ P
def MarkedLine₂.Sub : Prop := L'.M ≤ L.M ∧ ∀ g P, L.IsReductionPlaceForElement g P → L'.IsReductionPlaceForElement g P
def MarkedLine₂.Cov : Prop := L'.M = L.M ∧ (L.y : A.T) ∈ A.ConstantAdjoinField L'.y
def MarkedLine₂.mo (i j : Fin L.n) : A.T := (L.a i).elim 1 (fun x => L.y - A.c x) / (L.a j).elim 1 fun x => L.y - A.c x
def MarkedLine₂.IsQuadraticStep₂ (i j : Fin L.n) : Prop := i ≠ j ∧ L'.M = L.M ∧ ∃ φ, φ ^ 2 = L.mo i j ∧ A.ConstantAdjoinField φ = A.ConstantAdjoinField L'.y
def MarkedLine₂.IsFoldAtLevel (la γ δ : HE.Cl K) (r : A.T) (m k : ℕ) (η : Pt (A.c la)) : Prop := (∃ ξ Γ, HasAffineCoordinates ξ (L.y : A.T) r ∧ HasAffineCoordinates Γ (A.c γ) (A.c δ) ∧ 2 ^ k • η = ξ - Γ) ∧ (∃ y' ∈ L'.M, HasAffineCoordinates η L'.y y') ∧ ∀ P v, A.IsPlaceOverConstants₃ P → A.HasValueAtPlace₇ P L'.y v →
  L'.HasMarkedOrderAt P (if v ∈ ({none, some 0, some 1, some la} : Set _) then 2 * m else if ∃ (τ : Pt la) (x y : HE.Cl K), 2 ^ k • τ = 0 ∧ HasAffineCoordinates τ x y ∧ v = some x then m else 1)
def AmbientTower₂.FixedPlaceTheorem₂ (A : AmbientTower₂ K) (m : ℕ) : Prop := ∀ L : MarkedLine₂ A, L.IsAdmissibleLine p → IsNonisotrivial p L.a → (∃ i, m ≤ L.o i) → ∃ P, L.IsPlaceKeptBySet Set.univ P ∧ (∀ g, L.IsReductionPlaceForElement g P) ∧
  ∀ (H : Subgroup A.X.G) P', IsOpen (H : Set A.X.G) → L.IsPlaceKeptBySet H P' → ∀ f ∈ L.M, f ∈ P' ↔ f ∈ P
end
def ForallMarkedLine (R : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (A : AmbientTower₂ K) (_ : MarkedLine₂ A), Prop) : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => l = 2 → ∀ (A : AmbientTower₂ K) (L : MarkedLine₂ A), A.IsAdmissibleAmbient → L.B → R p K A L

end

end Sa
end G
end PadicSections
