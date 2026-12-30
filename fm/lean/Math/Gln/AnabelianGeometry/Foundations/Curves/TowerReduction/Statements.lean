import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.AlmostEverywhere

noncomputable section
namespace PadicSections
namespace G
namespace TowerReductionParts

open PadicSections.B PadicSections.V

structure Hyp (l n g : ℕ) (E F A : Type) [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    (O : ValuationSubring E) (S : Fin n → HPlace E F) (Fb : Type) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (R : GoodReductionWithPlaces E O F Fb (Set.range S)) : Prop where
  hl : l.Prime
  hE : IsClosedEquicharRankOneValuedField E O
  hl0 : (l : IsLocalRing.ResidueField O) ≠ 0
  hC : HR.IsHyperbolicCurveData E F A g S
  hg : R.Gr.genus = g

def MarkedPlacesAuxiliaryStatement : Prop :=
  ∀ (l n g : ℕ) (E F A : Type) [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    (O : ValuationSubring E) (S : Fin n → HPlace E F) (Fb : Type) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (R : GoodReductionWithPlaces E O F Fb (Set.range S)),
    Hyp l n g E F A O S Fb R →
    ∃ Sb : Fin n → HPlace (IsLocalRing.ResidueField O) Fb, (∀ i, R.Gr.RedAt (S i) (Sb i)) ∧
      R.redSet = Set.range Sb ∧ HR.IsHyperbolicCurveData (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) g Sb

def TransportAuxiliaryStatement : Prop :=
  ∀ (l n g : ℕ) (E F A : Type) [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    (O : ValuationSubring E) (S : Fin n → HPlace E F) (Fb : Type) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (R : GoodReductionWithPlaces E O F Fb (Set.range S)),
    Hyp l n g E F A O S Fb R →
  ∀ W : ValuationSubring (twT E F A l (Set.range S)),
    W.comap (algebraMap F (twT E F A l (Set.range S))) = R.Gr.A →
    (∀ W' : ValuationSubring (twT E F A l (Set.range S)),
      W'.comap (algebraMap F (twT E F A l (Set.range S))) = R.Gr.A → W' = W) →
  ∀ Sb : Fin n → HPlace (IsLocalRing.ResidueField O) Fb, (∀ i, R.Gr.RedAt (S i) (Sb i)) →
    R.redSet = Set.range Sb →
  ∃ r : W →+* twT (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb),
    Function.Surjective r ∧
    (∀ a : W, r a = 0 ↔ W.valuation (a : twT E F A l (Set.range S)) < 1) ∧
    ∀ (x : F) (h : algebraMap F _ x ∈ W), r ⟨_, h⟩ = algebraMap Fb _ (R.Gr.red x)

def TowerGaloisIso : Prop :=
  ∀ (l n g : ℕ) (E F A : Type) [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    (O : ValuationSubring E) (S : Fin n → HPlace E F) (Fb : Type) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (R : GoodReductionWithPlaces E O F Fb (Set.range S)),
    Hyp l n g E F A O S Fb R →
  ∀ W : ValuationSubring (twT E F A l (Set.range S)),
    W.comap (algebraMap F (twT E F A l (Set.range S))) = R.Gr.A →
    (∀ W' : ValuationSubring (twT E F A l (Set.range S)),
      W'.comap (algebraMap F (twT E F A l (Set.range S))) = R.Gr.A → W' = W) →
  ∀ Sb : Fin n → HPlace (IsLocalRing.ResidueField O) Fb, (∀ i, R.Gr.RedAt (S i) (Sb i)) →
    R.redSet = Set.range Sb →
  ∀ r : W →+* twT (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb),
    Function.Surjective r →
    (∀ a : W, r a = 0 ↔ W.valuation (a : twT E F A l (Set.range S)) < 1) →
    (∀ (x : F) (h : algebraMap F _ x ∈ W), r ⟨_, h⟩ = algebraMap Fb _ (R.Gr.red x)) →
  ∃ be : towerGaloisGroup₂ E F A l (Set.range S) ≃ₜ*
      towerGaloisGroup₂ (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb),
    ∀ (σ : towerGaloisGroup₂ E F A l (Set.range S)) (a : W) (h : σ a ∈ W), r ⟨σ a, h⟩ = be σ (r a)

def TowerPlacesReduce : Prop :=
  ∀ (l n g : ℕ) (E F A : Type) [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    (O : ValuationSubring E) (S : Fin n → HPlace E F) (Fb : Type) [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (R : GoodReductionWithPlaces E O F Fb (Set.range S)),
    Hyp l n g E F A O S Fb R →
  ∀ W : ValuationSubring (twT E F A l (Set.range S)),
    W.comap (algebraMap F (twT E F A l (Set.range S))) = R.Gr.A →
    (∀ W' : ValuationSubring (twT E F A l (Set.range S)),
      W'.comap (algebraMap F (twT E F A l (Set.range S))) = R.Gr.A → W' = W) →
  ∀ Sb : Fin n → HPlace (IsLocalRing.ResidueField O) Fb, (∀ i, R.Gr.RedAt (S i) (Sb i)) →
    R.redSet = Set.range Sb →
  ∀ r : W →+* twT (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb),
    Function.Surjective r →
    (∀ a : W, r a = 0 ↔ W.valuation (a : twT E F A l (Set.range S)) < 1) →
    (∀ (x : F) (h : algebraMap F _ x ∈ W), r ⟨_, h⟩ = algebraMap Fb _ (R.Gr.red x)) →
  ∀ be : towerGaloisGroup₂ E F A l (Set.range S) ≃ₜ*
      towerGaloisGroup₂ (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb),
    (∀ (σ : towerGaloisGroup₂ E F A l (Set.range S)) (a : W) (h : σ a ∈ W), r ⟨σ a, h⟩ = be σ (r a)) →
  ∀ (i : Fin n) (Wp : towerPlace E F A l (Set.range S)), twOverSet E F {S i} _ Wp.1 →
    ∃ Wq : towerPlace (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb),
      twOverSet (IsLocalRing.ResidueField O) Fb {Sb i} _ Wq.1 ∧
      (twStab Wp).map be.toMulEquiv.toMonoidHom = twStab Wq

end TowerReductionParts
end G
end PadicSections
