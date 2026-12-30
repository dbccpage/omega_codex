import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModel

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ IsLocalRing Forms ProPGrothendieck.MotivicMarkedExtensions.T1
open scoped Pointwise IntermediateField

def CoordinateStep : Prop :=
  ∀ (κ R : Type) [Field κ] [IsAlgClosed κ] [Field R] [Algebra κ R], IsCurve κ R →
    ∃ (_ : Algebra (RatFunc κ) R) (_ : FiniteDimensional (RatFunc κ) R)
      (_ : IsScalarTower κ (RatFunc κ) R) (d : Derivation κ R R) (x : R), d x = 1

def CanonicalStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] (C : CurvesPositiveChar.Fn κ),
    IsCurve κ C.F ∧ (∃ g : ℕ, genus κ C.F = g ∧ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.IsRiemannGenus κ C.F g) ∧
      ∀ (d : Derivation κ C.F C.F) (x : C.F), d x = 1 → KaehlerDifferential.D κ C.F x ≠ 0 ∧
        (∀ f, KaehlerDifferential.D κ C.F f = d f • KaehlerDifferential.D κ C.F x) ∧
        ∀ K, CurvesPositiveChar.IsDivisorOfDualForm d K → ∀ h : C.F,
          h • KaehlerDifferential.D κ C.F x ∈ regular κ C.F ↔ h ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.LL K

def ArtinSchreierStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ R : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] [Field R] [Algebra κ R]
    (a : ValuationSubring R → R), IsCurve κ R → {P | IsPlace κ P ∧ a P ∉ P}.Finite →
    ∃ f, ∀ P, IsPlace κ P → ∃ h, a P - f - (h ^ p - h) ∈ P

def HasseWittStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ R : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] [Field R] [Algebra κ R]
    (n : ℕ), IsCurve κ R → PRankAtLeast p κ R n → n ≤ genus κ R

def OrdinaryRankStep : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (κ R : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] [Field R] [Algebra κ R]
    (act : Multiplicative (ZMod l) →* R ≃ₐ[κ] R), IsCurve κ R → l.Prime → p ^ 3 < l →
    l < genus κ R → ActsFreely act →
    (∀ q f, KaehlerDifferential.D κ R f ∈ regular κ R →
      KaehlerDifferential.D κ R (act q f) = KaehlerDifferential.D κ R f) → PRankAtLeast p κ R 4

def SmoothModelStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p), p ≠ 2 → HasGoodReduction p X.k X.F → ∃ v, IsSmoothAt X v ⊥

def GenericFibreStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (v : ValuationSubring X.Ω) [Algebra (PadicAlgCl p) X.Ω]
    (Φ : Frame X v) (Y : X.Cover), X.IsEtale Y → IsGalois (Φ.field Y) X.Ω ∧
    ∃ g : ℕ, 2 ≤ g ∧ geometricGenus X Y = g ∧ ProPGrothendieck.IsFunctionFieldOfGenus (PadicAlgCl p) (Φ.field Y) g ∧
      (Y = ⊥ → genus X.k X.F = g)

def HurwitzStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (B Y : X.Cover) (g g' : ℕ), B ≤ Y → X.IsEtale Y →
    geometricGenus X B = g → geometricGenus X Y = g' →
    (g' : ℤ) - 1 = Y.fixingSubgroup.relIndex (geometricGroup X B) * (g - 1)

def SpecialFibreStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (v : ValuationSubring X.Ω) [Algebra (PadicAlgCl p) X.Ω]
    (Φ : Frame X v) (Y : X.Cover), Φ.IsSmooth Y →
    IsCurve (primeClosure (SpecialFibre X Y v)) (SpecialFibre X Y v) ∧
    ∃ (ρ : PadicAlgCl p → primeClosure (SpecialFibre X Y v)) (d : _), CurvesPositiveChar.IsConstantResidueMap ρ ∧
      CurvesPositiveChar.IsResidueFieldOf Φ.abs Φ.D (Φ.field Y) ρ d (reduce X Y v)

def GoodAtStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (v : ValuationSubring X.Ω) (Y : X.Cover), IsSmoothAt X v Y →
    IsAlgClosed (primeClosure (SpecialFibre X Y v)) ∧ CharP (primeClosure (SpecialFibre X Y v)) p ∧
      ∃ g, 2 ≤ g ∧ IsGoodAt X Y v g

def SmoothCoverStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (v : ValuationSubring X.Ω) [Algebra (PadicAlgCl p) X.Ω]
    (Φ : Frame X v) (B Y : X.Cover) (Q : Type) [Group Q] (ρ : geometricGroup X B →* Q),
    Φ.IsSmooth B → IsUnramified v ρ → IsCoverOf ρ Y →
    Φ.IsSmooth Y ∧ CurvesPositiveChar.MapsFixNoPoint Φ.abs (Φ.field B) (Φ.field Y)

def DeckActionStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (v : ValuationSubring X.Ω) (B Y : X.Cover) (Q : Type) [Group Q]
    (ρ : geometricGroup X B →* Q), IsSmoothAt X v B → IsUnramified v ρ → IsCoverOf ρ Y →
    Function.Surjective ρ → IsSmoothAt X v Y ∧
    ∃ act : Q →* SpecialFibre X Y v ≃ₐ[primeClosure (SpecialFibre X Y v)] SpecialFibre X Y v,
      ActsFreely act ∧ (∀ σ f, act (ρ σ) (reduce X Y v f) = reduce X Y v (σ.1 f)) ∧
      ∀ a, (∀ q, act q a = a) → ∃ f ∈ B ⊔ X.geometric, f ∈ v ∧ reduce X Y v f = a

def LiftStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (v : ValuationSubring X.Ω) (Y : X.Cover) (a : X.Ω),
    IsSmoothAt X v Y → a ∈ Y ⊔ X.geometric → a ∈ v →
    IsEtaleClass p (primeClosure (SpecialFibre X Y v)) (reduce X Y v a) →
    ∃ (χ : geometricGroup X Y →* Multiplicative (ZMod p)) (y : X.Ω), IsUnramified v χ ∧ y ∈ v ∧
      y ^ p - y - a ∈ v.nonunits ∧ (∀ σ, χ σ = 1 → σ.1 y = y) ∧
      ∀ σ, σ.1 y - y - (χ σ).toAdd.val ∈ v.nonunits

def EmbeddingStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (v : ValuationSubring X.Ω) (B : X.Cover) (E Q : Type) [Group E]
    [Group Q] [Finite E] (π : E →* Q) (ρ : geometricGroup X B →* Q), IsSmoothAt X v B →
    Function.Surjective π → π.ker ≤ Subgroup.center E → Nat.card π.ker = p → IsUnramified v ρ →
    ∃ ρ' : geometricGroup X B →* E, π.comp ρ' = ρ ∧ IsUnramified v ρ'

def RaynaudStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (v : ValuationSubring X.Ω) (B : X.Cover) (N : ℕ),
    IsSmoothAt X v B → ∃ (l : ℕ) (χ : geometricGroup X B →* Multiplicative (ZMod l)) (Y : X.Cover),
      l.Prime ∧ N < l ∧ Function.Surjective χ ∧ IsUnramified v χ ∧ IsCoverOf χ Y ∧
      ∀ γ ∈ geometricGroup X B, IsNewOrdinary X Y v γ

def NewOrdinaryDeuringShafarevich : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (X : Curve p) (v : ValuationSubring X.Ω) (B Y₀ Y : X.Cover) (H : Type)
    [Group H] [Finite H] (χ : geometricGroup X B →* Multiplicative (ZMod l))
    (ρ : geometricGroup X B →* H) (γ : geometricGroup X B), IsSmoothAt X v B → ¬ p ∣ l →
    IsPGroup p H → IsUnramified v (χ.prod ρ) → Function.Surjective (χ.prod ρ) → IsCoverOf χ Y₀ →
    IsCoverOf (χ.prod ρ) Y → ρ γ = 1 → IsNewOrdinary X Y₀ v γ.1 → IsNewOrdinary X Y v γ.1

def RankBoundStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (v : ValuationSubring X.Ω) (Y : X.Cover) (n : ℕ)
    (χ : geometricGroup X Y →* Multiplicative (Fin n → ZMod p)), IsSmoothAt X v Y →
    Function.Surjective χ → IsUnramified v χ → n ≤ geometricGenus X Y

def FinitenessStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (v : ValuationSubring X.Ω) (B : X.Cover), IsSmoothAt X v B →
    ∃ Z, X.IsEtale Z ∧ ∀ χ : geometricGroup X B →* Multiplicative (ZMod p), IsUnramified v χ →
      ∀ σ, σ.1 ∈ Z.fixingSubgroup → χ σ = 1

def LargeRankStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (v : ValuationSubring X.Ω), IsSmoothAt X v ⊥ →
    ∃ (B : X.Cover) (χ : geometricGroup X B →* Multiplicative (Fin 4 → ZMod p)), IsSmoothAt X v B ∧
      Function.Surjective χ ∧ IsUnramified v χ

def InertiaStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (v z : ValuationSubring X.Ω) (B : X.Cover),
    IsSmoothAt X v B → IsPlace X.k z → ∃ Z, X.IsEtale Z ∧
      ∀ (Q : Type) [Group Q] (ρ : geometricGroup X B →* Q) (δ : B.fixingSubgroup), IsUnramified v ρ →
        δ.1 ∈ Z.fixingSubgroup → δ.1 • z = z →
        (∀ a ∈ v, IsAlgebraic X.k a → δ.1 a - a ∈ v.nonunits) → (∀ σ, ρ (conj δ σ) = ρ σ) ∧
          ∀ f ∈ v, (∀ σ, ρ σ = 1 → σ.1 f = f) → δ.1 f - f ∈ v.nonunits

end MainClauses.AnabelianReciprocity.PadicSection.Covers
