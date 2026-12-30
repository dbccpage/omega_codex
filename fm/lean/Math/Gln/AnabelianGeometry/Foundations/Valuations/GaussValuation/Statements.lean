import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.MaximalUnramifiedExtension
noncomputable section
open Classical
namespace PadicSections.G.GaussPlaceIntegrality
open PadicSections.B PadicSections.V PadicSections.G.MaximalUnramifiedExtension IsLocalRing

def IsIntegralOverPolynomialRing (Ω : Type) {E : Type} [Field Ω] [Field E] [Algebra Ω E] (x y : E) : Prop :=
  ∃ p : Polynomial (Polynomial Ω), p.Monic ∧ p.eval₂ (Polynomial.aeval x).toRingHom y = 0

def GaussU {Ω E Fb : Type} [Field Ω] [Field E] [Algebra Ω E] {u : ValuationSubring Ω} [Field Fb]
    [Algebra (ResidueField u) Fb] (G : GoodRed Ω u E Fb) (x : E) : Prop :=
  ∀ B : ValuationSubring E, (∀ c, algebraMap Ω E c ∈ B ↔ c ∈ u) →
    (∀ c ∈ u, B.valuation (x - algebraMap Ω E c) = 1) → B = G.A

def C1 : Prop := ∀ (Ω E Fb : Type) [Field Ω] [Field E] [Algebra Ω E] (u : ValuationSubring Ω) [Field Fb]
    [Algebra (ResidueField u) Fb] (G : GoodRed Ω u E Fb) (x : E), ClosedRk1 Ω u → G.NoDefectBy x → GaussU G x →
  ∀ V : ValuationSubring E, (∀ c ∈ u, algebraMap Ω E c ∈ V) → x ∈ V → ∀ y, IsIntegralOverPolynomialRing Ω x y → y ∈ G.A → y ∈ V

def C2 : Prop := ∀ (Ω E Fb : Type) [Field Ω] [Field E] [Algebra Ω E] (u : ValuationSubring Ω) [Field Fb]
    [Algebra (ResidueField u) Fb] (G : GoodRed Ω u E Fb) (x : E), ClosedRk1 Ω u → G.NoDefectBy x → GaussU G x →
  ∀ V : ValuationSubring E, (∀ c, algebraMap Ω E c ∈ V ↔ c ∈ u) → x ∈ V → (∃ c, V.valuation (x - algebraMap Ω E c) < 1) →
    ∃ V' : ValuationSubring E, V' < G.A ∧ (∀ c, algebraMap Ω E c ∈ V' ↔ c ∈ u) ∧ x ∈ V' ∧
      ∀ y, IsIntegralOverPolynomialRing Ω x y → y ∈ G.A → (V'.valuation y < 1 ↔ V.valuation y < 1)

def C3 : Prop := ∀ (Ω E Fb : Type) [Field Ω] [Field E] [Algebra Ω E] (u : ValuationSubring Ω) [Field Fb]
    [Algebra (ResidueField u) Fb] (G : GoodRed Ω u E Fb) (x : E), ClosedRk1 Ω u → G.NoDefectBy x → GaussU G x →
  ∀ V₁ V₂ : ValuationSubring E, V₁ < G.A → V₂ < G.A → (∀ c ∈ u, algebraMap Ω E c ∈ V₁) → (∀ c ∈ u, algebraMap Ω E c ∈ V₂) →
    x ∈ V₁ → x ∈ V₂ → (∀ y, IsIntegralOverPolynomialRing Ω x y → y ∈ G.A → (V₁.valuation y < 1 ↔ V₂.valuation y < 1)) → V₁ = V₂

section
variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra (HE.Cl K) L] [Algebra L M]
def Lev (l : ℕ) (Z E : IntermediateField L M) : Prop :=
  IsFiniteGaloisLayer E ∧ Z ≤ E ∧ ∃ a : ℕ, Module.finrank L E = Module.finrank L Z * l ^ a
def LocGood (u : ValuationSubring (HE.Cl K)) (E : IntermediateField L M) (x : L) : Prop :=
  letI : Algebra (HE.Cl K) E := ((algebraMap L E).comp (algebraMap (HE.Cl K) L)).toAlgebra
  ∃ (Fb : Type) (_ : Field Fb) (_ : Algebra (ResidueField u) Fb) (G : GoodRed (HE.Cl K) u E Fb),
    G.NoDefectBy (algebraMap L E x) ∧ GaussU G (algebraMap L E x)
end

def C0 : Prop := ForallFunctionFieldTowers fun K L M _ _ _ _ _ l F₀ x => ∀ Z : IntermediateField L M, IsFiniteGaloisLayer Z →
  (∃ s₀ : GaloisActionOnField K M, IsSmoothActionFixing F₀ ⊤ s₀ ∧ ∀ g, ∀ y ∈ Z, s₀ g y ∈ Z) → ∃ S₁ : Set (ValuationSubring K),
  S₁.Finite ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₁ →
    ClosedRk1 (HE.Cl K) u ∧ ∀ E : IntermediateField L M, Lev l Z E → LocGood u E x

def C4 : Prop := ForallFunctionFieldTowers fun K L M _ _ _ _ _ l F₀ x => ∀ Z : IntermediateField L M, IsFiniteGaloisLayer Z → ∀ u : ValuationSubring (HE.Cl K),
  u ≠ ⊤ → ClosedRk1 (HE.Cl K) u → (∀ E : IntermediateField L M, Lev l Z E → LocGood u E x) →
  ∀ s : GaloisActionOnField K M, IsSmoothActionFixing F₀ ⊤ s → (∀ g, ∀ y ∈ Z, s g y ∈ Z) → ∀ V : ValuationSubring M, (∀ c, ct L M c ∈ V ↔ c ∈ u) →
    (algebraMap L M x ∈ V → ∃ c : HE.Cl K, V.valuation (algebraMap L M x - ct L M c) < 1) →
    (∀ g, (∀ c, g.1 c ∈ u ↔ c ∈ u) → ∀ y, s g y ∈ V ↔ y ∈ V) →
    ∃ V', IsStrictlyInsideGaussProlongation x u V' ∧ ∀ g, (∀ c, g.1 c ∈ u ↔ c ∈ u) → StabilisesValuationOnSubfield (PrimePowerTowerOver l Z) (s g) V'

end PadicSections.G.GaussPlaceIntegrality
