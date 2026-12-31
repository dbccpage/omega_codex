import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems

noncomputable section

universe u

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

def KummerGaussRing : Prop :=
  ∀ (F : Type u) [Field F] (A : ValuationSubring F) (Fb : Type u) [Field Fb] (res : A →+* Fb),
    Function.Surjective res → (∀ a : A, res a = 0 ↔ A.valuation (a : F) < 1) →
    ∀ (F' : Type u) [Field F'] [Algebra F F'] (N : ℕ) (y : F') (f : F), 0 < N →
    y ^ N = algebraMap F F' f → Algebra.adjoin F {y} = ⊤ → Module.finrank F F' = N →
    ∀ hf : f ∈ A, A.valuation f = 1 →
    Irreducible (Polynomial.X ^ N - Polynomial.C (res ⟨f, hf⟩)) →
    ∃ B : ValuationSubring F', (∀ a : F, algebraMap F F' a ∈ B ↔ a ∈ A) ∧
      (∀ B2 : ValuationSubring F', (∀ a : F, algebraMap F F' a ∈ B2 ↔ a ∈ A) → B2 = B) ∧
      (∀ z : F', ∃ a : F, B.valuation z = B.valuation (algebraMap F F' a)) ∧
      ∃ hy : y ∈ B, ∃ ι : Fb →+* IsLocalRing.ResidueField B,
        (∀ (a : F) (ha : a ∈ A) (ha' : algebraMap F F' a ∈ B),
          ι (res ⟨a, ha⟩) = IsLocalRing.residue B ⟨algebraMap F F' a, ha'⟩) ∧
        IntermediateField.adjoin ι.fieldRange {IsLocalRing.residue B ⟨y, hy⟩} = ⊤ ∧
        Module.finrank ι.fieldRange (IsLocalRing.ResidueField B) = N

def ValuationEqTransfer : Prop :=
  ∀ (F F' : Type u) [Field F] [Field F'] [Algebra F F'] (A : ValuationSubring F)
    (B : ValuationSubring F'), (∀ a : F, algebraMap F F' a ∈ B ↔ a ∈ A) →
    ∀ a b : F, A.valuation a = A.valuation b →
      B.valuation (algebraMap F F' a) = B.valuation (algebraMap F F' b)

def FieldMapAsAlgebra : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] (ι : K →+* L) (z : L) (N : ℕ), 0 < N →
    IntermediateField.adjoin ι.fieldRange {z} = ⊤ → Module.finrank ι.fieldRange L = N →
    letI : Algebra K L := ι.toAlgebra
    Algebra.adjoin K {z} = ⊤ ∧ Module.finrank K L = N

def FiniteExtIsFunctionField : Prop :=
  ∀ (k K L : Type u) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L], IsAlgClosed k → FiniteDimensional K L → IsFunField k K → IsFunField k L

def SimpleSubfieldDegreeTower : Prop :=
  ∀ (K F F' : Type u) [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] (N : ℕ) (x : F), 0 < N → Module.finrank F F' = N →
    0 < Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F →
    Module.finrank (IntermediateField.adjoin K ({algebraMap F F' x} : Set F')) F' =
      N * Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F

def TranscendentalMapPreserved : Prop :=
  ∀ (K F F' : Type u) [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] (x : F), Transcendental K x → Transcendental K (algebraMap F F' x)

def UnramifiedKummerCoverGenus : Prop :=
  ∀ (k F F' : Type u) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] (N : ℕ) (y : F') (f : F) (D : HDiv k F), IsAlgClosed k →
    (N : k) ≠ 0 → y ^ N = algebraMap F F' f → IsDivOf k F f (N • D) →
    Algebra.adjoin F {y} = ⊤ → Module.finrank F F' = N → IsFunField k F → IsFunField k F' →
    ∀ g : ℤ, IsGenus k F g → IsGenus k F' (N * (g - 1) + 1)

def KummerReductionIrreducible : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (F' : Type u) [Field F'] [Algebra E F'] [Algebra F F'] [IsScalarTower E F F'] (N : ℕ),
    ClosedRk1G E O →
    PerfectField (IsLocalRing.ResidueField O) → PerfectField E →
    (N : IsLocalRing.ResidueField O) ≠ 0 → ∀ (G : GoodRed E O F Fb), G.NoDefect →
    ∀ (c : PadicSections.O.CycCov (k := E) (F := F) N F'), c.f ∈ G.A → G.A.valuation c.f = 1 →
    IsFunField E F' →
    Irreducible (Polynomial.X ^ N - Polynomial.C (G.red c.f)) ∧
      ∃ Db : HDiv (IsLocalRing.ResidueField O) Fb,
        IsDivOf (IsLocalRing.ResidueField O) Fb (G.red c.f) (N • Db)

def KummerCoverPlaceReduction : Prop :=
  ∀ (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F] [Algebra E F]
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (F' : Type u) [Field F'] [Algebra E F'] [Algebra F F'] [IsScalarTower E F F'] (N : ℕ)
    (Fb' : Type u) [Field Fb'] [Algebra (IsLocalRing.ResidueField O) Fb'],
    ClosedRk1G E O →
    PerfectField (IsLocalRing.ResidueField O) → PerfectField E →
    (N : IsLocalRing.ResidueField O) ≠ 0 → ∀ (G : GoodRed E O F Fb), G.NoDefect →
    ∀ (c : PadicSections.O.CycCov (k := E) (F := F) N F'), c.f ∈ G.A → G.A.valuation c.f = 1 →
    ∀ (G' : GoodRed E O F' Fb') (ι : Fb →+* Fb'), G'.NoDefect →
      (∀ a, ι (algebraMap (IsLocalRing.ResidueField O) Fb a) =
        algebraMap (IsLocalRing.ResidueField O) Fb' a) →
      c.y ∈ G'.A → IntermediateField.adjoin ι.fieldRange {G'.red c.y} = ⊤ →
      Module.finrank ι.fieldRange Fb' = N →
      (∀ f : F, algebraMap F F' f ∈ G'.A ↔ f ∈ G.A) →
      (∀ f : F, f ∈ G.A → G'.red (algebraMap F F' f) = ι (G.red f)) →
      ∀ (V : HPlace E F) (V' : HPlace E F') (W : HPlace (IsLocalRing.ResidueField O) Fb)
        (W' : HPlace (IsLocalRing.ResidueField O) Fb'), V.deg = 1 →
        V'.1.comap (algebraMap F F' ) = V.1 → G.RedAt V W → G'.RedAt V' W' → W'.1.comap ι = W.1

end Z
end G
end PadicSections
