import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrdinaryCharacters.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PrimeToPHomForm.CharacterSumHurwitzRigidity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PrimeToPHomForm.UnipotentFixedPoints
import Gln.AnabelianGeometry.Foundations.LFunctions.OrdinaryCharacters.EulerFactorUnitCoefficient
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.HeckeCharacterStatements
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PrimeToPHomForm.FiniteFieldModels

noncomputable section

namespace PadicSections
namespace G

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

variable {K : Type} [Field K]

abbrev ModelFunctionField (k0 : Subfield (HE.Cl K)) (y th : HE.Cl K) :
    IntermediateField (InverseFrobeniusLinearOrders.RationalBaseField₂ k0 y) (HE.Cl K) := PrimeToPHomForm.C0 (K := K) k0 y th

abbrev ModelPicZero (k0 : Subfield (HE.Cl K)) (y th : HE.Cl K) : Type :=
  B.PicardZero k0 (ModelFunctionField (K := K) k0 y th)

open Classical in
def PlaceDegreeZeroClass {k F : Type} [Field k] [Field F] [Algebra k F] (P0 v : B.HPlace k F) : B.PicardZero k F :=
  if h : (Finsupp.single v 1 - (v.deg : ℤ) • Finsupp.single P0 1 : B.HDiv k F) ∈ B.DegreeZeroDivisors k F then
    QuotientAddGroup.mk (⟨_, h⟩ : B.DegreeZeroDivisors k F) else 0

def ThetaDivisorClasses {k F : Type} [Field k] [Field F] [Algebra k F] (ga : ℤ) (P0 : B.HPlace k F) : Set (B.PicardZero k F) :=
  {x | ∃ D : B.HDiv k F, 0 ≤ D ∧ D.deg = ga - 1 ∧
    ∃ h : (D - (ga - 1) • Finsupp.single P0 1 : B.HDiv k F) ∈ B.DegreeZeroDivisors k F, x = QuotientAddGroup.mk (⟨_, h⟩ : B.DegreeZeroDivisors k F)}

def PrimeToPartCard (p : ℕ) (G : Type) : ℕ := Nat.card G / p ^ (Nat.card G).factorization p

structure OrdinaryWordsHypotheses (p : ℕ) [Fact p.Prime] (y th : HE.Cl K) (F : Subfield (HE.Cl K)) (l m : ℕ) : Prop where
  gen : F = Subfield.closure ((kF (K := K) p : Set (HE.Cl K)) ∪ {y, th})
  ge2 : PrimeToPHomForm.GenGe2 (p := p) F
  fin : (PrimeToPHomForm.ConstantsAdjoinElement (K := K) (p := p) y).relfinrank F ≠ 0
  sep : ¬ p ∣ (PrimeToPHomForm.ConstantsAdjoinElement (K := K) (p := p) y).relfinrank F
  lp : l.Prime
  lne : l ≠ p
  m1 : 1 ≤ m
  ml : m < l

structure IsPicZeroTorsionLevel (p : ℕ) [Fact p.Prime] (y th : HE.Cl K) (F : Subfield (HE.Cl K)) (l m : ℕ) (ga : ℤ)
    (kQ : Subfield (HE.Cl K)) [Finite kQ] (P0 : B.HPlace kQ (ModelFunctionField (K := K) kQ y th)) : Prop where
  le : kQ ≤ kF (K := K) p
  gF : ∃ hk : kF (K := K) p ≤ F, @B.IsGenus (kF (K := K) p) F _ _ (Subfield.inclusion hk).toAlgebra ga
  two : 2 ≤ ga
  md : ∀ (k0 : Subfield (HE.Cl K)) [Finite k0], kQ ≤ k0 → k0 ≤ kF (K := K) p →
    B.IsFunField k0 (ModelFunctionField (K := K) k0 y th) ∧ B.IsGenus k0 (ModelFunctionField (K := K) k0 y th) ga
  finG : Finite (ModelPicZero (K := K) kQ y th)
  tors : l ^ (2 * ga.toNat) ≤ Nat.card {x : ModelPicZero (K := K) kQ y th // l • x = 0}
  pts : 2 * ga * 2 ^ m * (p ^ (Nat.card (ModelPicZero (K := K) kQ y th)).factorization p : ℕ) <
    (({V : B.HPlace kQ (ModelFunctionField (K := K) kQ y th) | V.deg = 1}.ncard : ℕ) : ℤ)
  deg : P0.deg = 1

def IsKummerWordOfChar (p : ℕ) (y th : HE.Cl K) (F : Subfield (HE.Cl K)) (kQ k1 : Subfield (HE.Cl K))
    (P0 : B.HPlace kQ (ModelFunctionField (K := K) kQ y th)) (n : ℕ)
    (ch : Multiplicative (ModelPicZero (K := K) kQ y th) →* (kF (K := K) p)ˣ) (w : HE.Cl K) : Prop :=
  ∀ (u : ValuationSubring (HE.Cl K)), (∃ x ∈ F, u.valuation x < 1) →
    ∀ v : B.HPlace kQ (ModelFunctionField (K := K) kQ y th),
      v.1 = u.comap (ModelFunctionField (K := K) kQ y th).val.toRingHom →
    ∀ t ∈ ModelFunctionField (K := K) k1 y th, u.valuation (w / t) = 1 →
    ∀ i : ℕ, 1 ≤ i → v.deg ∣ i → n ∣ Nat.card kQ ^ i - 1 →
      u.valuation ((w / t) ^ (Nat.card kQ ^ i - 1) -
        (((ch (Multiplicative.ofAdd (PlaceDegreeZeroClass P0 v)) : (kF (K := K) p)ˣ) : kF (K := K) p) : HE.Cl K) ^
          (i / v.deg)) < 1

def IsKummerWordFamily (p : ℕ) (y th : HE.Cl K) (F : Subfield (HE.Cl K)) (kQ k1 : Subfield (HE.Cl K)) (n : ℕ)
    (wf : (Multiplicative (ModelPicZero (K := K) kQ y th) →* (kF (K := K) p)ˣ) → HE.Cl K) : Prop :=
  ∀ ch ch' : Multiplicative (ModelPicZero (K := K) kQ y th) →* (kF (K := K) p)ˣ,
    (wf ch ≠ 0 ∧ wf ch ^ n ∈ ModelFunctionField (K := K) k1 y th ∧
      wf ch ^ n ∈ Subfield.closure ((k1 : Set (HE.Cl K)) ∪ {y, th}) ∧
      (∃ h : wf ch ^ n ∈ ModelFunctionField (K := K) k1 y th, PrimeToPHomForm.DivBy n (⟨_, h⟩ : ModelFunctionField (K := K) k1 y th)) ∧
      (∃ h : wf ch ^ n ∈ F, PrimeToPHomForm.DivBy n (⟨_, h⟩ : F))) ∧
    wf (ch * ch') / (wf ch * wf ch') ∈ F ∧
    (wf ch ∈ F → ch = 1)

def ExistsKummerWordFamily : Prop :=
  GaloisCharOfRayClassCharCharP →
  ∀ (p : ℕ) [Fact p.Prime] (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (y th : HE.Cl K) (F : Subfield (HE.Cl K)) (l m : ℕ) (ga : ℤ) (kQ : Subfield (HE.Cl K)) [Finite kQ]
    (P0 : B.HPlace kQ (ModelFunctionField (K := K) kQ y th)),
    OrdinaryWordsHypotheses (K := K) p y th F l m → IsPicZeroTorsionLevel (K := K) p y th F l m ga kQ P0 →
  ∃ (k1 : Subfield (HE.Cl K)) (_ : Finite k1), kQ ≤ k1 ∧ k1 ≤ kF (K := K) p ∧
    PrimeToPartCard p (ModelPicZero (K := K) kQ y th) ∣ Nat.card k1 - 1 ∧
    ∃ wf : (Multiplicative (ModelPicZero (K := K) kQ y th) →* (kF (K := K) p)ˣ) → HE.Cl K,
      IsKummerWordFamily (K := K) p y th F kQ k1 (PrimeToPartCard p (ModelPicZero (K := K) kQ y th)) wf ∧
      ∀ ch, IsKummerWordOfChar (K := K) p y th F kQ k1 P0 (PrimeToPartCard p (ModelPicZero (K := K) kQ y th)) ch (wf ch)

def AdmissibleWordIsKummerWord : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (y th : HE.Cl K) (F : Subfield (HE.Cl K)) (l m : ℕ) (ga : ℤ) (kQ : Subfield (HE.Cl K)) [Finite kQ]
    (P0 : B.HPlace kQ (ModelFunctionField (K := K) kQ y th)),
    OrdinaryWordsHypotheses (K := K) p y th F l m → IsPicZeroTorsionLevel (K := K) p y th F l m ga kQ P0 →
  ∀ (k1 : Subfield (HE.Cl K)) [Finite k1], kQ ≤ k1 → k1 ≤ kF (K := K) p →
  ∀ wf : (Multiplicative (ModelPicZero (K := K) kQ y th) →* (kF (K := K) p)ˣ) → HE.Cl K,
    IsKummerWordFamily (K := K) p y th F kQ k1 (PrimeToPartCard p (ModelPicZero (K := K) kQ y th)) wf →
  ∀ w ∈ PrimeToPHomForm.Adm (p := p) F, w ^ l ∈ F → ∃ ch, ch ^ l = 1 ∧ w / wf ch ∈ F

def ToAlgebraicClosureOrZero (k0 : Subfield (HE.Cl K)) (z : HE.Cl K) : AlgebraicClosure k0 :=
  open Classical in if h : z ∈ k0 then algebraMap k0 (AlgebraicClosure k0) ⟨z, h⟩ else 0

def TeichmullerCharAtPlace {p : ℕ} [Fact p.Prime] (y th : HE.Cl K) (kQ k0 : Subfield (HE.Cl K)) (om' : KummerReductionSourceData.TeichmullerMapData k0 p)
    (P0 : B.HPlace kQ (ModelFunctionField (K := K) kQ y th))
    (ch : Multiplicative (ModelPicZero (K := K) kQ y th) →* (kF (K := K) p)ˣ) :
    B.HPlace kQ (ModelFunctionField (K := K) kQ y th) → PadicAlgCl p :=
  fun v => om'.om (ToAlgebraicClosureOrZero (K := K) k0 (((ch (Multiplicative.ofAdd (PlaceDegreeZeroClass P0 v)) : (kF (K := K) p)ˣ) :
    kF (K := K) p) : HE.Cl K))

def EffectiveDivisorCharSum {k F R : Type} [Field k] [Field F] [Algebra k F] [CommRing R] (X : B.HPlace k F → R)
    (S : Set (B.HPlace k F)) (i : ℕ) : R :=
  ∑ᶠ (D : B.HDiv k F) (_ : 0 ≤ D ∧ D.deg = i ∧ ∀ v ∈ S, D v = 0), D.prod fun v e => X v ^ e.toNat

def PlacePowerSum {k F R : Type} [Field k] [Field F] [Algebra k F] [CommRing R] (X : B.HPlace k F → R)
    (S : Set (B.HPlace k F)) (i : ℕ) : R :=
  ∑ᶠ (v : B.HPlace k F) (_ : v ∉ S ∧ v.deg ∣ i), (v.deg : R) * X v ^ (i / v.deg)

def EulerProductNewtonRecursion : Prop :=
  ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra k F], B.IsFunField k F →
  ∀ (R : Type) [CommRing R] (X : B.HPlace k F → R) (S : Set (B.HPlace k F)), S.Finite →
  ∀ N : ℕ, 1 ≤ N → (N : R) * EffectiveDivisorCharSum X S N = ∑ i ∈ Finset.Icc 1 N, PlacePowerSum X S i * EffectiveDivisorCharSum X S (N - i)

def LFunctionCoeffBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (y th : HE.Cl K) (F : Subfield (HE.Cl K)) (l m : ℕ) (ga : ℤ) (kQ : Subfield (HE.Cl K)) [Finite kQ]
    (P0 : B.HPlace kQ (ModelFunctionField (K := K) kQ y th)),
    OrdinaryWordsHypotheses (K := K) p y th F l m → IsPicZeroTorsionLevel (K := K) p y th F l m ga kQ P0 →
  ∀ ch : Multiplicative (ModelPicZero (K := K) kQ y th) →* (kF (K := K) p)ˣ, ch ≠ 1 →
  ∀ (k0 : Subfield (HE.Cl K)) [Finite k0], kQ ≤ k0 → k0 ≤ kF (K := K) p →
    PrimeToPartCard p (ModelPicZero (K := K) kQ y th) ∣ Nat.card k0 - 1 →
  ∀ om' : KummerReductionSourceData.TeichmullerMapData k0 p, KummerReductionSourceData.IsAdditiveModMaximalIdeal om' →
    EffectiveDivisorCharSum (TeichmullerCharAtPlace (K := K) y th kQ k0 om' P0 ch) ∅ 0 = 1 ∧
    (∀ i, ‖EffectiveDivisorCharSum (TeichmullerCharAtPlace (K := K) y th kQ k0 om' P0 ch) ∅ i‖ ≤ 1) ∧
    (∀ i, 2 * ga.toNat - 2 < i → EffectiveDivisorCharSum (TeichmullerCharAtPlace (K := K) y th kQ k0 om' P0 ch) ∅ i = 0) ∧
    (∀ i, ga.toNat ≤ i → ‖EffectiveDivisorCharSum (TeichmullerCharAtPlace (K := K) y th kQ k0 om' P0 ch) ∅ i‖ < 1) ∧
    ((∑ᶠ (x : ModelPicZero (K := K) kQ y th) (_ : x ∈ ThetaDivisorClasses ga P0),
        ((ch (Multiplicative.ofAdd x) : (kF (K := K) p)ˣ) : kF (K := K) p)) ≠ 0 →
      ‖EffectiveDivisorCharSum (TeichmullerCharAtPlace (K := K) y th kQ k0 om' P0 ch) ∅ (ga.toNat - 1)‖ = 1)

def NewtonRecursionReciprocalRoots : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a S : ℕ → PadicAlgCl p) (g : ℕ), 1 ≤ g → a 0 = 1 →
    (∀ N : ℕ, 1 ≤ N → (N : PadicAlgCl p) * a N = ∑ i ∈ Finset.Icc 1 N, S i * a (N - i)) →
    (∀ i, ‖a i‖ ≤ 1) → (∀ i, 2 * g - 2 < i → a i = 0) → (∀ i, g ≤ i → ‖a i‖ < 1) → ‖a (g - 1)‖ = 1 →
    ∃ (N : ℕ) (al : Fin N → PadicAlgCl p), (∀ r, ‖al r‖ ≤ 1) ∧
      (Finset.univ.filter fun r => ‖al r‖ = 1).card = g - 1 ∧
      ∀ i, 1 ≤ i → S i = -∑ r, al r ^ i

def IsUnitOffRationalPlaces (y th : HE.Cl K) (k0 : Subfield (HE.Cl K)) (Fs : Finset k0) (n : ℕ) (w : HE.Cl K) : Prop :=
  (∀ yC ∈ InverseFrobeniusLinearOrders.ElementsEqualTo (PrimeToPHomForm.C0 (K := K) k0 y th) y, ∀ v ∈ KummerReductionSourceData.PlacesOverSubfield (K := PrimeToPHomForm.C0 (K := K) k0 y th) k0,
      v ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs → ∀ t ∈ InverseFrobeniusLinearOrders.ElementsEqualTo (PrimeToPHomForm.C0 (K := K) k0 y th) (w ^ n), v.valuation t = 1) ∧
  ∀ yC ∈ InverseFrobeniusLinearOrders.ElementsEqualTo (PrimeToPHomForm.C0 (K := K) k0 y th) y, ∀ v ∈ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs,
    Nat.card (IsLocalRing.ResidueField v) = Nat.card k0

def KummerSumEqPowerSumDifference : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (y th : HE.Cl K) (F : Subfield (HE.Cl K)) (l m : ℕ) (ga : ℤ) (kQ : Subfield (HE.Cl K)) [Finite kQ]
    (P0 : B.HPlace kQ (ModelFunctionField (K := K) kQ y th)),
    OrdinaryWordsHypotheses (K := K) p y th F l m → IsPicZeroTorsionLevel (K := K) p y th F l m ga kQ P0 →
  ∀ (k1 : Subfield (HE.Cl K)) [Finite k1], kQ ≤ k1 → k1 ≤ kF (K := K) p →
  ∀ (ch : Multiplicative (ModelPicZero (K := K) kQ y th) →* (kF (K := K) p)ˣ) (w : HE.Cl K), w ≠ 0 →
    w ^ PrimeToPartCard p (ModelPicZero (K := K) kQ y th) ∈ ModelFunctionField (K := K) k1 y th →
    IsKummerWordOfChar (K := K) p y th F kQ k1 P0 (PrimeToPartCard p (ModelPicZero (K := K) kQ y th)) ch w →
  ∀ (k0 : Subfield (HE.Cl K)) [Finite k0], k1 ≤ k0 → k0 ≤ kF (K := K) p →
    PrimeToPartCard p (ModelPicZero (K := K) kQ y th) ∣ Nat.card k0 - 1 →
  ∀ om' : KummerReductionSourceData.TeichmullerMapData k0 p, KummerReductionSourceData.IsAdditiveModMaximalIdeal om' → ∀ Fs : Finset k0, Fs.Nonempty →
    IsUnitOffRationalPlaces (K := K) y th k0 Fs (PrimeToPartCard p (ModelPicZero (K := K) kQ y th)) w →
  ∃ j : ℕ, 1 ≤ j ∧ Nat.card k0 = Nat.card kQ ^ j ∧
  ∀ yC ∈ InverseFrobeniusLinearOrders.ElementsEqualTo (PrimeToPHomForm.C0 (K := K) k0 y th) y,
  ∀ fC ∈ InverseFrobeniusLinearOrders.ElementsEqualTo (PrimeToPHomForm.C0 (K := K) k0 y th) (w ^ PrimeToPartCard p (ModelPicZero (K := K) kQ y th)),
    ∃ la : Fin (Nat.card (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs)) → PadicAlgCl p, (∀ r, ‖la r‖ = 1) ∧
      ∀ i : ℕ, 1 ≤ i →
        KummerReductionSourceData.sm (K := PrimeToPHomForm.C0 (K := K) k0 y th) k0 om' (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs) (Nat.card k0) i
          (fC ^ ((Nat.card k0 - 1) / PrimeToPartCard p (ModelPicZero (K := K) kQ y th))) =
        PlacePowerSum (TeichmullerCharAtPlace (K := K) y th kQ k0 om' P0 ch) ∅ (j * i) - ∑ r, la r ^ i

def TwistedEulerProductMembership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (y th : HE.Cl K) (F : Subfield (HE.Cl K)) (l m : ℕ) (ga : ℤ) (kQ : Subfield (HE.Cl K)) [Finite kQ]
    (P0 : B.HPlace kQ (ModelFunctionField (K := K) kQ y th)),
    OrdinaryWordsHypotheses (K := K) p y th F l m → IsPicZeroTorsionLevel (K := K) p y th F l m ga kQ P0 →
  ∀ (k1 : Subfield (HE.Cl K)) [Finite k1], kQ ≤ k1 → k1 ≤ kF (K := K) p →
  ∀ (ch : Multiplicative (ModelPicZero (K := K) kQ y th) →* (kF (K := K) p)ˣ) (w : HE.Cl K), w ≠ 0 →
    w ^ PrimeToPartCard p (ModelPicZero (K := K) kQ y th) ∈ ModelFunctionField (K := K) k1 y th →
    IsKummerWordOfChar (K := K) p y th F kQ k1 P0 (PrimeToPartCard p (ModelPicZero (K := K) kQ y th)) ch w →
  ∀ (k0 : Subfield (HE.Cl K)) [Finite k0], k1 ≤ k0 → k0 ≤ kF (K := K) p →
    PrimeToPartCard p (ModelPicZero (K := K) kQ y th) ∣ Nat.card k0 - 1 →
  ∀ om' : KummerReductionSourceData.TeichmullerMapData k0 p, KummerReductionSourceData.IsAdditiveModMaximalIdeal om' → ∀ Fs : Finset k0, Fs.Nonempty →
    IsUnitOffRationalPlaces (K := K) y th k0 Fs (PrimeToPartCard p (ModelPicZero (K := K) kQ y th)) w →
  ∀ (N : ℕ) (al : Fin N → PadicAlgCl p), (∀ r, ‖al r‖ ≤ 1) →
    (∀ i, 1 ≤ i → PlacePowerSum (TeichmullerCharAtPlace (K := K) y th kQ k0 om' P0 ch) ∅ i = -∑ r, al r ^ i) →
  ∀ j : ℕ, 1 ≤ j → Nat.card k0 = Nat.card kQ ^ j →
  ∀ yC ∈ InverseFrobeniusLinearOrders.ElementsEqualTo (PrimeToPHomForm.C0 (K := K) k0 y th) y,
  ∀ fC ∈ InverseFrobeniusLinearOrders.ElementsEqualTo (PrimeToPHomForm.C0 (K := K) k0 y th) (w ^ PrimeToPartCard p (ModelPicZero (K := K) kQ y th)),
  ∀ la : Fin (Nat.card (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs)) → PadicAlgCl p, (∀ r, ‖la r‖ = 1) →
    (∀ i : ℕ, 1 ≤ i →
      KummerReductionSourceData.sm (K := PrimeToPHomForm.C0 (K := K) k0 y th) k0 om' (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs) (Nat.card k0) i
        (fC ^ ((Nat.card k0 - 1) / PrimeToPartCard p (ModelPicZero (K := K) kQ y th))) =
      PlacePowerSum (TeichmullerCharAtPlace (K := K) y th kQ k0 om' P0 ch) ∅ (j * i) - ∑ r, la r ^ i) →
    KummerReductionSourceData.Belongs (K := PrimeToPHomForm.C0 (K := K) k0 y th) k0 om' (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs) (Nat.card k0)
      (fC ^ ((Nat.card k0 - 1) / PrimeToPartCard p (ModelPicZero (K := K) kQ y th)))
      ((∏ r, (1 - Polynomial.C (al r ^ j) * Polynomial.X)) * ∏ r, (1 - Polynomial.C (la r) * Polynomial.X))

def PicZeroConormInjective : Prop :=
  ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (y th : HE.Cl K) (ga : ℤ),
    (∃ f : Polynomial (InverseFrobeniusLinearOrders.RationalBaseField₂ (kF (K := K) p) y), f.Separable ∧ f ≠ 0 ∧ Polynomial.aeval th f = 0) →
  ∀ (k0 k0' : Subfield (HE.Cl K)) [Finite k0] [Finite k0'], k0 ≤ k0' → k0' ≤ kF (K := K) p →
    B.IsFunField k0 (ModelFunctionField (K := K) k0 y th) → B.IsGenus k0 (ModelFunctionField (K := K) k0 y th) ga →
    B.IsFunField k0' (ModelFunctionField (K := K) k0' y th) → B.IsGenus k0' (ModelFunctionField (K := K) k0' y th) ga →
  ∀ e : ℕ, Nat.card k0' = Nat.card k0 ^ e →
  ∃ con : ModelPicZero (K := K) k0 y th →+ ModelPicZero (K := K) k0' y th, Function.Injective con ∧
    ∃ (ph : AddAut (ModelPicZero (K := K) k0' y th)) (N : ModelPicZero (K := K) k0' y th →+ ModelPicZero (K := K) k0 y th),
      (∀ x, ph (con x) = con x) ∧ (∀ x, (⇑ph)^[e] x = x) ∧
      (∀ x, con (N x) = ∑ i ∈ Finset.range e, (⇑ph)^[i] x) ∧
      Nat.card {x : ModelPicZero (K := K) k0 y th // p • x = 0} ≤ p ^ ga.toNat

def ExistsPicZeroTorsionLevel : Prop :=
  ExistsModelOverFiniteField → UnipotentPowerFixedPoints → HR.WeilSchmidtFrobenius → PicZeroConormInjective →
  ∀ (p : ℕ) [Fact p.Prime] (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (y th : HE.Cl K) (F : Subfield (HE.Cl K)) (l m : ℕ), OrdinaryWordsHypotheses (K := K) p y th F l m →
  ∃ (ga : ℤ) (kQ : Subfield (HE.Cl K)) (_ : Finite kQ) (P0 : B.HPlace kQ (ModelFunctionField (K := K) kQ y th)),
    IsPicZeroTorsionLevel (K := K) p y th F l m ga kQ P0

end G
end PadicSections
