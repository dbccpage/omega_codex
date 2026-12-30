import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.HomologyForm

namespace PadicSections
namespace G

open Classical

variable {k Ga XX : Type} [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
  [MulAction Ga XX]

def NonabelianHondaTateHomologyHypotheses (V : FrobeniusGroupData k Ga XX) (l : ℕ) [Fact l.Prime] : Prop :=
  (∀ N : Subgroup Ga, IsOpen (N : Set Ga) → ∀ (g : Ga) (j : ℕ), 1 ≤ j →
      N.map (semidirectConj₂ V.ph g j) = N → ∃ (gN : ℕ) (P : Polynomial ℤ),
        LefschetzCondition V.p V.q V.c V.ph V.Ph N g j P ∧ HasWeilReciprocalRoots (V.q ^ j) P ∧ HasDegreeLeadingCoeff (V.q ^ j) gN P) ∧
  (∀ N : Subgroup Ga, IsOpen (N : Set Ga) → ResidueCondition V.p V.c N) ∧
  (∀ (N : Subgroup Ga) (j : ℕ), V.Lev N j → ∀ (gN : ℕ) (P : Polynomial ℤ),
      LefschetzCondition V.p V.q V.c V.ph V.Ph N 1 j P → HasDegreeLeadingCoeff (V.q ^ j) gN P →
      ∀ D : V.LevelResidueFieldData N j (PadicAlgCl l), (∀ ch' ∈ D.A.CC, ∃ T, IsIdeleCharConductor ch' T) → EpsilonCondition D.A gN)

def IsFittingLevelData (V : FrobeniusGroupData k Ga XX) (l : ℕ) [Fact l.Prime] (N : Subgroup Ga) (j : ℕ)
    (D : V.LevelResidueFieldData N j (PadicAlgCl l)) (gN : ℕ) (P : Polynomial ℤ) : Prop :=
  LefschetzCondition V.p V.q V.c V.ph V.Ph N 1 j P ∧ HasDegreeLeadingCoeff (V.q ^ j) gN P ∧
  (∀ ch' ∈ D.A.CC, ∃ T, IsIdeleCharConductor ch' T) ∧ D.A.g = gN ∧ D.A.P = P

def PurityOfPowerSumBound : Prop :=
  ∀ (Q g : ℕ) (P : Polynomial ℤ), 1 < Q → P.coeff 0 = 1 → HasDegreeLeadingCoeff Q g P →
    (∃ C : ℝ, ∀ i : ℕ, 1 ≤ i → ‖inverseRootPowerSum P i‖ ≤ C * (Q : ℝ) ^ ((i : ℝ) / 2)) →
    HasWeilReciprocalRoots Q P ∧ (∀ i ≤ 2 * g, (P.coeff (2 * g - i) : ℚ) = (Q : ℚ) ^ ((g : ℤ) - i) * P.coeff i) ∧
    P.eval 1 ≠ 0

def FittingLevelDataExists : Prop :=
  ∀ (k Ga XX : Type) [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX) (l : ℕ) (_ : Fact l.Prime), l ≠ V.p → NonabelianHondaTateHomologyHypotheses V l →
    ∀ (N : Subgroup Ga) (j : ℕ), V.Lev N j → ∀ (gN : ℕ) (P : Polynomial ℤ),
      LefschetzCondition V.p V.q V.c V.ph V.Ph N 1 j P → HasDegreeLeadingCoeff (V.q ^ j) gN P →
      ∃ D : V.LevelResidueFieldData N j (PadicAlgCl l), IsFittingLevelData V l N j D gN P ∧
        (∀ ch ∈ D.A.CC, IsOfFinOrder ch) ∧
        (∀ ch ∈ D.A.CC, ∀ c : D.Fˣ, ch (diagonalConstantIdele c) = 1) ∧
        ∀ ch ∈ D.A.CC, ∃ n : ℕ, ¬ ringChar D.F ∣ n ∧ IsTrivialInDegreeZero (F := D.F) (ch ^ n)

def LevelZetaFunction : Prop :=
  ∀ (k Ga XX : Type) [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX) (l : ℕ) (_ : Fact l.Prime), l ≠ V.p → NonabelianHondaTateHomologyHypotheses V l →
    ∀ (N : Subgroup Ga) (j : ℕ), V.Lev N j → ∀ (gN : ℕ) (P : Polynomial ℤ)
      (D : V.LevelResidueFieldData N j (PadicAlgCl l)), IsFittingLevelData V l N j D gN P →
      (1 - PowerSeries.X) * (1 - (constantFieldCard (F := D.F) : PowerSeries (PadicAlgCl l)) * PowerSeries.X) *
        PowerSeries.mk (fun i : ℕ =>
          effectiveDivisorCharSum₂ (F := D.F) (1 : DivisorUnitIdele (V.orbitPlaces (V.levelSubgroup₃ N j)) D.R →* (PadicAlgCl l)ˣ) ∅ i)
      = ((P.map (Int.castRingHom (PadicAlgCl l)) : Polynomial (PadicAlgCl l)) : PowerSeries (PadicAlgCl l))

def LevelLFunctionPolynomial : Prop :=
  ∀ (k Ga XX : Type) [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX) (l : ℕ) (_ : Fact l.Prime), l ≠ V.p → NonabelianHondaTateHomologyHypotheses V l →
    ∀ (N : Subgroup Ga) (j : ℕ), V.Lev N j → ∀ (gN : ℕ) (P : Polynomial ℤ)
      (D : V.LevelResidueFieldData N j (PadicAlgCl l)), IsFittingLevelData V l N j D gN P →
    ∀ ch ∈ D.A.CC, ¬ IsTrivialInDegreeZero (F := D.F) ch → ∀ T, IsIdeleCharConductor ch T →
      ∃ Rp : Polynomial (PadicAlgCl l), (∀ i : ℕ, Rp.coeff i = effectiveDivisorCharSum₂ (F := D.F) ch T i) ∧
        ∀ io : PadicAlgCl l →+* ℂ, ∀ r ∈ (Rp.map io).roots,
          ‖r‖ = (constantFieldCard (F := D.F) : ℝ) ^ (-(1 / 2 : ℝ))

def LevelFunctionalEquation₂ : Prop :=
  ∀ (k Ga XX : Type) [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX) (l : ℕ) (_ : Fact l.Prime), l ≠ V.p → NonabelianHondaTateHomologyHypotheses V l →
    ∀ (N : Subgroup Ga) (j : ℕ), V.Lev N j → ∀ (gN : ℕ) (P : Polynomial ℤ)
      (D : V.LevelResidueFieldData N j (PadicAlgCl l)), IsFittingLevelData V l N j D gN P →
    ∀ ch ∈ D.A.CC, ¬ IsTrivialInDegreeZero (F := D.F) ch → ∀ T, IsIdeleCharConductor ch T →
      ((∀ i : ℤ, canonicalDegreeAtLevel D.A T < i → effectiveDivisorCharSum₂ (F := D.F) ch T i = 0) ∧
        ∀ i : ℤ, (constantFieldCard (F := D.F) : PadicAlgCl l) ^ i * effectiveDivisorCharSum₂ (F := D.F) ch T (canonicalDegreeAtLevel D.A T - i)
          = effectiveDivisorCharSum₂ (F := D.F) ch T (canonicalDegreeAtLevel D.A T) * effectiveDivisorCharSum₂ (F := D.F) ch⁻¹ T i) ∧
      IsIntegral ℤ (effectiveDivisorCharSum₂ (F := D.F) ch T (canonicalDegreeAtLevel D.A T) * (constantFieldCard (F := D.F) : PadicAlgCl l) /
        ((constantFieldCard (F := D.F) : PadicAlgCl l) ^ D.A.g * localGaussSumProduct D.A.ps ch T))

def LocalCharactersGlobalise : Prop :=
  ∀ (k Ga XX : Type) [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX) (l : ℕ) (_ : Fact l.Prime), l ≠ V.p → NonabelianHondaTateHomologyHypotheses V l →
    ∀ (N : Subgroup Ga) (j : ℕ), V.Lev N j → ∀ (gN : ℕ) (P : Polynomial ℤ)
      (D : V.LevelResidueFieldData N j (PadicAlgCl l)), IsFittingLevelData V l N j D gN P →
    ∀ (T : Finset (V.orbitPlaces (V.levelSubgroup₃ N j))) (et : (y : V.orbitPlaces (V.levelSubgroup₃ N j)) → (D.R y)ˣ →* (PadicAlgCl l)ˣ),
      (∀ c : D.Fˣ, ∏ y ∈ T, et y (Units.map (algebraMap D.F (D.R y)).toMonoidHom c) = 1) →
      ∃ ch ∈ D.A.CC, (∀ y ∈ T, ideleCharLocalComponent ch y = et y) ∧ ∀ y ∉ T, ideleCharLocalComponent ch y = 1

def ClassNumberFormulaUpToPowerOfP : Prop :=
  ∀ (k Ga XX : Type) [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX) (l : ℕ) (_ : Fact l.Prime), l ≠ V.p → NonabelianHondaTateHomologyHypotheses V l →
    ∀ (N : Subgroup Ga) (j : ℕ), V.Lev N j → ∀ (gN : ℕ) (P : Polynomial ℤ)
      (D : V.LevelResidueFieldData N j (PadicAlgCl l)), IsFittingLevelData V l N j D gN P →
    ∃ s : ℕ, P.eval 1 = (ringChar D.F : ℤ) ^ s *
      Nat.card {φ : degreeZeroIdeles (F := D.F) (R := D.R) →* (PadicAlgCl l)ˣ //
        ∃ ch ∈ D.A.CC, IsIdeleCharConductor ch ∅ ∧ φ = ch.comp (degreeZeroIdeles (F := D.F) (R := D.R)).subtype}

def WeilPolynomialEvalOnePos : Prop :=
  ∀ (Q g : ℕ) (P : Polynomial ℤ), 1 < Q → P.coeff 0 = 1 → HasDegreeLeadingCoeff Q g P → HasWeilReciprocalRoots Q P → 0 < P.eval 1

def PadicAlgClEmbedsComplex : Prop := ∀ (l : ℕ) (_ : Fact l.Prime), Nonempty (PadicAlgCl l →+* ℂ)

def TrivialOnLevelOfDegreeZero : Prop :=
  ∀ (k Ga XX : Type) [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX) (l : ℕ) (_ : Fact l.Prime), l ≠ V.p → NonabelianHondaTateHomologyHypotheses V l →
    ∀ (N : Subgroup Ga) (j : ℕ), V.Lev N j → ∀ D : V.LevelResidueFieldData N j (PadicAlgCl l),
    ∀ ch ∈ V.levelFiniteOrderCharacters N j (PadicAlgCl l), ∀ ch' : DivisorUnitIdele (V.orbitPlaces (V.levelSubgroup₃ N j)) D.R →* (PadicAlgCl l)ˣ,
      V.levelIdeleCorrespondence D.rp D.Fy D.zy ch ch' → IsTrivialInDegreeZero (F := D.F) ch' →
      ∀ h : V.levelSubgroup₃ N j, (h : V.FrobeniusSemidirectProduct).left ∈ N → V.dg (h : V.FrobeniusSemidirectProduct) = 0 → ch h = 1

def NonabelianHondaTateHomologyOfParts : Prop :=
  PurityOfPowerSumBound → WeilPolynomialEvalOnePos → PadicAlgClEmbedsComplex → TrivialOnLevelOfDegreeZero → FittingLevelDataExists → LevelZetaFunction → LevelLFunctionPolynomial →
    LevelFunctionalEquation₂ → LocalCharactersGlobalise → ClassNumberFormulaUpToPowerOfP → NonabelianHondaTateHomology

end G
end PadicSections
