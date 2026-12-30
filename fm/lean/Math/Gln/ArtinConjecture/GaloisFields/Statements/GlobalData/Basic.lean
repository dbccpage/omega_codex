import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.GermHypotheses

set_option autoImplicit false

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp
open DworkFamily.St (Ind localGaloisSubgroup pullbackToLocalGalois)
noncomputable section
namespace ArtinGalois.BNodes

def ForAllGlobalDataNine (X : ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
    (d7 : I7 d6) (d8 : I8 d7), I9 d8 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] d1 d2 d3 d4 d5 d6 d7 d8 d9, X p d1 d2 d3 d4 d5 d6 d7 d8 d9
def ForAllGlobalDataTen (X : ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
    (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), AuxiliaryFieldDatum d9 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] d1 d2 d3 d4 d5 d6 d7 d8 d9 d10, X p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10

def Lam : Prop := ForAllGlobalDataNine fun _ _ _ _ _ _ _ _ _ _ d9 => LamExists d9
def ForAllGlobalDataEight (X : ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
    (d7 : I7 d6), I8 d7 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] d1 d2 d3 d4 d5 d6 d7 d8, X p d1 d2 d3 d4 d5 d6 d7 d8
def SeedRed : Prop := ForAllGlobalDataEight fun _ _ _ _ d3 _ _ _ d7 d8 => RedIs d7.kk d8.r0 d3.residualCharpoly
def SeedConjugateSelfDual : Prop := ForAllGlobalDataEight fun _ _ _ _ _ _ _ _ d7 d8 => IsConjugateSelfDual₃ d7.kk d8.r0
def SeedUnr : Prop := ForAllGlobalDataEight fun p _ _ _ _ _ _ d6 d7 d8 =>
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → RegularReciprocity.St.UnrAt (d7.kk ⊔ d6.Mt) P d8.r0
def SeedStep : Prop := ForAllGlobalDataEight fun _ _ _ _ d3 d4 _ _ d7 d8 => HasStepHodgeTateWeights d7.kk d3.b d4.κ d8.r0
def SeedSingleBreak : Prop := B1_1 → ForAllGlobalDataEight fun p _ _ d2 d3 d4 _ _ d7 d8 =>
  (∀ P, Over p P → LieOverSamePlace d2.k P d3.v0 → ∀ j' : Qb →+* Ql p, Ind j' P → ∀ i,
    Break (localGaloisSubgroup j' d7.kk P) (pullbackToLocalGalois j' d8.r0) d4.κ i ↔ i = 1) ∧
  (∀ P, Over p P → LieOverSamePlace d2.k P d3.v1 → ∀ j' : Qb →+* Ql p, Ind j' P → ∀ i,
    ¬ Break (localGaloisSubgroup j' d7.kk P) (pullbackToLocalGalois j' d8.r0) d4.κ i)
def Seed : Prop := B1_1 → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7), d8.Claims
def Omega : Prop := LemmaB1_1 → CharactersWithLocalConditions.Chebotarev → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2)
  (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7), LemmaB2_2 d8
def RigidityReduction : Prop := ThorneAdjointSelmerVanishing → ArtinGalois.BMid.LemmaB3_1 → ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ d9 d10 => PropB2_4 d9 d10) →
  ForAllGlobalDataNine (fun _ _ _ _ _ _ _ _ _ _ d9 => CExists d9 ∧ AxisExist d9) →
  (∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6)
    (d8 : I8 d7), d8.Claims) → LemmaB8_1
def ExtensionStepReduction : Prop := PolExt → ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ d9 d10 => PropB2_4 d9 d10) →
  ForAllGlobalDataNine (fun _ _ _ _ _ _ _ _ _ _ d9 => CExists d9 ∧ AxisExist d9) → ForAllGlobalDataTen fun _ _ _ _ _ _ _ _ _ _ _ d10 => PropB8_2 d10
def ImpAll : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) →
  (∀ m, (Q m).Ok p m d9.F) → ∃ Gm : Germ S.E d11.gs, Imp d9 S r₀ Q Gm ∧
    ∀ (K0 : Fld) [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)], d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L → ImpF2 d8 d9 S.E Gm K0
def LinkedTempered : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3), d4.f.Tempered
def PatchingReduction : Prop := LinkedTempered → ImpAll → LemmaB8_1 → ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ _ d10 => PropB8_2 d10) → ArtinGalois.Newton.TheoremB7_4 →
  ArtinGalois.BMid.FullAll → DataExist → RegularReciprocity.St.LocalComponentsWellDefined →
  ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂ → ArtinGalois.BEnd.InCycBC → ForAllGlobalDataTen fun _ _ _ _ _ _ _ _ _ _ _ d10 => PropB8_3 d10
def MultiplicityOneReduction : Prop := ArtinGalois.BEnd.InCycBC → ArtinGalois.BEnd.CyclicWeakAutomorphicInduction → ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂ → RegularReciprocity.St.LocalComponentsWellDefined → ArtinGalois.BEnd.LemmaB9_1
def I6ClaimsAll : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5), d6.Claims
def MainTheoremFromGlobalData : Prop := ArtinGalois.BEnd.LemmaB9_1 → DataExist → ArtinGalois.BMid.SetupAll → RegularReciprocity.St.LocalComponentsWellDefined → I6ClaimsAll →
  ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ _ d10 => PropB8_3 d10) → ArtinGalois.BEnd.TheoremB0_1
def SecondaryTheoremFromMain : Prop := ArtinGalois.BEnd.TheoremB0_1 → ArtinGalois.BEnd.TheoremB0_2' → DataExist → (∀ d1 : I1, ∀ d2 : I2 d1, I3.Infinite d2) →
  (∀ d1 : I1, ∀ d2 : I2 d1, d2.Claims) → ArtinGalois.BEnd.QuadraticCompositumIsBaseField → RegularReciprocity.St.LocalComponentsWellDefined → ArtinGalois.BEnd.TheoremB0_3'
def ReductionToRankTwo : Prop := B1_1 → ArtinGalois.Loc.ApproxFacts → ArtinGalois.BEnd.IncomparableSubsetsNoBreak → ArtinGalois.BEnd.CharacterSumsConnected

end ArtinGalois.BNodes
