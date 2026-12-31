import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.GermHypotheses

set_option autoImplicit false

open scoped Classical
open ArtinGalois.Data
open DworkFamily.St (Fld)
open scoped Matrix
noncomputable section
namespace ArtinGalois.BNodes2

def TotallyComplexNotCMClaims : Prop := ∀ d1 : I1, d1.Claims
def SplitUnramifiedFieldClaims : Prop := ∀ (d1 : I1) (d2 : I2 d1), d2.Claims
def SplitUnramifiedFieldOfChebotarev : Prop := CharactersWithLocalConditions.Chebotarev → ∀ (d1 : I1) (S : Finset ℕ), (∀ l ∈ S, l.Prime) → ∃ d2 : I2 d1, d2.S = S
def InfinitelyManyPrimesOfChebotarev : Prop := CharactersWithLocalConditions.Chebotarev → ∀ (d1 : I1) (d2 : I2 d1), I3.Infinite d2
def B1_2p : Prop := ∀ (p : ℕ) [Fact p.Prime] (b κ : ℕ) (H : Subgroup (DworkFamily.St.Γ p)) (U : DworkFamily.St.LocalGaloisMatrixFunction p (2 * b + 1)) r N, 0 < κ →
  (∀ γ, DworkFamily.St.HasHodgeTateWeightMultiset H U γ (stepWeights b κ)) → PadicHodge.IsWeilDeligneRepOf H U r N →
  (∀ V : Submodule (DworkFamily.St.PadicAlgClosure p) (Fin (2 * b + 1) → DworkFamily.St.PadicAlgClosure p), (∀ g ∈ H, (∃ a c, PadicHodge.Deg g a c) → ∀ v ∈ V, (r g) *ᵥ v ∈ V) →
    (∀ v ∈ V, N *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) → ∀ i, ¬ Break H U κ i
def LinkedFormNoBreak : Prop := B1_2p → (∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3),
    HasStepHodgeTateWeights d2.k d3.b d4.κ d4.r) → RegularReciprocity.St.LocalComponentsWellDefined → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3), d4.Claims
def DihedralStepTotallyRealClaims : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5),
  d6.Claims
def TwoStepTowerUnramifiedClaims : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
  (d7 : I7 d6), d7.Claims
def AuxiliaryDataOfLocalClasses : Prop := LemmaB1_1 → CharactersWithLocalConditions.ExtensionWithPrescribedCompletions → ∀ (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (Fs : Fld), (∀ l ∈ T, l.Prime) →
  LemmaB2_1 p T T' Fs
def GlobalDataAuxiliaryProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
  (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9), LemmaB2_3 d10
def CAx : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
  (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), CExists d9 ∧ AxisExist d9 ∧ ∀ d10 : AuxiliaryFieldDatum d9, ReflGood d9 d10
def LargeFieldClaims : Prop := (∀ (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (Fs : Fld), (∀ l ∈ T, l.Prime) → LemmaB2_1 p T T' Fs) →
  ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6)
  (d8 : I8 d7), LargeExist d8 ∧ ∀ d9 : I9 d8, d9.Claims
def ReflectionPrimesClaims : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
  (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (d11 : ReflectionTowerDatum d10), d11.Claims
def GlobalDataPropertyOfFirstStep : Prop := (∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
  (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), LamExists d9) → GlobalDataAuxiliaryProperty →
  ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6)
  (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9), PropB2_4 d9 d10

end ArtinGalois.BNodes2
