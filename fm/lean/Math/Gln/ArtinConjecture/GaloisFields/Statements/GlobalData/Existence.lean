import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.BrauerHassePrinciple
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.CharacterAtPrimes
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.EvenSurjective

set_option autoImplicit false

open ArtinGalois.Data
open DworkFamily.St (Fld AbsGaloisRat)
noncomputable section
namespace ArtinGalois.BNodes13

def DihedralClassExists : Prop := ArtinGalois.BNodes7.H1SurjectsOntoLocalClasses → CharactersWithLocalConditions.Chebotarev → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2)
  (d4 : I4 d3) (d5 : I5 d4), Nonempty (I6 d5)
def TwoStepTowerExists : Prop := (∀ (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (Fs : Fld), (∀ l ∈ T, l.Prime) → LemmaB2_1 p T T' Fs) →
  ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5), Nonempty (I7 d6)
def SpreadWeightsExist : Prop := ArtinGalois.BNodes12.CrystallineCharacterExistsGeSeven → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6), Nonempty (I8 d7)
def AuxiliaryFieldDatumExists : Prop := (∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7), LemmaB2_2 d8) →
  ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6)
  (d8 : I8 d7) (d9 : I9 d8), Nonempty (AuxiliaryFieldDatum d9)
def ReflectionPrimesExistOfChebotarev : Prop := CharactersWithLocalConditions.Chebotarev → ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (gs : Finset AbsGaloisRat),
  (∀ g ∈ gs, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g ∧ General (p := p) d2.E g) → ∃ d11 : ReflectionTowerDatum d10, d11.gs = gs
def DataJoin : Prop := ArtinGalois.BNodes2.SplitUnramifiedFieldOfChebotarev → ArtinGalois.BNodes2.InfinitelyManyPrimesOfChebotarev → DihedralClassExists → TwoStepTowerExists → SpreadWeightsExist → ArtinGalois.BNodes6.LargeEx → AuxiliaryFieldDatumExists → ReflectionPrimesExistOfChebotarev →
  CharactersWithLocalConditions.Chebotarev → ArtinGalois.BNodes7.H1SurjectsOntoLocalClasses → ArtinGalois.BNodes12.CrystallineCharacterExistsGeSeven →
  (∀ (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (Fs : Fld), (∀ l ∈ T, l.Prime) → LemmaB2_1 p T T' Fs) →
  (∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
    (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7), LemmaB2_2 d8) → DataExist

end ArtinGalois.BNodes13
