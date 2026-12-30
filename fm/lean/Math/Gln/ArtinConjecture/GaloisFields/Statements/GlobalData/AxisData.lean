import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.ConnectConjugation
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.AbsoluteIrreducibility
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.CharacterAtPrimes
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.EvenSurjective
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.BMid ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Loc
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData
section
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}
def ReflectionExistsGeneral (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) : Prop := (∃ g, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g) ∧
    (∀ g, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g → General (p := p) d2.E g →
      ∃ O : Set AbsGaloisRat, IsOpen O ∧ g ∈ O ∧ ∀ h ∈ O, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω h → General (p := p) d2.E h) ∧
    ∀ O : Set AbsGaloisRat, IsOpen O → (∃ h ∈ O, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω h) →
      ∃ h ∈ O, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω h ∧ General (p := p) d2.E h
def PropB2_4ab (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) : Prop :=
  ∀ c : AbsGaloisRat, d9.IsAdaptedConjugation c → ∀ Pv : Ideal Zb, SmallV d8 Pv → ∀ (dW : ℕ) (a : AbsGaloisRat → Fin dW → ℤ_[p]),
  IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c Pv dW a → ∀ tt : Fin p → AbsGaloisRat, Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt →
  (AbsIrr (d9.K ⊔ d10.Ω) (fun g => (d8.r0 g).val) ∧ AbsIrr (d9.K ⊔ d10.Ω) (Vax tt (d2.k ⊔ d9.F ⊔ d6.M) a)) ∧
  ((∃ g, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g) ∧
    (∀ g, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g → General (p := p) d2.E g →
      ∃ O : Set AbsGaloisRat, IsOpen O ∧ g ∈ O ∧ ∀ h ∈ O, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω h → General (p := p) d2.E h) ∧
    ∀ O : Set AbsGaloisRat, IsOpen O → (∃ h ∈ O, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω h) →
      ∃ h ∈ O, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω h ∧ General (p := p) d2.E h) ∧ True
end
def Claims2 : Prop := LemmaB1_3 ∧ AuxiliaryDataForAllPrimeSets ∧ (∀ d : I1, d.Claims) ∧ (∀ (d1 : I1) (d : I2 d1), d.Claims) ∧
  AllData fun _ _ _ _ _ d4 _ d6 d7 d8 => d4.Claims ∧ d6.Claims ∧ d7.Claims ∧ d8.Claims ∧ LargeExist d8 ∧ ∀ d9 : I9 d8, d9.Claims ∧ AxisExist d9 ∧
    ∀ d10 : AuxiliaryFieldDatum d9, PropB2_4ab d9 d10 ∧ CExists d9
def AxisLargeFieldPreliminaryStep : Prop := Claims2 → DataExist → PiLoc → LemmaB4_1 → ProjFacts → PropB4_2form → PropB4_2seed → LargeFieldPreliminary
def AxisLargeFieldChoiceStep : Prop := Claims2 → PiLoc → UnramifiedSatakeCompatibility → ConnMove → SlopesRes → ProjFacts → ApproxFacts → PropB5_3 → LargeFieldPreliminary → LargeFieldChoice
def C_setup : Prop := Claims2 → ProjFacts → LargeFieldChoice → B4_3 → PropB5_4 → LemmaB5_5 → PropB6_1 → LemmaB6_2 → SetupAll
def C_full : Prop := Claims2 → FullAll
def C_b82 : Prop := ArtinGalois.B8.PolExt → ArtinGalois.BNodes.ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ d9 d10 => PropB2_4ab d9 d10) →
  ArtinGalois.BNodes.ForAllGlobalDataNine (fun _ _ _ _ _ _ _ _ _ _ d9 => CExists d9 ∧ AxisExist d9) →
  ArtinGalois.BNodes.ForAllGlobalDataTen fun _ _ _ _ _ _ _ _ _ _ _ d10 => ArtinGalois.BImp.PropB8_2 d10
def C_24b : Prop := ArtinGalois.BNodes16.AntiCyc → ArtinGalois.BNodes18.AntiCycRank1 → ArtinGalois.BNodes2.GlobalDataAuxiliaryProperty →
  ArtinGalois.BNodes.ForAllGlobalDataTen fun _ _ _ _ _ _ _ _ _ _ d9 d10 => ReflectionExistsGeneral d9 d10
def ConjugationExistsOfOnto : Prop := ArtinGalois.BNodes6.I9Onto → ArtinGalois.BNodes.ForAllGlobalDataNine fun _ _ _ _ _ _ _ _ _ _ d9 => CExists d9
def C_axis : Prop := ArtinGalois.BNodes.ForAllGlobalDataNine fun _ _ _ _ _ _ _ _ _ _ d9 => AxisExist d9
def CrystallineCharacterUniqueOfExists : Prop := ArtinGalois.BNodes12.CrystallineCharacterExistsGeSeven → ArtinGalois.BNodes12.CrystallineCharacterUniqueGeSeven
def QuadraticCompositumOfBaseData : Prop := (∀ (d1 : I1) (d : I2 d1), d.Claims) → ArtinGalois.BEnd.QuadraticCompositumIsBaseField
end ArtinGalois.AutomorphyLiftingGlobalData
