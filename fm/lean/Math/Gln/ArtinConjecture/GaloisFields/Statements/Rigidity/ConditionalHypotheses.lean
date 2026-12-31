import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.EvenSurjective
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.CoefficientExtension
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremMeasure
import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.HassePrinciple
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.CharacterAtPrimes
import Gln.ArtinConjecture.SolubleLayers.Main.LargeScalars

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
open DworkFamily.St (Qb Ql)
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section
namespace ArtinGalois.BNodes3

def Emb {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} (d3 : I3 p d1 d2) : Prop := ∀ x, ArtinSoluble.Qb.toC x = d3.ι (d3.j x)

def LemmaB8_1L (C : Cond) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → Emb d3 →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E → ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  (∀ᶠ m in Filter.atTop, S.Full (Q m).φ) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A),
  (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
  ∀ ρ ρ', DeformationOfType S.E A S.δ S.s d9.F Q r₀ d ρ → DeformationOfType S.E A S.δ S.s d9.F Q r₀ d ρ' →
    ∃ X : GL (Fin p) A, ∀ g ∈ EventuallyGaloisSequences d9.F, ρ' g = X * ρ g * th (ultralimitQuadraticCharacter S.δ g) X⁻¹

def PropB8_3L (C : Cond) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → Emb d3 →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E → ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ K0 : DworkFamily.St.Fld, d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L → ∀ [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt)],
  ∃ Sm : RamanujanSelberg.RealIsobaricSum ↥(K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt), ∀ (P : Ideal DworkFamily.St.Zb) (v : RamanujanSelberg.Pl ↥(K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt)),
    P.IsMaximal → (p : DworkFamily.St.Zb) ∉ P → v.asIdeal = P.under (𝓞 ↥(K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt)) →
      ArtinGalois.Aut.Matches d3.ι Sm (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁) P v

def CEx (C : Cond) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4),
  ∃ d6 : I6 d5, ∀ d7 : I7 d6, ∃ d8 : I8 d7, C _ _ _ _ _ _ _ _ d8

def RigidityUnderCondition : Prop := ∀ C : Cond, ImpLarge C → SeedStep → ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ _ d10 => PropB8_2 d10) →
  ArtinGalois.Newton.LemmaB7_1 → ArtinGalois.Newton.LemmaB7_2 → LemmaB8_1L C
def LinkUnderCondition : Prop := ∀ C : Cond, LinkedTempered → ImpLarge C → LemmaB8_1L C →
  ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ _ d10 => PropB8_2 d10) → ArtinGalois.Newton.TheoremB7_4 → ArtinGalois.BMid.FullAll → DataExist →
  RegularReciprocity.St.LocalComponentsWellDefined → ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂ → ArtinGalois.BEnd.InCycBC → PropB8_3L C

def TheoremB0_1e : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (K0 : DworkFamily.St.Fld),
  Emb d3 → d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L → ∀ [NumberField ↥(K0 ⊔ d2.k')], ∃ S : RamanujanSelberg.RealIsobaricSum ↥(K0 ⊔ d2.k'),
    ∀ (P : Ideal DworkFamily.St.Zb) (v : RamanujanSelberg.Pl ↥(K0 ⊔ d2.k')), P.IsMaximal → (p : DworkFamily.St.Zb) ∉ P → v.asIdeal = P.under (𝓞 ↥(K0 ⊔ d2.k')) →
      (∀ l : ℕ, l.Prime → (l : DworkFamily.St.Zb) ∈ P → UnrIn (d1.L ⊔ d2.k') l ∧
        ∀ w : RamanujanSelberg.Pl d2.k, (l : 𝓞 d2.k) ∈ w.asIdeal → ArtinGalois.Aut.Unr w d4.f.φ) →
      ArtinGalois.Aut.Matches d3.ι S d4.r P v
def I3EmbEx : Prop := ArtinGalois.BNodes2.InfinitelyManyPrimesOfChebotarev → CharactersWithLocalConditions.Chebotarev → ∀ (d1 : I1) (d2 : I2 d1) (M : ℕ), ∃ p > M, ∃ _ : Fact p.Prime, ∃ d3 : I3 p d1 d2, Emb d3
def LinkTheoremUnderCondition : Prop := ∀ C : Cond, ArtinGalois.BEnd.LemmaB9_1 → DataExist → CEx C → ArtinGalois.BMid.SetupLarge → RegularReciprocity.St.LocalComponentsWellDefined →
  I6ClaimsAll → PropB8_3L C → TheoremB0_1e
def MainExistenceUnderCondition : Prop := TheoremB0_1e → ArtinGalois.BEx.TheoremB0_2V → ArtinGalois.AutomorphyLiftingGlobalData.FloorFin → DataExist → I3EmbEx → (∀ d1 : I1, ∀ d2 : I2 d1, d2.Claims) →
  ArtinGalois.BEnd.QuadraticCompositumIsBaseField → RegularReciprocity.St.LocalComponentsWellDefined → ArtinGalois.BEnd.TheoremB0_3'
def Spread : Cond := fun _ _ _ _ _ _ _ _ _ d8 => d8.Spread
def SpreadEx : Prop := ArtinGalois.BNodes7.H1SurjectsOntoLocalClasses → ArtinGalois.BNodes12.CrystallineCharacterExistsGeSeven →
  I6ClaimsAll → CEx Spread

end ArtinGalois.BNodes3
