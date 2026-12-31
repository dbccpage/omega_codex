import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.PrimeFieldLargePrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open PolarisedDeformation (eta)
open EllipticTateModule (IsOpenKernelHom)
open TotallyRealModularity.SerreNebentypus (IsTeichmullerCharacter eQ)
open TotallyRealModularity.G (IsResiduallyAutomorphicOverCM LargeResidualData HasLargeImage₂ ResidualPotentialAutomorphy LgK entriesInPrimeField IsAttachedToParallelWeightForm ek)
noncomputable section
namespace TotallyRealModularity.H
variable {l : ℕ} [Fact l.Prime]
def ResidualPotAutomorphyPrimeField₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (F X : Fld) (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) k₀ Y,
  6 < l → TR F → FiniteDimensional ℚ X → GalOver F X → LargeResidualData entriesInPrimeField F ρb k₀ Y → (∀ g ∈ Gal F, ek l g * (ρb g).val.det = 1) →
  ∃ (K E₀ L : Fld) (_ : NumberField L) (_ : IsCMField L), L = K ⊔ E₀ ∧ GalOver F K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧
    HasLargeImage₂ (Gal L) ρb k₀ Y ∧ IsResiduallyAutomorphicOverCM ι L ρb ∧ (Gal (cyc l)).relIndex (Gal L) = (Gal (cyc l)).relIndex (Gal F) ∧
    ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ K ∧ B ≤ X ∧ LinearlyDisjointFromGalois B L X
structure PotCrystallineAnyRamificationRep (F : Fld) (R : Rep 2 (Ol l)) : Prop where
  rep : IsRep (Gal F) R
  ae : AutomorphyLifting.UnrAe F R
  pcr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P R ∧ PadicHodge.D.dR 2 l F P R (eta l 2)
def FontaineMazurWeightTwo : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F N : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) k₀ Y,
  C < l → TR F → TR N → SolStep F N → 4 < (Gal (cyc l)).relIndex (Gal N) →
  (∀ g ∈ Gal N, eps l g * (gen R g).val.det = 1) → PotCrystallineAnyRamificationRep F R → LargeResidualData entriesInPrimeField F (red R) k₀ Y → IsAttachedToParallelWeightForm (F := F) 1 ι R
def FontaineMazurAnyRamificationImplication : Prop := AutomorphyLifting.X.LiftMF → LgK → G.DisjointCMDescent → G.SolubleDescentParallelWeight → ResidualPotAutomorphyPrimeField₂ → FontaineMazurWeightTwo
def LiftG3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : G → ℤ_[l]ˣ) (F : Fld) (i : ZMod l →+* kl l) (s : Rep 2 (ZMod l)) k₀, 6 < l →
  TR F → IsOpenKernelHom (Gal F) s → LargeResidualData entriesInPrimeField F (push i s) k₀ 1 → IsTeichmullerCharacter (Gal F) w → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) →
  (∀ g ∈ Gal F, SerreNebentypus.eZ w g * (s g).val.det = 1) →
  ∃ R : Rep 2 (Ol l), PotCrystallineAnyRamificationRep F R ∧ (∀ g ∈ Gal F, eQ w g * (gen R g).val.det = 1) ∧ ∀ g ∈ Gal F, red R g = push i s g
def PotCrystallineLiftOfLocalPoints : Prop := SerreNebentypus.T.KhareWintenbergerNebentypus → LocalComponentAtL → LocalComponentAwayFromL → SerreNebentypus.T.NebentypusSteinbergFamily → SerreNebentypus.T.NebentypusInertiaDichotomy → FinitenessOverCMField → LgK → ResidualPotentialAutomorphy 6 entriesInPrimeField → PtI → ReducibleLocalLiftExists → PtV → LiftG3
def TwU : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (θ : G → (Ol l)ˣ),
  TR F → IsRep (Gal F) R → IsOpenKernelHom (Gal F) θ → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → θ c = 1) → IsAttachedToParallelWeightForm (F := F) 1 ι R →
  IsAttachedToParallelWeightForm (F := F) 1 ι (TensorProductLifting.tw R θ)
def PsiEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : G → ℤ_[l]ˣ) (F : Fld), l ≠ 2 → TR F → IsTeichmullerCharacter (Gal F) w →
  (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) → 8 < (Gal (cyc l)).relIndex (Gal F) → ∃ (ψ : G → ℤ_[l]ˣ) (N : Fld),
    IsTeichmullerCharacter (Gal F) ψ ∧ (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ψ c = 1) ∧ TR N ∧ SolStep F N ∧ (∀ g ∈ Gal N, w g * ψ g ^ 2 = 1) ∧
    4 < (Gal (cyc l)).relIndex (Gal N)
def SerreAllOf : Prop := LiftG3 → FontaineMazurWeightTwo → TwU → PsiEx → SerreNebentypus.T.NebentypusFormOfModel → WeightTwoIffInfinitesimalCharacter → NumberFieldModelExists → SerreAll
end TotallyRealModularity.H
