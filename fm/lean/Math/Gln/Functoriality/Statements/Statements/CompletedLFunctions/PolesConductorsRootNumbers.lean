import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLift
import Gln.Functoriality.Statements.Statements.LocalLanglands.Conductors
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
open NumberField IsDedekindDomain Complex Filter Matrix
open scoped Classical
noncomputable section
namespace CompletedLFunctionResults
open RamanujanSelberg hiding HasInfinitesimalCharacter
open AutomorphicRepresentation
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec)
def globalConductorNorm (χ : Fam F n) : ℝ := (|discr F| : ℤ) ^ n * ∏ᶠ v, q v ^ WeilDeligneDictionary.cond (χ.fin v)
def Root (χ : Fam F n) : Prop := (∀ᶠ v in cofinite, WeilDeligneDictionary.cond (χ.fin v) = 0) ∧
  ∃ W : ℂ, ‖W‖ = 1 ∧ ∀ A s, globalEpsilon ε A χ s = W * (globalConductorNorm χ : ℂ) ^ (1 / 2 - s)
def HasFrobeniusEigenvalues (ψ : Fam F n) (b : Pl F → Multiset ℂ) : Prop :=
  ∀ᶠ v in cofinite, (ψ.fin v).Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ((ψ.fin v).ρ Φ).charpoly.roots = b v
def OccursWithMultiplicity (m : ℕ) (d b : Pl F → Multiset ℂ) : Prop := ∃ r, TransferCuspidality.Aut r ∧ TransferCuspidality.Iso b (m • d + r)
variable (F)
def Orders : Prop := ∀ n (ψ : Fam F n) b, Formal rec ψ {0} → HasFrobeniusEigenvalues ψ b →
  (∀ T, Nice ε ψ T → ∀ t m, m ≤ T.count t ↔ OccursWithMultiplicity m (contra t fun _ => {1}) b) ∧
  ∀ n' (π' : Rep F n') a' φ' χ T, π'.IsUnitaryCuspidalWithSatake a' → π'.Rec rec φ' → ψ.IsTensorFamily φ' χ → Weak ε χ T →
    ∀ t m, m ≤ T.count t ↔ OccursWithMultiplicity m (contra t a') b
def RootNumber : Prop := ∀ n r (m : Fin r → ℕ) (σ : ∀ i, Rep F (m i)) (ψ : Fam F n), ψ.IsIsobaricSum rec σ 0 → Root ε ψ ∧
  ∀ n' r' (m' : Fin r' → ℕ) (σ' : ∀ i, Rep F (m' i)) (ψ' : Fam F n') χ, ψ'.IsIsobaricSum rec σ' 0 → ψ.IsTensorFamily ψ' χ → Root ε χ
def ArtinFunctionalEquation : Prop := ∀ (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ), Continuous ρ → (∃ φ : Fam F N, φ.Gal ρ) ∧
  ∀ (φ φ' : Fam F N) (A : Aux F), φ.Gal ρ → IsDualParameterFamily φ φ' → Root ε φ ∧ (∀ᶠ v in cofinite, epsAt ε A φ v = 1) ∧
    (∀ ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ, (∀ g, (ρ' g).val = (ρ g⁻¹).valᵀ) →
      ∀ v (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v) s, InverseLocalLFactor₂ A φ (.inl v) s = Φ.euler ρ' ((q v : ℂ) ^ (-s))) ∧
    ∃ Λ Λ' : ℂ → ℂ, Meromorphic Λ ∧ Meromorphic Λ' ∧ (∀ s : ℂ, 1 < s.re → HasCompletedEulerProduct A φ s (Λ s) ∧ HasCompletedEulerProduct A φ' s (Λ' s)) ∧
      (∀ᶠ s in codiscrete ℂ, Λ s = globalEpsilon ε A φ s * Λ' (1 - s)) ∧ ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → meromorphicOrderAt Λ s = 0
variable (K : Type) [Field K] [NumberField K] [Algebra F K]
def EpsInd : Prop := ∀ n (π : Rep K n) φ (ψ : Fam F (n * Module.finrank F K)) (A : Aux F) (B : Aux K), π.Cuspidal → π.Rec rec φ →
  φ.Ind ψ → B.c.val = algebraMap F K A.c → globalEpsilon ε A ψ = globalEpsilon ε B φ ∧
  ∀ n' (π' : Rep F n') φ' (ψ' : Fam K n') χ χ', π'.Cuspidal → π'.Rec rec φ' → φ'.Res ψ' → ψ.IsTensorFamily φ' χ → φ.IsTensorFamily ψ' χ' →
    globalEpsilon ε A χ = globalEpsilon ε B χ'
def CondInd : Prop := ∀ n (π : Rep K n) φ (ψ : Fam F (n * Module.finrank F K)), π.Cuspidal → π.Rec rec φ → φ.Ind ψ →
  (∀ A B, (∀ᶠ v in cofinite, epsAt ε A ψ v = 1) ∧ ∀ᶠ w in cofinite, epsAt ε B φ w = 1) ∧ globalConductorNorm ψ = globalConductorNorm φ ∧
  ∀ n' (π' : Rep F n') φ' (ψ' : Fam K n') χ χ', π'.Cuspidal → π'.Rec rec φ' → φ'.Res ψ' → ψ.IsTensorFamily φ' χ → φ.IsTensorFamily ψ' χ' →
    (∀ A B, (∀ᶠ v in cofinite, epsAt ε A χ v = 1) ∧ ∀ᶠ w in cofinite, epsAt ε B χ' w = 1) ∧ globalConductorNorm χ = globalConductorNorm χ'
def PoleOrdersRootNumbersArtin : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Orders F ε rec ∧ RootNumber F ε rec ∧ ArtinFunctionalEquation F ε ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], EpsInd F ε rec K ∧ CondInd F ε rec K
def DedekindZetaAsAutomorphicL : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (π : Rep F 1) φ (A : Aux F) s,
  π.Cuspidal → IsAbs π 0 → π.Rec rec φ → globalEpsilon ε A φ s = (|discr F| : ℤ) ^ (1 / 2 - s) ∧ (1 < s.re → HasCompletedEulerProduct A φ s
    (Gammaℝ s ^ InfinitePlace.nrRealPlaces F * Gammaℂ s ^ InfinitePlace.nrComplexPlaces F * dedekindZeta F s))
def Dirichlet : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
  (∃ π : Rep ℚ 1, π.IsUnitaryCuspidalWithSatake fun v => {χ (Ideal.absNorm v.asIdeal)}) ∧
  ∀ (π : Rep ℚ 1) φ (A : Aux ℚ) s, π.Cuspidal → π.HasSatakeFamily (fun v => {χ (Ideal.absNorm v.asIdeal)}) → π.Rec rec φ →
    globalEpsilon ε A φ s = χ.rootNumber * N ^ (1 / 2 - s) ∧ (1 < s.re → HasCompletedEulerProduct A φ s (χ.completedLFunction s))
def ParameterOperationsExist : Prop := LocalCorrespondence.LLC ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → WellDefined rec ∧ ∀ (F : Type) [Field F] [NumberField F],
  (∀ r (m : Fin r → ℕ) (σ : ∀ i, Rep F (m i)), (∀ i, (σ i).Cuspidal) → ∃ ψ : Fam F (∑ i, m i), ψ.Sum rec σ) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] n,
    (∀ (π : Rep K n) φ, π.Cuspidal → π.Rec rec φ → ∃ ψ : Fam F (n * Module.finrank F K), φ.Ind ψ) ∧
    ∀ φ : Fam F n, ∃ ψ : Fam K n, φ.Res ψ
def FrobOps : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F],
  (∀ n (π : Rep F n) φ b, π.Rec rec φ → π.HasSatakeFamily b → HasFrobeniusEigenvalues φ b) ∧ (∀ n (ψ : Fam F n), Formal rec ψ {0} → ∃ b, HasFrobeniusEigenvalues ψ b ∧ TransferCuspidality.Aut b) ∧
  (∀ k (φ : Fam F 2) ψ α β, HasFrobeniusEigenvalues φ (TransferCuspidality.two α β) → φ.Sym k ψ → HasFrobeniusEigenvalues ψ (TransferCuspidality.sym α β k)) ∧
  (∀ n (φ : Fam F n) b, HasFrobeniusEigenvalues φ b → (∀ n' (φ' : Fam F n') b' ψ, HasFrobeniusEigenvalues φ' b' → φ.IsTensorFamily φ' ψ → HasFrobeniusEigenvalues ψ (TransferCuspidality.tensorSatake b b')) ∧
    (∀ l (ψ : Fam F l), 0 < n → IsAdjointFamily φ ψ → HasFrobeniusEigenvalues ψ (TransferCuspidality.ad b)) ∧ ∀ l (ψ : Fam F l), IsSymmetricSquare φ ψ → HasFrobeniusEigenvalues ψ fun v => CyclicBaseChange.sym2 (b v)) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] n, (∀ (φ : Fam F n) (ψ : Fam K n) b, HasFrobeniusEigenvalues φ b → φ.Res ψ → HasFrobeniusEigenvalues ψ (TransferCuspidality.bc K b)) ∧
    ∀ (π : Rep K n) φ (ψ : Fam F (n * Module.finrank F K)) b, π.Cuspidal → π.Rec rec φ → HasFrobeniusEigenvalues φ b → φ.Ind ψ → HasFrobeniusEigenvalues ψ (TransferCuspidality.automorphicInductionSatake F b)
def TrivialAndDirichletConductors : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  (∀ (F : Type) [Field F] [NumberField F], (∃ π : Rep F 1, π.Cuspidal ∧ π.Unitary ∧ IsAbs π 0) ∧
    ∀ (π : Rep F 1) φ, π.Cuspidal → IsAbs π 0 → π.Rec rec φ → globalConductorNorm φ = (|discr F| : ℤ)) ∧
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (π : Rep ℚ 1) φ, χ.IsPrimitive → π.IsUnitaryCuspidalWithSatake (fun v => {χ (Ideal.absNorm v.asIdeal)}) →
    π.Rec rec φ → globalConductorNorm φ = N
def Complements : Prop := PoleOrdersRootNumbersArtin ∧ DedekindZetaAsAutomorphicL ∧ Dirichlet ∧ ParameterOperationsExist ∧ FrobOps ∧ TrivialAndDirichletConductors
end CompletedLFunctionResults
