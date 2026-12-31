import Gln.Functoriality.TensorProducts.Statements.TensorRigidity
import Gln.Functoriality.AllFields.Statements.Statement
import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.ModerateGrowth
open NumberField
namespace AutomorphicRepresentation.TransfersOverAllFields
open RamanujanSelberg
section
variable (F : Type) [Field F] [NumberField F] (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec)
def Ram6 : Prop := ∀ n (π : Rep F n) φ, π.Cuspidal → π.Unitary → π.Rec rec φ →
  n ≤ 6 ∨ (∃ v, (φ.fin v).IsTemperedParameter) ∨ (∃ τ, HasExponentRealPart (φ.inf τ) 0) ∨
    (∃ v C, ∀ w i j, ‖(φ.fin v).ρ w i j‖ ≤ C) ∨ (∃ v t, (φ.fin v).IsEssentiallyDiscreteParameter t) ∨
    (∃ τ b l s, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) (φ.inf τ) b l s ∧ ∀ i j, ∃ d : ℤ, (s i + l i / 2 - (s j + l j / 2)).re = d) →
  π.Tempered ∧ φ.Tempered ∧ ∀ v a, π.HasSatakeParameters v a → ∀ z ∈ a, ‖z‖ = 1
def Clauses (A : Notion) : Prop :=
  Tensor F rec A ∧ SymPower F rec A ∧ Ram6 F rec ∧ StrongArtin F rec (fun _ _ => True) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], Induction F rec A K ∧ BaseChange F rec A K
open TransferCuspidality.R in
def Crit : Prop := PoleCrit F rec ∧ SymCrit F rec ∧ SymmetricPowerPoleCriterion F rec ∧ GalCheck F rec ∧ TensorRepresentationCriterion F rec ∧ SelfCrit F rec ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K],
    BaseChangeCuspidalityCriterion F rec K ∧ BaseChangeCuspidalOfSymSixCuspidal F rec K ∧ AutomorphicInductionCriterion F rec K ∧ CycCrit F rec K ∧ MackeyCrit F rec K
def ArtinL : Prop := ∀ (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) φ, Continuous ρ → ρ ≠ 1 →
  (∀ W : Submodule ℂ (Fin N → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val.mulVec y ∈ W) → W = ⊥ ∨ W = ⊤) → Fam.Gal ρ φ → CompletedLFunctionResults.Nice ε φ 0
def GL2 : Prop := (GT.Ramanujan F ∧ GT.RamanujanAll F ∧ GT.SelbergReal F ∧ GT.SelbergComplex F) ∧
  GT.RamanujanMod F ∧ GT.RamanujanAllMod F ∧ GT.SelbergRealMod F ∧ GT.SelbergComplexMod F
end
def Main : Prop := LocalCorrespondence.LLC ∧ Langlands ∧ LanglandsConv ∧ RecUnique ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → WellDefined rec ∧
  Isobaric rec (fun rec _ _ _ _ => Rep.Rec rec) ∧ Rigid rec (fun rec _ _ _ _ => Rep.Rec rec) ∧
  ∀ (F : Type) [Field F] [NumberField F],
    Clauses F rec (Automorphic rec fun rec _ _ _ _ => Rep.Rec rec) ∧ Crit F rec ∧ TensorAll F rec ∧ TensorRigid F rec ∧ ArtinL F ε
def Cor : Prop := ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.ArtinIf F (fun _ _ => True) ∧ GL2 F ∧
  CompletedLFunctionResults.SatoTate F ∧ CompletedLFunctionResults.TrichotomySatoTateRankTwo F ∧ ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], CompletedLFunctionResults.Dedekind F K
def End : Prop := Main ∧ Cor
end AutomorphicRepresentation.TransfersOverAllFields
