import Gln.Functoriality.AdmissibleClasses.Statements.AlternatingA5
open NumberField IntermediateField Matrix
namespace AutomorphicRepresentation
def IsCyclicA5Admissible (K : Type) [Field K] : Prop := ∃ (F : Subfield K) (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M),
  IsTotallyReal F ∧ IsGalois F M ∧ IsCyclicA5Tower F M
namespace Par
variable (Ad : ∀ (K : Type) [Field K], Prop)
def AdmKernel (F : Type) [Field F] [NumberField F] (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra F M) (ι : M →ₐ[F] AlgebraicClosure F),
    Ad M ∧ ∀ σ, (∀ x, σ (ι x) = ι x) → ρ σ = 1
def Clauses (rec : LocalCorrespondence.Rec) (A : Notion) : Prop := ∀ (F : Type) [Field F] [NumberField F], Ad F →
  Tensor F rec A ∧ SymPower F rec A ∧ Ramanujan F rec ∧ StrongArtin F rec (AdmKernel Ad F) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], Ad K → Induction F rec A K ∧ BaseChange F rec A K
def FunctorialityOverClass (M : Match) : Prop := LocalCorrespondence.LLC ∧ Langlands ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → WellDefined rec ∧ Isobaric rec M ∧
  Clauses Ad rec (Automorphic rec M) ∧ TotallyRealClauses rec (Automorphic rec M)
def Main : Prop := FunctorialityOverClass Ad fun rec _ _ _ _ => Rep.Rec rec
open TransferCuspidality.R in
def CuspidalityCriteriaOverClass : Prop := LocalCorrespondence.LLC ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], PoleCrit F rec ∧
  (Ad F → SymCrit F rec ∧ SymmetricPowerPoleCriterion F rec ∧ GalCheck F rec ∧ TensorRepresentationCriterion F rec ∧ SelfCrit F rec ∧
    ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], Ad K →
      BaseChangeCuspidalityCriterion F rec K ∧ BaseChangeCuspidalOfSymSixCuspidal F rec K ∧ AutomorphicInductionCriterion F rec K ∧ CycCrit F rec K ∧ MackeyCrit F rec K)
def Functoriality : Prop := Main Ad ∧ (RigidityForMatch fun rec _ _ _ _ => Rep.Rec rec) ∧ CuspidalityCriteriaOverClass Ad
def Parent : Prop := Functoriality Ad ∧ ((MaassForm.Selberg ∧ MaassForm.Ramanujan) ∧ MaassForm.SelbergMod ∧ MaassForm.RamanujanMod) ∧ GT.Main ∧ GT.MainMod ∧
  RamanujanSelberg.TotallyRealFunctorialityTheorem ∧ ArtinSatoTate.Artin ∧ ArtinSatoTate.Dedekind ∧ ArtinSatoTate.SatoTate
def TensorProductsOverClass : Prop := LocalCorrespondence.LLC ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  ∀ (F : Type) [Field F] [NumberField F], Ad F → TensorAll F rec
def Joint : Prop := Parent Ad ∧ TensorProductsOverClass Ad ∧ RecUnique ∧ LanglandsConv
def TensorRigidityOverClass : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  ∀ (F : Type) [Field F] [NumberField F], Ad F → TensorRigid F rec
def FunctorialityAndRigidityOverClass : Prop := Joint Ad ∧ TensorRigidityOverClass Ad
end Par
theorem joint2_eq : Par.FunctorialityAndRigidityOverClass (fun K _ => SolubleTowers.Admissible K) = FunctorialityWithTensorRigidity := rfl
def FunctorialityOverCyclicA5Fields : Prop := Par.FunctorialityAndRigidityOverClass fun K _ => IsCyclicA5Admissible K
end AutomorphicRepresentation
