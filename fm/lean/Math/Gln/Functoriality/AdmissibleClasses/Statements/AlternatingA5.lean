import Gln.Functoriality.TensorProducts.Statements.TensorRigidity
open NumberField IntermediateField
namespace AutomorphicRepresentation
def IsA5Extension (F L : Type) [Field F] [Field L] [Algebra F L] : Prop :=
  IsGalois F L ∧ Nonempty (Gal(L/F) ≃* alternatingGroup (Fin 5))
def Transfers (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (rec : LocalCorrespondence.Rec) : Prop :=
  Induction F rec (Automorphic rec fun rec _ _ _ _ => Rep.Rec rec) K ∧ BaseChange F rec (Automorphic rec fun rec _ _ _ _ => Rep.Rec rec) K
def TransfersAlongA5 : Prop := LocalCorrespondence.LLC ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F →
  ∀ (L : Type) [Field L] [NumberField L] [Algebra F L], IsA5Extension F L → Transfers F L rec ∧
    ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K L] [IsScalarTower F K L], Module.finrank F K = 12 →
      Transfers F K rec
def SatakeTransfersAlongA5 : Prop := ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F →
  ∀ (L : Type) [Field L] [NumberField L] [Algebra F L], IsA5Extension F L → (RamanujanSelberg.C1 F L ∧ RamanujanSelberg.BaseChangeExists F L) ∧
    ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K L] [IsScalarTower F K L], Module.finrank F K = 12 →
      RamanujanSelberg.C1 F K ∧ RamanujanSelberg.BaseChangeExists F K
def FunctorialityWithA5Transfers : Prop := FunctorialityWithTensorRigidity ∧ TransfersAlongA5 ∧ SatakeTransfersAlongA5
def TransfersAlongA5Subfields : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F →
  ∀ (L : Type) [Field L] [NumberField L] [Algebra F L], IsA5Extension F L →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K L] [IsScalarTower F K L], Transfers F K rec
def IsCyclicA5Tower (F M : Type) [Field F] [Field M] [Algebra F M] : Prop :=
  Relation.ReflTransGen (fun E E' : IntermediateField F M => ∃ h : E ≤ E',
    IsGalois E (extendScalars h) ∧ ((Module.finrank E (extendScalars h)).Prime ∨ IsA5Extension E (extendScalars h))) ⊥ ⊤
def TransfersAlongCyclicA5Towers : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F →
  ∀ (K M : Type) [Field K] [NumberField K] [Algebra F K] [Field M] [NumberField M] [Algebra K M],
    IsCyclicA5Tower F K → IsCyclicA5Tower K M → Transfers K M rec
def TowerKernel (F : Type) [Field F] [NumberField F] (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra F M) (ι : M →ₐ[F] AlgebraicClosure F),
    IsCyclicA5Tower F M ∧ ∀ σ, (∀ x, σ (ι x) = ι x) → ρ σ = 1
def StrongArtinCyclicA5 : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F →
  StrongArtin F rec (TowerKernel F)
end AutomorphicRepresentation
