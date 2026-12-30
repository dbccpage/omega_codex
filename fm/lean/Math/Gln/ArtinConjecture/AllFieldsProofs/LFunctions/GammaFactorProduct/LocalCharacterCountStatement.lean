import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.LocalNormIndexStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadBetaCount : Prop :=
  InputLocIndex → ∀ (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁], IsAbelianGalois K K₁ →
    ∀ (Q : FinitePlaceType K₁) (w : FinitePlaceType K), Over K K₁ Q w →
      Nat.card {β : w.adicCompletion K → ℂ // IsLocalQuasiCharacter w β ∧ β 0 = 0 ∧ ∀ x, x ≠ 0 → β (locNorm K K₁ Q w x) = 1} * Nat.card {Q' : FinitePlaceType K₁ // Over K K₁ Q' w} = Module.finrank K K₁

end ArtinAllFieldsProofs.Z.B
