import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.LocalNormIndexStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadResCount : Prop :=
  InputRec → InputLocIndex →
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁], IsAbelianGalois K K₁ →
      ∀ S, IsLevel ι E ιE K S → Unram K K₁ S → ∀ N : Gal K₁ (above K K₁ S) →ₜ* Gal K S, IsNorm K K₁ S N →
      ∀ (Q : FinitePlaceType K₁) (w : FinitePlaceType K), Over K K₁ Q w →
        (∀ α : {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1}, ∃ β : w.adicCompletion K → ℂ, IsLocalQuasiCharacter w β ∧ β 0 = 0 ∧
            (∀ x, x ≠ 0 → β (locNorm K K₁ Q w x) = 1) ∧ ∀ x, x ≠ 0 → smoothCharacterAt ι S α.1 (fun _ => 0) w x = β x) ∧
        ∀ β : w.adicCompletion K → ℂ, IsLocalQuasiCharacter w β → β 0 = 0 → (∀ x, x ≠ 0 → β (locNorm K K₁ Q w x) = 1) →
          Nat.card {α : {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1} // ∀ x, x ≠ 0 → smoothCharacterAt ι S α.1 (fun _ => 0) w x = β x} =
            Nat.card {Q' : FinitePlaceType K₁ // Over K K₁ Q' w}

end ArtinAllFieldsProofs.Z.B
