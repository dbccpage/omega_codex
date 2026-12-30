import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadCount : Prop :=
  InputRec → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁]
    [Algebra K K₁], IsAbelianGalois K K₁ → IsTotallyComplex K → ∀ S : Set (FinitePlaceType K), S.Finite → Unram K K₁ S →
    ∀ N : Gal K₁ (above K K₁ S) →ₜ* Gal K S, IsNorm K K₁ S N →
      Nat.card {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1} = Module.finrank K K₁

def HeadEulerProd : Prop :=
  InputRec → ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K]
      (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁] [Algebra E K₁] [IsScalarTower E K K₁],
      IsAbelianGalois K K₁ → ∀ S, IsLevel ι E ιE K S → Unram K K₁ S →
      ∀ N : Gal K₁ (above K K₁ S) →ₜ* Gal K S, IsNorm K K₁ S N →
        ∀ (χ : Gal K S →* ℂ_[p]ˣ) k, Cont χ → IsCrit ι E ιE χ k →
          ∀ᶠ s in far, PartialLFunction₂ ι (above K K₁ S) (χ.comp N.toMonoidHom) s =
            ∏ᶠ α : {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1}, PartialLFunction₂ ι S (χ * α.1) s

def HeadGammaProd : Prop :=
  InputRec → InputTate →
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K]
      (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁] [Algebra E K₁] [IsScalarTower E K K₁],
      IsAbelianGalois K K₁ → ∃ u : ℂ, u ^ 4 = 1 ∧
      ∀ S, IsLevel ι E ιE K S → Unram K K₁ S → ∀ N : Gal K₁ (above K K₁ S) →ₜ* Gal K S, IsNorm K K₁ S N →
        ∀ (χ : Gal K S →* ℂ_[p]ˣ) k, Cont χ → IsCrit ι E ιE χ k →
          ∀ᶠ s in far,
            ∏ᶠ (Q : FinitePlaceType K₁) (_ : Q ∈ P ι E ιE K₁),
                (gamma Q (smoothCharacterAt ι (above K K₁ S) (χ.comp N.toMonoidHom) (fun τ => k (τ.comp (algebraMap K K₁))) Q) s)⁻¹ =
              u * ∏ᶠ α : {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1},
                ∏ᶠ (w : FinitePlaceType K) (_ : w ∈ P ι E ιE K), (gamma w (smoothCharacterAt ι S (χ * α.1) k w) s)⁻¹

def HeadLJoin : Prop := HeadCount → HeadEulerProd → HeadGammaProd → NormCharacterBracketFormula

end ArtinAllFieldsProofs.Z.B
