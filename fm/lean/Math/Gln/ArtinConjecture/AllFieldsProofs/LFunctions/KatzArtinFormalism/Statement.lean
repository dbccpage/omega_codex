import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzNormRelation.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def InputRec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁], IsAbelianGalois K K₁ →
    IsTotallyComplex K → ∀ S : Set (FinitePlaceType K), S.Finite → Unram K K₁ S →
    ∀ N : Gal K₁ (above K K₁ S) →ₜ* Gal K S, IsNorm K K₁ S N →
      ∃ rec : Gal K S →* (K₁ ≃ₐ[K] K₁), Function.Surjective rec ∧
        (∀ g, rec g = 1 ↔ g ∈ (N.toMonoidHom.range).topologicalClosure) ∧
        (∀ w, w ∉ S → ∀ y, IsUnif K w y → ∀ Q, Over K K₁ Q w → ∀ x : 𝓞 K₁,
          ∃ z : 𝓞 K₁, (z : K₁) = (rec (cls K S y))⁻¹ (x : K₁) ∧ z - x ^ nrm K w ∈ Q.asIdeal) ∧
        ∀ w Q, Over K K₁ Q w → ∀ y : (FiniteAdeles₆ K)ˣ, (∀ w', w' ≠ w → y.val w' = 1) →
          (rec (cls K S y) = 1 ↔ ∃ x : Q.adicCompletion K₁, x ≠ 0 ∧ locNorm K K₁ Q w x = y.val w)

def IsLocalQuasiCharacter {K : Type} [Field K] [NumberField K] (w : FinitePlaceType K) (c : w.adicCompletion K → ℂ) : Prop :=
  (∀ x y, x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y) ∧ (∀ x, x ≠ 0 → c x ≠ 0) ∧ ∀ᶠ x in 𝓝 (1 : w.adicCompletion K), c x = 1

def InputTate : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁], IsAbelianGalois K K₁ →
    ∀ (Q : FinitePlaceType K₁) (w : FinitePlaceType K), Over K K₁ Q w → ∃ lam : ℂ, lam ^ 4 = 1 ∧ ∀ c, IsLocalQuasiCharacter w c →
      ∀ᶠ s in far, ∏ᶠ β : {β : w.adicCompletion K → ℂ // IsLocalQuasiCharacter w β ∧ β 0 = 0 ∧ ∀ x, x ≠ 0 → β (locNorm K K₁ Q w x) = 1},
        gamma w (fun x => c x * β.1 x) s = lam * gamma Q (fun x => c (locNorm K K₁ Q w x)) s

def HeadCrit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K]
      (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁] [Algebra E K₁] [IsScalarTower E K K₁],
      ∀ S, IsLevel ι E ιE K S → ∀ N : Gal K₁ (above K K₁ S) →ₜ* Gal K S, IsNorm K K₁ S N →
        ∀ (χ : Gal K S →* ℂ_[p]ˣ) k, Cont χ → IsCrit ι E ιE χ k →
          IsCrit ι E ιE (χ.comp N.toMonoidHom) (fun τ => k (τ.comp (algebraMap K K₁))) ∧
          Per ι E ιE (K := K₁) (fun τ => k (τ.comp (algebraMap K K₁))) = Per ι E ιE k ^ Module.finrank K K₁ ∧
          ∀ α : Gal K S →* ℂ_[p]ˣ, (∀ g, α (N g) = 1) → IsCrit ι E ιE (χ * α) k

def NormCharacterBracketFormula : Prop :=
  InputRec → InputTate →
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K]
      (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁] [Algebra E K₁] [IsScalarTower E K K₁],
      IsAbelianGalois K K₁ → ∃ u : ℂ, u ^ 4 = 1 ∧
      ∀ S, IsLevel ι E ιE K S → Unram K K₁ S → ∀ N : Gal K₁ (above K K₁ S) →ₜ* Gal K S, IsNorm K K₁ S N →
        Nat.card {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1} = Module.finrank K K₁ ∧
        ∀ (χ : Gal K S →* ℂ_[p]ˣ) k, Cont χ → IsCrit ι E ιE χ k →
          ∀ᶠ s in far, bracket ι E ιE _ (χ.comp N.toMonoidHom) (fun τ => k (τ.comp (algebraMap K K₁))) s =
            u * ∏ᶠ α : {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1}, bracket ι E ιE S (χ * α.1) k s

def HeadArtinJoin : Prop :=
  InputRec → InputTate → U.HeadProfinite → U.HeadVal → U.HeadDetermined → HeadCrit → NormCharacterBracketFormula → HeadArtin

end ArtinAllFieldsProofs.Z.B
