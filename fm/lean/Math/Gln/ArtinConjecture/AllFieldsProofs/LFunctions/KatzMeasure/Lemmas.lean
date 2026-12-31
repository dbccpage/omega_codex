import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinAllFieldsProofs.Z

def HeadExist : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
      ∃ Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K S), IsKatz ι E ιE S Θ

def HeadUnique : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
      ∀ Θ Θ' : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K S), IsKatz ι E ιE S Θ → IsKatz ι E ιE S Θ' → Θ = Θ'

def HeadNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
      ∀ w, w ∉ S → ∀ (Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K S))
        (Θ' : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K (insert w S))), IsKatz ι E ιE S Θ → IsKatz ι E ιE (insert w S) Θ' →
        ∀ π : Gal K (insert w S) →ₜ* Gal K S, (∀ y, π (cls K _ y) = cls K S y) → ∀ y, IsUnif K w y →
          ArtinSoluble.Iwasawa.push (ArtinSoluble.Z.K.Witt p) π Θ' = (1 - ArtinSoluble.Iwasawa.of (ArtinSoluble.Z.K.Witt p) (cls K S y)) * Θ

def HeadArtin : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K]
      (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁] [Algebra E K₁] [IsScalarTower E K K₁],
      IsAbelianGalois K K₁ → ∃ u : ℂ_[p], u ^ 4 = 1 ∧
      ∀ S, IsLevel ι E ιE K S → Unram K K₁ S → ∀ (Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K S))
        (Θ₁ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K₁ (above K K₁ S))), IsKatz ι E ιE S Θ → IsKatz ι E ιE _ Θ₁ →
        ∀ N : Gal K₁ (above K K₁ S) →ₜ* Gal K S, IsNorm K K₁ S N → ∀ χ : Gal K S →* ℂ_[p]ˣ, Cont χ →
          val Θ₁ (χ.comp N.toMonoidHom) =
            u * ∏ᶠ α : {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1}, val Θ (χ * α.1)

theorem join (hx : HeadExist) (hu : HeadUnique) (ha : HeadNorm) (hb : HeadArtin) : Target := by
  intro p _ ι E _ _ ιE hs K _ _ _
  refine ⟨fun S hS => ?_, fun S hS w hw Θ Θ' h h' π hπ y hy => ha p ι E ιE hs K S hS w hw Θ Θ' h h' π hπ y hy,
    fun K₁ _ _ _ _ _ hab => hb p ι E ιE hs K K₁ hab⟩
  obtain ⟨Θ, hΘ⟩ := hx p ι E ιE hs K S hS
  exact ⟨Θ, hΘ, fun Θ' h' => hu p ι E ιE hs K S hS Θ' Θ h' hΘ⟩

end ArtinAllFieldsProofs.Z
