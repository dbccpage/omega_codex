import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Cocycles.Nodes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem exists_cocycle_conj_local_eq (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) :
    ∃ (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O)) (zu zc : Bool → Bool → WildPrime D.K → MvPowerSeries (Fin 2) (ResidueField O)),
      ∀ k₁ k₂, Eu k₁ k₂ 1 = 0 ∧
      (∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, Eu k₁ k₂ (g * h) = cU O s k₁ g * Eu k₁ k₂ h + Eu k₁ k₂ g * cV O s k₂ h) ∧
      IsCont (MvPowerSeries (Fin 2) (ResidueField O)) (fun g : D.F.toSubgroup => Eu k₁ k₂ g.1) ∧
      (∀ g ∈ inertiaOff D.K.G s.S.set, Eu k₁ k₂ g = 0) ∧
      (∀ g ∈ inertiaOff D.K.G s.S.set, Eu k₁ k₂ (complexConjugation p * g * (complexConjugation p)⁻¹) = 0) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), Eu k₁ k₂ g.1.1 = zu k₁ k₂ v * (cV O s k₂ g.1.1 - cU O s k₁ g.1.1)) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), Eu k₁ k₂ (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * cU O s k₁ g.1.1 * cV O s k₂ g.1.1 =
        zc k₁ k₂ v * (cU O s k₁ g.1.1 - cV O s k₂ g.1.1)) ∧
      (∀ w' : D.K.Prime, w' ∈ s.S.primes → ¬ Wild w' → ∃ c : MvPowerSeries (Fin 2) (ResidueField O), ∀ g : Dec w',
        Eu k₁ k₂ g.1.1 = c * (cV O s k₂ g.1.1 - cU O s k₁ g.1.1)) ∧
      (∀ w' : D.K.Prime, w' ∈ s.S.primes → ¬ Wild w' → ∃ c : MvPowerSeries (Fin 2) (ResidueField O), ∀ g : Dec w',
        Eu k₁ k₂ (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * cU O s k₁ g.1.1 * cV O s k₂ g.1.1 = c * (cU O s k₁ g.1.1 - cV O s k₂ g.1.1)) ∧
      ∀ c : FractionRing (MvPowerSeries (Fin 2) (ResidueField O)), ∃ g ∈ D.Γ,
        algebraMap _ (FractionRing (MvPowerSeries (Fin 2) (ResidueField O))) (Eu k₁ k₂ g) ≠
          c * algebraMap _ (FractionRing (MvPowerSeries (Fin 2) (ResidueField O))) (cU O s k₁ g - cV O s k₂ g) :=
  PrimitiveCocycles.exists_universal_class_holds O s (kb s) fun _ => ite_eq_or_eq ..

end ArtinAllFieldsProofs.GrowthAtP
