import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.LocalLanglandsBridge
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.F8B_hk3
open NumberField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open LocalCorrespondence (lf)

def CharacterMatchesFormLocally {K : Fld} [NumberField K] (χ : RamanujanSelberg.G K 1 → ℂ) (η : Gal K →* ℂˣ) : Prop :=
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (v : RamanujanSelberg.Pl K) (σ : LocalCorrespondence.Irr (lf v) 1) (i : Qb →+* (lf v).Kb),
    ArtinGalois.Aut.Loc v χ σ → RegularReciprocity.St.Over v i → (r _ _ σ).N = 0 ∧
      ∀ (w : (lf v).W) (g : AbsGaloisRat) (hg : g ∈ Gal K), RegularReciprocity.St.IsWeilGroupImage i w g → (r _ _ σ).ρ w 0 0 = (η ⟨g, hg⟩ : ℂ)

def ArtinReciprocityForward : Prop := LocalCorrespondence.LLC → ∀ (K : Fld) [NumberField K] [IsTotallyComplex K] (η : Gal K →* ℂˣ),
  IsOpen (η.ker : Set (Gal K)) →
  ∃ χ : RamanujanSelberg.G K 1 → ℂ, RamanujanSelberg.IsCuspForm χ ∧ ArtinGalois.Aut.Sph χ ∧ (∀ e, ArtinGalois.Fam.HasEmbeddingParameter e χ {(0, 0)}) ∧ CharacterMatchesFormLocally χ η

def ArtinReciprocityBackward : Prop := LocalCorrespondence.LLC → ∀ (K : Fld) [NumberField K] [IsTotallyComplex K] (χ : RamanujanSelberg.G K 1 → ℂ),
  RamanujanSelberg.IsCuspForm χ → ArtinGalois.Aut.Sph χ → (∀ e, ArtinGalois.Fam.HasEmbeddingParameter e χ {(0, 0)}) →
  ∃ η : Gal K →* ℂˣ, IsOpen (η.ker : Set (Gal K)) ∧ (∃ m, 0 < m ∧ ∀ g, η g ^ m = 1) ∧ CharacterMatchesFormLocally χ η

def WDl : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (ρ : Rep p 1) (v : RamanujanSelberg.Pl K)
  (i : Qb →+* (lf v).Kb) (V : LocalCorrespondence.WD (lf v) 1), DworkFamily.St.IsRep K ρ → (∃ m, 0 < m ∧ ∀ g ∈ Gal K, ρ g ^ m = 1) →
  RegularReciprocity.St.Over v i → V.N = 0 → (∀ w g, g ∈ Gal K → RegularReciprocity.St.IsWeilGroupImage i w g → V.ρ w 0 0 = ι ((ρ g).val 0 0)) →
  (p : 𝓞 K) ∉ v.asIdeal → RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0

def WDp : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (ρ : Rep p 1) (v : RamanujanSelberg.Pl K)
  (i : Qb →+* (lf v).Kb) (V : LocalCorrespondence.WD (lf v) 1), DworkFamily.St.IsRep K ρ → (∃ m, 0 < m ∧ ∀ g ∈ Gal K, ρ g ^ m = 1) →
  RegularReciprocity.St.Over v i → V.N = 0 → (∀ w g, g ∈ Gal K → RegularReciprocity.St.IsWeilGroupImage i w g → V.ρ w 0 0 = ι ((ρ g).val 0 0)) →
  (p : 𝓞 K) ∈ v.asIdeal → RegularReciprocity.St.IsWeilDeligneAtP True ι ρ i V 0


def N_join : Prop := ArtinReciprocityForward → ArtinReciprocityBackward → WDl → WDp → ArtinReciprocityOfLocalLanglands
end ArtinGalois.Fam.F8B_hk3
