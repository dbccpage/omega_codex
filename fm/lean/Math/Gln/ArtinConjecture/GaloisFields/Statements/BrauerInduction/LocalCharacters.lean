import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.MultiplicityConjugation
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.CharacterMultiplicities
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.CharacterRestrictionTraces
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)
def ResChar : Prop := ∀ (x y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext x y) (μ : x.W →* ℂˣ), IsOpen {g | μ g = 1} →
  ∃ μ' : y.W →* ℂˣ, IsOpen {g | μ' g = 1} ∧ ∀ g' g, e.Im g' g → μ' g' = μ g

def DecComm : Prop := ∀ (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg h; IsGalois F L) → ∀ u : RamanujanSelberg.Pl F, ArtinGalois.BrauerParameterFamilies.UnrIn F L h u →
  ∀ i : DworkFamily.St.Qb →+* (lf u).Kb, RegularReciprocity.St.Over u i → ∀ (g g₁ : (lf u).W) (γ δ : DworkFamily.St.AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i g γ →
    RegularReciprocity.St.IsWeilGroupImage i g₁ δ → γ * δ * γ⁻¹ * δ⁻¹ ∈ DworkFamily.St.Gal L

def CharExt : Prop := ∀ (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L),
  FiniteDimensional ℚ L → (letI := ArtinGalois.alg h; IsGalois F L) → ∀ u : RamanujanSelberg.Pl F, ArtinGalois.BrauerParameterFamilies.UnrIn F L h u →
  ∀ (E E' : DworkFamily.St.Fld) [NumberField E] [NumberField E'] (hFE : F ≤ E) (hEE' : E ≤ E'), E' ≤ L →
  ∀ (w : RamanujanSelberg.Pl E) (w' : RamanujanSelberg.Pl E') (e₁ : LocalCorrespondence.Ext (lf u) (lf w)) (e₂ : LocalCorrespondence.Ext (lf w) (lf w')),
    (letI := ArtinGalois.alg hFE; w.under (𝓞 F) = u ∧ e₁.Over) → (letI := ArtinGalois.alg hEE'; w'.under (𝓞 E) = w ∧ e₂.Over) →
    ∀ α : (lf w).W →* ℂˣ, IsOpen {g | α g = 1} → (∀ g' g, e₂.Im g' g → α g = 1) →
      ∃ α' : (lf u).W →* ℂˣ, IsOpen {g | α' g = 1} ∧ ∀ g' g, e₁.Im g' g → α g' = α' g
def LayerMultJ : Prop := ExtMid → ParameterTransportDegreeOne → DecLayer → Lift → EmbUp → EmbConj → RankEq → ConjMult → ResChar → DecComm →
  CharExt → ArtinGalois.CharacterMultiplicity.LayerMultN
end ArtinGalois.CharacterRestrictionTraces
