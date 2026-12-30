import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.PrimeRankDefs
namespace ArtinAllFields.EF
open NumberField ArtinGalois.FieldTowers

def HypAt (K₀ : DworkFamily.St.Fld) (p : ℕ) (Z : Finset ℕ) : Prop :=
  ∃ (k k' L : DworkFamily.St.Fld) (_ : NumberField k) (_ : IsCMField k) (_ : NumberField k') (_ : NumberField ↥(K₀ ⊔ k'))
    (S : ArtinGalois.FieldTowers.Setting k k' L (K₀ ⊔ k')), BaseField' k ∧ IsAbelianGalois ℚ k' ∧
    (∀ l ∈ Z, l.Prime → ∀ v : RamanujanSelberg.Pl k', (l : 𝓞 k') ∈ v.asIdeal →
      v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ ∣ orderOf (l : ZMod p)) ∧ H' k k' L (K₀ ⊔ k') (S.le1.trans S.le2)

def Proportion : Prop := ∀ (K₀ : DworkFamily.St.Fld) [NumberField K₀] (Z : Finset ℕ), ∀ᶠ p in Filter.atTop, p.Prime → HypAt K₀ p Z

end ArtinAllFields.EF
