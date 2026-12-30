import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain
noncomputable section
namespace CuspFormSupplement
open RamanujanSelberg
def BaseChangeGL2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], (IsTotallyReal F ∨ IsCMField F) →
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (φ : G F 2 → ℂ), IsCuspForm φ →
    (∃ Φ : G E 2 → ℂ, IsCuspForm Φ ∧
      ∀ (w : Pl E) (a : Multiset ℂ), Sat (w.under (𝓞 F)) φ a →
        Sat w Φ (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∨
    (∃ χ₁ χ₂ : G E 1 → ℂ, IsCuspForm χ₁ ∧ IsCuspForm χ₂ ∧
      ∀ (w : Pl E) (a : Multiset ℂ), Sat (w.under (𝓞 F)) φ a →
        ∃ b₁ b₂ : ℂ, Sat w χ₁ {b₁} ∧ Sat w χ₂ {b₂} ∧
          a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = {b₁, b₂})
end CuspFormSupplement
