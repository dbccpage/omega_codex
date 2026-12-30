import Gln.Functoriality.SmallRank.Statements.Ramanujan.SatoTate
open NumberField Filter
namespace CyclicBaseChange
open RamanujanSelberg
def BaseChangeGL2CuspidalOfSymmetricPowers : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  IsTotallyReal F ∨ IsCMField F → ∀ f : Form F, f.n = 2 → SymCusp f → ∃ g : Form E, g.n = 2 ∧
    (∀ (w : Pl E) a, Sat (w.under (𝓞 F)) f.φ a →
      (∀ x : Pl F, x.under (𝓞 (maximalRealSubfield F)) = (w.under (𝓞 F)).under (𝓞 (maximalRealSubfield F)) → ∃ b, Sat x f.φ b) →
      Sat w g.φ (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∧
    ∀ (τ : E →+* ℂ) l, HasInfinitesimalCharacter (τ.comp (algebraMap F E)) f.φ l → HasInfinitesimalCharacter τ g.φ l
end CyclicBaseChange
