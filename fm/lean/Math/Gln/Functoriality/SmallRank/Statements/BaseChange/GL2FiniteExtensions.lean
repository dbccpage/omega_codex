import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField
namespace CyclicBaseChange
open RamanujanSelberg
def BaseChangeGL2FiniteExtension : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  IsTotallyReal F ∨ IsCMField F → ∀ f : Form F, f.n = 2 → ∃ S : RealIsobaricSum E, S.rank = 2 ∧ S.Unitary ∧
    (∀ (w : Pl E) a, Sat (w.under (𝓞 F)) f.φ a →
      (∀ x : Pl F, x.under (𝓞 (maximalRealSubfield F)) = (w.under (𝓞 F)).under (𝓞 (maximalRealSubfield F)) → ∃ b, Sat x f.φ b) →
      S.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∧
    ∀ (τ : E →+* ℂ) l, HasInfinitesimalCharacter (τ.comp (algebraMap F E)) f.φ l → S.HasIsobaricInfinitesimalCharacter τ l
end CyclicBaseChange
