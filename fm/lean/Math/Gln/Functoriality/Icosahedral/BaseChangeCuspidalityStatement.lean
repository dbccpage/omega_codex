import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import Gln.Functoriality.SmallRank.Statements.Ramanujan.SatoTate
open NumberField Filter
namespace BaseChangeAndModularityGL2.AdmissibleFields₂
open RamanujanSelberg
def BaseChangeGL2CuspidalAdmissible : Prop := ∀ (F₀ F L E : Type) [Field F₀] [NumberField F₀] [IsTotallyReal F₀] [Field F] [NumberField F] [Algebra F₀ F]
  [Field L] [NumberField L] [Algebra F₀ L] [Algebra F L] [IsScalarTower F₀ F L] [IsGalois F₀ L]
  [Field E] [NumberField E] [Algebra F E], Group.IsSolvable (L ≃ₐ[F₀] L) → ∀ f : Form F, f.n = 2 → CyclicBaseChange.SymCusp f →
  ∃ g : Form E, g.n = 2 ∧
    (∀ (w : Pl E) a, Sat (w.under (𝓞 F)) f.φ a →
      (∀ x : Pl F, x.under (𝓞 F₀) = (w.under (𝓞 F)).under (𝓞 F₀) → ∃ b, Sat x f.φ b) →
      Sat w g.φ (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∧
    ∀ (τ : E →+* ℂ) l, HasInfinitesimalCharacter (τ.comp (algebraMap F E)) f.φ l → HasInfinitesimalCharacter τ g.φ l
def BaseChangeGL2CuspidalSharp : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], SolubleTowers.Admissible F →
  ∀ f : Form F, f.n = 2 → CyclicBaseChange.SymCusp f → ∃ g : Form E, g.n = 2 ∧
    (∀ (w : Pl E) a, Sat (w.under (𝓞 F)) f.φ a → Sat w g.φ (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∧
    ∀ (τ : E →+* ℂ) l, HasInfinitesimalCharacter (τ.comp (algebraMap F E)) f.φ l → HasInfinitesimalCharacter τ g.φ l
end BaseChangeAndModularityGL2.AdmissibleFields₂
