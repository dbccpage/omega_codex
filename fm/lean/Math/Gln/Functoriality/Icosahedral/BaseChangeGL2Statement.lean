import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import Gln.Functoriality.Icosahedral.EllipticCurvesQuadraticStatement
open NumberField Filter
noncomputable section
namespace BaseChangeAndModularityGL2.AdmissibleFields₂
open RamanujanSelberg
def BaseChangeGL2Admissible : Prop := ∀ (F₀ F L E : Type) [Field F₀] [NumberField F₀] [IsTotallyReal F₀] [Field F] [NumberField F] [Algebra F₀ F]
  [Field L] [NumberField L] [Algebra F₀ L] [Algebra F L] [IsScalarTower F₀ F L] [IsGalois F₀ L]
  [Field E] [NumberField E] [Algebra F E], Group.IsSolvable (L ≃ₐ[F₀] L) → ∀ f : Form F, f.n = 2 →
  ∃ S : RealIsobaricSum E, S.rank = 2 ∧ S.Unitary ∧
    (∀ (w : Pl E) a, Sat (w.under (𝓞 F)) f.φ a →
      (∀ x : Pl F, x.under (𝓞 F₀) = (w.under (𝓞 F)).under (𝓞 F₀) → ∃ b, Sat x f.φ b) →
      S.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∧
    ∀ (τ : E →+* ℂ) l, HasInfinitesimalCharacter (τ.comp (algebraMap F E)) f.φ l → S.HasIsobaricInfinitesimalCharacter τ l
def BaseChangeGL2Sharp : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], SolubleTowers.Admissible F →
  ∀ f : Form F, f.n = 2 → ∃ S : RealIsobaricSum E, S.rank = 2 ∧ S.Unitary ∧
    (∀ (w : Pl E) a, Sat (w.under (𝓞 F)) f.φ a → S.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∧
    ∀ (τ : E →+* ℂ) l, HasInfinitesimalCharacter (τ.comp (algebraMap F E)) f.φ l → S.HasIsobaricInfinitesimalCharacter τ l
def HasEntirePartialEulerProduct {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) : Prop :=
  ∃ S₀ : Finset (Pl K), (∀ v ∉ S₀, TotallyRealModularity.Good W v) ∧ ∀ S ⊇ S₀, ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v : {v // v ∉ S} =>
      (1 - TotallyRealModularity.a W v * (TotallyRealModularity.q v.1 : ℂ) ^ (-s) + (TotallyRealModularity.q v.1 : ℂ) ^ (1 - 2 * s))⁻¹) (L s)
def ModularityQuadraticJInvariant : Prop := ∀ (F₀ K₀ K : Type) [Field F₀] [NumberField F₀] [IsTotallyReal F₀] [Field K₀] [NumberField K₀] [Algebra F₀ K₀]
  [Field K] [NumberField K] [Algebra K₀ K] (W : WeierstrassCurve K) [W.IsElliptic], Module.finrank F₀ K₀ = 2 →
  W.j ∈ Set.range (algebraMap K₀ K) → IsModularAlmostEverywhere W ∧ HasEntirePartialEulerProduct W ∧
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s
end BaseChangeAndModularityGL2.AdmissibleFields₂
