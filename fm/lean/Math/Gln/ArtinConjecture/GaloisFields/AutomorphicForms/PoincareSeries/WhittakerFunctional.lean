import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralSteps
import Gln.ArtinConjecture.GaloisFields.Statements.CuspForms.RankinSelbergHypotheses
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AdelicMeasuresSpectralDensities
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open LocalCorrespondence (lf)
variable {k : Type} [Field k] [NumberField k] {r : ℕ}
abbrev GT (T : Finset (RamanujanSelberg.Pl k)) (r : ℕ) : Type := ∀ w : T, GL (Fin r) (w.1.adicCompletion k)
instance instMeasurableSpaceGT (T : Finset (RamanujanSelberg.Pl k)) : MeasurableSpace (GT T r) := borel _
def prT (T : Finset (RamanujanSelberg.Pl k)) (g : RamanujanSelberg.G k r) : GT T r := fun w => cpt w.1 g
def Fix.ψl (Z : Fix k r) (w : RamanujanSelberg.Pl k) : AddChar (lf w).K Circle :=
  Z.ψ.compAddMonoidHom { toFun := fun y => (0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl k => u.adicCompletionIntegers k) w y)
                         map_zero' := Prod.ext rfl (RestrictedProduct.single_zero _ w)
                         map_add' := fun a b => Prod.ext (add_zero 0).symm (RestrictedProduct.single_add _ w a b) }
def SMk : Prop := AllL fun _ _ rec => ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ j : ℕ, ∀ (Sg T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ)
  (U : Subgroup (GT T r)) (μ : Measure (GT T r)), T ⊆ Sg → Z.Unr Sg → μ.IsHaarMeasure → IsOpen (U : Set (GT T r)) →
  IsCompact (U : Set (GT T r)) → (∀ w ∈ T, ∀ y g, h₀ (g * RamanujanSelberg.finitePlaceEmbedding w y) = h₀ g) →
  (∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h → ∃ L B, 0 < L ∧ 0 ≤ B ∧ Z.InPoincareClosure Sg (Z.P fun g => h₀ g * h (prT T g)) ∧
    Lev L (Z.P fun g => h₀ g * h (prT T g)) ∧ Z.Sob j B (Z.P fun g => h₀ g * h (prT T g)) ∧
    ∀ g, IntegrableOn (fun u : AdelicUpperUnipotent k r => ∑' a : RationalGeneralLinear k r, ‖h₀ (u.1⁻¹ * a.1 * g) * h (prT T (u.1⁻¹ * a.1 * g))‖) Z.DU Z.μU ∧
      ∀ u : AdelicUpperUnipotent k r, Summable fun a : RationalGeneralLinear k r => ‖h₀ (u.1⁻¹ * a.1 * g) * h (prT T (u.1⁻¹ * a.1 * g))‖) →
  (∀ u : AdelicUpperUnipotent k r, (∀ w ∉ T, cpt w u.1 = 1) → (∀ i j, (u.1.val i j).1 = if i = j then 1 else 0) → ∀ g, h₀ (u.1 * g) = h₀ g) →
  ∃ (ν₀ : Measure (Dat k)) (W : Dat k → GT T r → ℂ), IsFiniteMeasure ν₀ ∧ (∀ y, Measurable fun x => W x y) ∧
    (∀ x y, ∀ u ∈ U, W x (y * u) = W x y) ∧
    (∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum Sg r S x ∧ ∀ (w : T) (σ : LocalCorrespondence.Irr (lf w.1) r) (y : GT T r), IsobaricHasFiniteParameter rec w.1 S (rec _ r σ) → σ.Generic →
      (fun a => W x (Function.update y w a)) ∈ σ.Wh (Z.ψl w.1)⁻¹) ∧
    ∀ h : GT T r → ℂ, HasCompactSupport h → (∀ y, ∀ u ∈ U, h (y * u) = h y) → ∀ ν d,
      Z.IsWhittakerSpectralMeasure Sg (Z.P fun g => h₀ g * h (prT T g)) ν d → Integrable (fun x => ∫ y, h y * W x y ∂μ) ν₀ ∧
      ∀ F, IsBoundedMeasurable₃ F → ∫ x, F x * d x ∂ν = ∫ x, F x * ∫ y, h y * W x y ∂μ ∂ν₀
def TrMeas : Prop := AllL fun _ _ rec => ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (v : RamanujanSelberg.Pl k), v ∈ Sg →
  (∀ S x, IsDatumOfIsobaricSum Sg r S x → ∃ σ : LocalCorrespondence.Irr (lf v) r, IsobaricHasFiniteParameter rec v S (rec _ r σ) ∧ σ.Generic ∧ (∃ σ', σ.IsDual σ') ∧
    ∀ S' σ₁, IsDatumOfIsobaricSum Sg r S' x → IsobaricHasFiniteParameter rec v S' (rec _ r σ₁) → σ.Iso σ₁) ∧
  ∀ (U : Subgroup ((lf v).G r)) (s : Finset ((lf v).G r)), IsOpen (U : Set ((lf v).G r)) → IsCompact (U : Set ((lf v).G r)) →
    ∃ (n : ℕ) (m : Fin n → Dat k → s → ℂ), (∀ i y, IsBoundedMeasurable₃ fun x => m i x y) ∧ ∀ S x (σ σ' : LocalCorrespondence.Irr (lf v) r), IsDatumOfIsobaricSum Sg r S x →
      IsobaricHasFiniteParameter rec v S (rec _ r σ) → σ.IsDual σ' → Submodule.span ℂ (Set.range fun i => m i x) =
        ⨅ y ∈ {y : σ'.V | ∀ u ∈ U, σ'.π u y = y}, LinearMap.ker (Fintype.linearCombination ℂ fun g : s => σ'.π g.1 y)
def NSMk : Prop := Tree → SMa' → SMb' → TrMeas → SMk
def NTrMeas : Prop := ArtinGalois.CuspFormRankinSelbergHypotheses.All → Tree → TrMeas
end ArtinGalois.AdelicMeasuresSpectralDensities
