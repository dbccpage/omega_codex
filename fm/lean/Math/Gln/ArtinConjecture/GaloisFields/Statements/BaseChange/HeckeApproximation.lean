import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.HeckeCharacterApproximation
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
def HeckeCharApproxPrescribedComponents : Prop := AllL fun a _ r => AllF fun F _ _ => ∀ (T : Finset (RamanujanSelberg.Pl F)) (ξ : ∀ u : RamanujanSelberg.Pl F, (lf u).Kˣ →* Circle)
  (e : ∀ w : InfinitePlace F, w.IsReal → Bool) (k : ∀ w : InfinitePlace F, w.IsComplex → ℤ) (t : InfinitePlace F → ℝ) (δ : ℝ),
  (∀ u, Continuous (ξ u)) → 0 < δ → ∃ (χ : RamanujanSelberg.Form F) (c : Fam F), χ.n = 1 ∧ OfForm r χ c ∧
    (∀ u ∈ T, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z - 1‖ < δ ∧ ∀ w, (c.fin u).ρ w = ((ξ u (a (lf u) w) : ℂ) * z ^ (-LocalCorrespondence.LF.deg w)) • 1) ∧
    (∀ w hw, ∃ t' : ℝ, |t' - t w| < δ ∧ c.re w hw = {(.inl (e w hw, t'), 0)}) ∧
    ∀ w hw, ∃ t' : ℝ, |t' - t w| < δ ∧ c.co w hw = {(k w hw, (t' : ℂ) * I)}
def HeckeApproximationReduction : Prop := DeligneLocalConstants.Loc → Main → Base → OpsEx → HeckeCharApproxPrescribedComponents
end ArtinGalois.HeckeCharacterApproximation
