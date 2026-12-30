import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part11
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.MemK2
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs
def Pre : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In ∧ ArtinGalois.AutomorphicAnalyticInputs.Tree ∧ ArtinGalois.PW.MemShape ∧ ArtinGalois.BaseChangeIntermediate.NearPar ∧ ArtinGalois.LocalGlobalCompatibilityInputs.One ∧ ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc ∧
  ArtinGalois.EllipticPrimeRank.E1 ∧ ArtinGalois.BaseChangeLemmaOfInputs.EllPar ∧ ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate ∧ ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform

def SupercuspidalUnitaryConjugateDual : Prop := LocalCorrespondence.LLC → ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n), 0 < n → σ.SC → σ.Generic →
  (∃ ω : x.Kˣ →* ℂˣ, σ.IsCentralCharacter ω ∧ ∀ z, ‖(ω z : ℂ)‖ = 1) →
  (∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → (r x n σ).IsTemperedParameter) →
  ∃ σ₂ : LocalCorrespondence.Irr x n, σ.IsDual σ₂ ∧ σ₂.Generic ∧ (∃ ω : x.Kˣ →* ℂˣ, σ₂.IsCentralCharacter ω ∧ ∀ z, ‖(ω z : ℂ)‖ = 1) ∧
    ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → (r x n σ₂).IsTemperedParameter

def FiniteSupercuspidalList : Prop := Pre → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ (Tw : Tower2 k) (n : ℕ),
  Tw.N = 2 * n + 1 → ∀ w ∈ Tw.Sf, ∃ (M : ℕ) (τ : Fin M → LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)),
    (∀ j, ∃ (e : ℕ) (t : Tw.Dat) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ),
      Tw.Member e t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ ∧ ArtinGalois.Aut.Loc w φ (τ j)) ∧
    ∀ (e : ℕ) (t : Tw.Dat) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ),
      Tw.Member e t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1), ArtinGalois.Aut.Loc w φ σ →
      ∃ (j : Fin M) (χ : (LocalCorrespondence.lf w).Kˣ →* ℂˣ), IsUnramifiedLocalCharacter χ ∧ (τ j).IsDetCharacterTwist χ σ
end ArtinGalois.AutomorphicHeckeAnalysis.MemK2
