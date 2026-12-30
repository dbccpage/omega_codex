import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.GeneralisedEigenfunctions
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AdelicMeasuresSpectralDensities
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open LocalCorrespondence (lf)
def ForallEmbeddedCMFieldData (P : ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k] (r : ℕ), Fix k r → Prop) : Prop :=
  ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), 0 < r → P k r Z
def SMa' : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ (j : ℕ) (C : ℝ), ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
  Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob j B w →
  (∃ ν d, Z.IsWhittakerSpectralMeasure Sg w ν d ∧ ν Set.univ ≤ ENNReal.ofReal (C * L ^ C * B)) ∧
  ∀ ν d ν' d', Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg w ν' d' → ∀ F : Dat k → ℂ, Measurable F → (∃ M, ∀ x, ‖F x‖ ≤ M) →
    ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν'
def SMb' : Prop := AllL fun _ _ rec => ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ j : ℕ, ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ)
  (v : RamanujanSelberg.Pl k) (U : Subgroup ((lf v).G r)) (n : ℕ) (m : Fin n → Dat k → ℂ) (s : Fin n → Finset ((lf v).G r))
  (c : Fin n → (lf v).G r → ℂ) (ν : Fin n → Measure (Dat k)) (d : Fin n → Dat k → ℂ),
  Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → Z.Sob j B w → v ∈ Sg → (∀ x ∈ U, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) →
  IsOpen (U : Set ((lf v).G r)) → IsCompact (U : Set ((lf v).G r)) → (∀ i, Measurable (m i) ∧ ∃ M, ∀ x, ‖m i x‖ ≤ M) →
  (∀ S x (σ σ' : LocalCorrespondence.Irr (lf v) r), IsDatumOfIsobaricSum Sg r S x → IsobaricHasFiniteParameter rec v S (rec _ r σ) → σ.IsDual σ' → ∀ y : σ'.V,
    (∀ u ∈ U, σ'.π u y = y) → ∑ i, m i x • ∑ g ∈ s i, c i g • σ'.π g y = 0) →
  (∀ i, Z.IsWhittakerSpectralMeasure Sg (fun g => ∑ x ∈ s i, c i x * w (g * RamanujanSelberg.finitePlaceEmbedding v x)) (ν i) (d i)) →
  ∀ F : Dat k → ℂ, Measurable F → (∃ M, ∀ x, ‖F x‖ ≤ M) → ∑ i, ∫ x, F x * m i x * d i x ∂ν i = 0
def SMc' : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ j : ℕ, ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ)
  (p : InfinitePlace k) (cj : Bool) (u : ℂ) (e : Dat k → ℂ) ν d ν' d', Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → Z.Sob j B w →
  let J : GL (Fin r) ℂ →* RamanujanSelberg.G k r := if cj then (complexPlaceInclusion₂ p).comp (GeneralLinearGroup.map (starRingEnd ℂ)) else complexPlaceInclusion₂ p
  let τ := if cj then ComplexEmbedding.conjugate p.embedding else p.embedding
  Z.InPoincareClosure Sg (RamanujanSelberg.capelli J u w) ∧ (Measurable e → (∀ S x, IsDatumOfIsobaricSum Sg r S x → e x = ∏ i, ((formInfinitesimalCharacter (S.f i) τ).map (u - ·)).prod) →
    Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg (RamanujanSelberg.capelli J u w) ν' d' → ∀ F : Dat k → ℂ, Measurable F → (∃ M, ∀ x, ‖F x‖ ≤ M) →
      (∃ M, ∀ x, ‖F x * e x‖ ≤ M) → ∫ x, F x * d' x ∂ν' = ∫ x, F x * e x * d x ∂ν)
def Step1' : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) ν, Continuous w →
  (∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) → (∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) →
  MemLp w 2 (Z.μ.restrict Z.D) → Z.IsSphericalSpectralMeasure Sg w ν → ∀ᵐ x ∂ν, ∃ S : RamanujanSelberg.RealIsobaricSum k, (∀ i, Sph (S.f i).φ) ∧ S.rank = r ∧
    ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ m, x v m = ps a m
def SpectralMeasureNoShiftsEmbedded : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) ν, Z.Unr Sg → Z.InPoincareClosure Sg w →
  Z.IsSphericalSpectralMeasure Sg w ν → ∀ᵐ x ∂ν, ∃ S, IsDatumOfIsobaricSum Sg r S x
def EigenfunctionCuspidalSupportAlt : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x (f : RamanujanSelberg.G k r → ℂ), IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 →
  ∃ S : RamanujanSelberg.RealIsobaricSum k, (∀ i, Sph (S.f i).φ) ∧ S.rank = r ∧ ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ m, x v m = ps a m
def EigenfunctionFinitePlaceAlt : Prop := AllL fun _ _ rec => ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x S (f β : RamanujanSelberg.G k r → ℂ) (v : RamanujanSelberg.Pl k)
  (U : Subgroup ((lf v).G r)) (σ σ' : LocalCorrespondence.Irr (lf v) r) (s : Finset ((lf v).G r)) (c : (lf v).G r → ℂ) (τ : ℂ),
  IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → IsDatumOfIsobaricSum Sg r S x → v ∈ Sg → IsobaricHasFiniteParameter rec v S (rec _ r σ) → σ.IsDual σ' → IsAdelicTestFunction₂ Sg β →
  IsOpen (U : Set ((lf v).G r)) → IsCompact (U : Set ((lf v).G r)) → (∀ y : σ'.V, (∀ u ∈ U, σ'.π u y = y) → ∑ g ∈ s, c g • σ'.π g y = 0) →
  ∀ β' : RamanujanSelberg.G k r → ℂ, IsAdelicTestFunction₂ Sg β' → (∀ u ∈ U, ∀ g, β' (RamanujanSelberg.finitePlaceEmbedding v u * g) = β' g) →
  Z.R β (fun g => ∑ y ∈ s, c y * Z.R β' f (g * RamanujanSelberg.finitePlaceEmbedding v y)) = τ • f → τ = 0
def EigenfunctionInfiniteCenterAlt : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x S (f β : RamanujanSelberg.G k r → ℂ) (p : InfinitePlace k) (cj : Bool) (u τ : ℂ),
  IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → IsDatumOfIsobaricSum Sg r S x → IsAdelicTestFunction₂ Sg β →
  let J : GL (Fin r) ℂ →* RamanujanSelberg.G k r := if cj then (complexPlaceInclusion₂ p).comp (GeneralLinearGroup.map (starRingEnd ℂ)) else complexPlaceInclusion₂ p
  let e := ∏ i, ((formInfinitesimalCharacter (S.f i) (if cj then ComplexEmbedding.conjugate p.embedding else p.embedding)).map (u - ·)).prod
  Z.R β (RamanujanSelberg.capelli J u f - e • f) = τ • f → τ = 0
def Step3P' : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (h : RamanujanSelberg.G k r → ℂ) ν, Z.Unr Sg → Continuous h →
  HasCompactSupport h → (∀ v ∉ Sg, (∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v x) = h g ∧ h (RamanujanSelberg.finitePlaceEmbedding v x * g) = h g) ∧
    ∀ g, h g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r) → Z.L2 Sg (Z.P h) ∧ (Z.IsSphericalSpectralMeasure Sg (Z.P h) ν → ∀ᵐ x ∂ν, ∃ S, IsDatumOfIsobaricSum Sg r S x)
end ArtinGalois.AdelicMeasuresSpectralDensities
