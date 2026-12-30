import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralMeasure
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AdelicMeasuresSpectralDensities
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs
def IsBoundedMeasurable₃ {X : Type} [MeasurableSpace X] (m : X → ℂ) : Prop := Measurable m ∧ ∃ B, ∀ x, ‖m x‖ ≤ B
def SpecThm : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ι : Type) [Countable ι]
  (T : ι → H →L[ℂ] H), (∀ i j, Commute (T i) (T j) ∧ Commute (T i) (star (T j))) →
  ∃ (Φ : ((ι → ℂ) → ℂ) → H →L[ℂ] H) (μ : H → Measure (ι → ℂ)), Φ 1 = 1 ∧
    (∀ w, IsFiniteMeasure (μ w) ∧ ∀ᵐ x ∂μ w, ∀ i, ‖x i‖ ≤ ‖T i‖) ∧ ∀ m, IsBoundedMeasurable₃ m →
      (∀ w, ‖Φ m w‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ w) ∧ Φ (star m) = star (Φ m) ∧ (∀ c : ℂ, Φ (c • m) = c • Φ m) ∧
      (∀ m', IsBoundedMeasurable₃ m' → Φ (m * m') = Φ m * Φ m' ∧ Φ (m + m') = Φ m + Φ m') ∧
      (∀ i, IsBoundedMeasurable₃ (fun x => x i * m x) → Φ (fun x => x i * m x) = T i * Φ m) ∧
      ∀ A : H →L[ℂ] H, (∀ i, Commute A (T i) ∧ Commute A (star (T i))) → Commute A (Φ m)
def WhittakerSobolevInequality : Prop := ForallCMFieldData fun k _ _ _ r Z => ∃ (j : ℕ) (C : ℝ), ∀ (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
  (∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) → 0 < L → Lev L w → 0 ≤ B → Z.Sob j B w → ‖Z.WhittakerCoefficientAt w 1‖ ≤ C * L ^ C * B
variable {k : Type} [Field k] [NumberField k] {r : ℕ}
abbrev LocalElementWord (k : Type) [Field k] [NumberField k] (r : ℕ) : Type := List (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k))
def evW (l : LocalElementWord k r) (x : Dat k) : ℂ := (l.map fun p => evX x p.1 p.2⁻¹).prod
def hkW (l : LocalElementWord k r) (w : RamanujanSelberg.G k r → ℂ) : RamanujanSelberg.G k r → ℂ := l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) w
def Fix.IsSphericalSpectralMeasure (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (ν : Measure (Dat k)) : Prop := IsFiniteMeasure ν ∧
  (∀ᵐ x ∂ν, (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg, ∃ t : Fin r → ℂ, (∀ i, t i ≠ 0) ∧ ∀ m, x v m = ∑ i, t i ^ m) ∧
  ∀ l l' : LocalElementWord k r, (∀ p ∈ l ++ l', p.1 ∉ Sg) → Integrable (fun x => evW l x * star (evW l' x)) ν ∧
    ∫ x, evW l x * star (evW l' x) ∂ν = ∫ g in Z.D, hkW l w g * star (hkW l' w g) ∂Z.μ
def SpectralMeasureExists : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ), Continuous w →
  (∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) → (∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) →
  MemLp w 2 (Z.μ.restrict Z.D) → ∃ ν, Z.IsSphericalSpectralMeasure Sg w ν
def Step1 : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) ν, Continuous w →
  (∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) → (∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) →
  MemLp w 2 (Z.μ.restrict Z.D) → Z.IsSphericalSpectralMeasure Sg w ν → ∀ᵐ x ∂ν, ∃ S : RamanujanSelberg.RealIsobaricSum k, (∀ i, Sph (S.f i).φ) ∧ S.rank = r ∧
    ∀ v ∉ Sg, ∃ a, IsobaricHasSatakeParameter S v a ∧ ∀ m, x v m = ps a m
def SpectralMeasureNoShifts : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) ν, Z.Unr Sg → Z.InPoincareClosure Sg w →
  Z.IsSphericalSpectralMeasure Sg w ν → ∀ᵐ x ∂ν, ∃ S, IsDatumOfIsobaricSum Sg r S x
end ArtinGalois.AdelicMeasuresSpectralDensities
