import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeOperatorsL2
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSesquilinearForm
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] [IsCMField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k))

def SpectralSesquilinearForm₂ (F : Dat k → ℂ) (u u' : RamanujanSelberg.G k r → ℂ) : ℂ :=
  if h : ∃ ν d, Z.IsMixedSpectralMeasure Sg u u' ν d then ∫ x, F x * h.choose_spec.choose x ∂h.choose else 0

theorem L2_lin {u u' : RamanujanSelberg.G k r → ℂ} (a : ℂ) (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u') : Z.L2 Sg (a • u + u') :=
  ⟨(hu.1.const_smul a).add hu'.1, fun γ g => by simp [hu.2.1 γ g, hu'.2.1 γ g],
    fun v hv x hx g => by simp [hu.2.2.1 v hv x hx g, hu'.2.2.1 v hv x hx g], (hu.2.2.2.const_smul a).add hu'.2.2.2⟩

theorem L2_zero : Z.L2 Sg (0 : RamanujanSelberg.G k r → ℂ) :=
  ⟨continuous_const, fun _ _ => rfl, fun _ _ _ _ _ => rfl, MemLp.zero⟩

variable {Z Sg}

theorem spectralSesquilinearForm_eq_integral (hSp2 : BilinearSpectralMeasure) (hr : 0 < r) {F : Dat k → ℂ} (hF : IsBoundedMeasurable₃ F) {u u' : RamanujanSelberg.G k r → ℂ}
    (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u') {ν : Measure (Dat k)} {d : Dat k → ℂ} (h : Z.IsMixedSpectralMeasure Sg u u' ν d) :
    SpectralSesquilinearForm₂ Z Sg F u u' = ∫ x, F x * d x ∂ν := by
  have hex : ∃ ν d, Z.IsMixedSpectralMeasure Sg u u' ν d := ⟨ν, d, h⟩
  rw [SpectralSesquilinearForm₂, dif_pos hex]
  exact (hSp2 k r Z hr Sg u u' hu hu').2.1 _ _ _ _ hex.choose_spec.choose_spec h F hF

theorem norm_Bq_le (hSp2 : BilinearSpectralMeasure) (hr : 0 < r) {F : Dat k → ℂ} (hF : IsBoundedMeasurable₃ F) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    {u u' : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u') :
    ‖SpectralSesquilinearForm₂ Z Sg F u u'‖ ≤ (eLpNorm u 2 (Z.μ.restrict Z.D)).toReal * (eLpNorm u' 2 (Z.μ.restrict Z.D)).toReal := by
  obtain ⟨⟨ν, d, h, hb⟩, -⟩ := hSp2 k r Z hr Sg u u' hu hu'
  rw [spectralSesquilinearForm_eq_integral hSp2 hr hF hu hu' h]
  haveI := h.1
  have h1 : ‖∫ x, F x * d x ∂ν‖ ≤ 1 * ν.real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_one₀ (hF1 x) (norm_nonneg _) (h.2.2.1 x))
  rw [one_mul, measureReal_def] at h1
  rw [← ENNReal.toReal_mul]
  exact h1.trans (ENNReal.toReal_mono (ENNReal.mul_ne_top hu.2.2.2.eLpNorm_ne_top hu'.2.2.2.eLpNorm_ne_top) hb)

theorem Bq_smul_add_left (hSp2 : BilinearSpectralMeasure) (hr : 0 < r) {F : Dat k → ℂ} (hF : IsBoundedMeasurable₃ F) (a : ℂ) {u u₁ u' : RamanujanSelberg.G k r → ℂ}
    (hu : Z.L2 Sg u) (hu₁ : Z.L2 Sg u₁) (hu' : Z.L2 Sg u') :
    SpectralSesquilinearForm₂ Z Sg F (a • u + u₁) u' = a * SpectralSesquilinearForm₂ Z Sg F u u' + SpectralSesquilinearForm₂ Z Sg F u₁ u' := by
  obtain ⟨⟨ν, d, h, -⟩, -⟩ := hSp2 k r Z hr Sg u u' hu hu'
  obtain ⟨⟨ν₁, d₁, h₁, -⟩, -⟩ := hSp2 k r Z hr Sg u₁ u' hu₁ hu'
  have hL := L2_lin Z Sg a hu hu₁
  obtain ⟨⟨ν₂, d₂, h₂, -⟩, -⟩ := hSp2 k r Z hr Sg _ u' hL hu'
  rw [spectralSesquilinearForm_eq_integral hSp2 hr hF hu hu' h, spectralSesquilinearForm_eq_integral hSp2 hr hF hu₁ hu' h₁, spectralSesquilinearForm_eq_integral hSp2 hr hF hL hu' h₂]
  exact (hSp2 k r Z hr Sg u u' hu hu').2.2.2.2 u₁ a ν d ν₁ d₁ ν₂ d₂ hu₁ h h₁ h₂ F hF

theorem Bq_eq_star_swap (hSp2 : BilinearSpectralMeasure) (hr : 0 < r) {F : Dat k → ℂ} (hF : IsBoundedMeasurable₃ F) (hFs : ∀ x, star (F x) = F x)
    {u u' : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u') :
    SpectralSesquilinearForm₂ Z Sg F u u' = star (SpectralSesquilinearForm₂ Z Sg F u' u) := by
  obtain ⟨⟨ν, d, h, -⟩, -⟩ := hSp2 k r Z hr Sg u u' hu hu'
  obtain ⟨⟨ν', d', h', -⟩, -⟩ := hSp2 k r Z hr Sg u' u hu' hu
  rw [spectralSesquilinearForm_eq_integral hSp2 hr hF hu hu' h, spectralSesquilinearForm_eq_integral hSp2 hr hF hu' hu h']
  have := (hSp2 k r Z hr Sg u u' hu hu').2.2.2.1 ν d ν' d' h h' F hF
  simp only [hFs] at this
  exact this

theorem Bq_self_eq_integral (hSp2 : BilinearSpectralMeasure) (hr : 0 < r) {F : Dat k → ℂ} (hF : IsBoundedMeasurable₃ F) {u : RamanujanSelberg.G k r → ℂ}
    (hu : Z.L2 Sg u) {ν : Measure (Dat k)} (hsp : Z.IsSphericalSpectralMeasure Sg u ν) : SpectralSesquilinearForm₂ Z Sg F u u = ∫ x, F x ∂ν := by
  rw [spectralSesquilinearForm_eq_integral hSp2 hr hF hu hu ((hSp2 k r Z hr Sg u u hu hu).2.2.1 ν hsp)]
  simp

end ArtinGaloisProofs.SpectralSesquilinearForm
