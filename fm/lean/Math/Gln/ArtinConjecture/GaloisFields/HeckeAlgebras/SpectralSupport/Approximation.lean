import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.NullVectors
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSesquilinearForm
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.S3

variable {k : Type} [Field k] [NumberField k] [IsCMField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)}

theorem near (hSp2 : BilinearSpectralMeasure) (hSpectralMeasureExists : SpectralMeasureExists) (hr : 0 < r) (hX : MeasurableSet {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x})
    {u w δ : RamanujanSelberg.G k r → ℂ} (hu : IsNullVector Z Sg u) (hw : Z.L2 Sg w) (hδ : δ = (-1 : ℂ) • u + w) :
    ‖SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) w w‖ ≤ 2 * (eLpNorm δ 2 (Z.μ.restrict Z.D)).toReal * (eLpNorm w 2 (Z.μ.restrict Z.D)).toReal +
      (eLpNorm δ 2 (Z.μ.restrict Z.D)).toReal ^ 2 := by
  have hF := BM_Fo (r := r) hX
  have hδL : Z.L2 Sg δ := hδ ▸ L2_lin Z Sg (-1) hu.1 hw
  have hu_eq : u = (-1 : ℂ) • δ + w := by subst hδ; funext g; simp
  have e1 : SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) δ w = -1 * SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) u w + SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) w w := by
    subst hδ; exact Bq_smul_add_left hSp2 hr hF (-1) hu.1 hw hw
  have e2 : SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) u δ = SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) u w := by
    rw [Bq_eq_star_swap hSp2 hr hF star_Fo hu.1 hδL, Bq_eq_star_swap hSp2 hr hF star_Fo hu.1 hw]
    congr 1
    have : SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) δ u = -1 * SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) u u + SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) w u := by
      subst hδ; exact Bq_smul_add_left hSp2 hr hF (-1) hu.1 hw hu.1
    rw [this, hu.2]; ring
  have e3 : SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) u δ = -1 * SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) δ δ + SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) w δ := by
    have := Bq_smul_add_left hSp2 hr hF (-1) hδL hw hδL
    rw [← hu_eq] at this; exact this
  have e4 : SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) w w =
      SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) δ w + (-1 * SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) δ δ + SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) w δ) := by
    rw [← e3, e2, e1]; ring
  rw [e4]
  have b1 := norm_Bq_le hSp2 hr hF norm_complIndicator_le_one hδL hw
  have b2 := norm_Bq_le hSp2 hr hF norm_complIndicator_le_one hδL hδL
  have b3 := norm_Bq_le hSp2 hr hF norm_complIndicator_le_one hw hδL
  have t : ‖SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) δ w + (-1 * SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) δ δ + SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) w δ)‖ ≤
      ‖SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) δ w‖ + (‖SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) δ δ‖ + ‖SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) w δ‖) :=
    (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add (by simp) le_rfl)))
  nlinarith

theorem step3_gen (hSp2 : BilinearSpectralMeasure) (hSpectralMeasureExists : SpectralMeasureExists) (hL2 : HeckePreservesSphericalL2) (hA : HeckeAdjointSphericalL2) (hC : HeckeCommuteSphericalL2) (hD : St3Dens)
    (hr : 0 < r) (hX : MeasurableSet {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x})
    (hP : ∀ φ : RamanujanSelberg.G k r → ℂ, Continuous φ → HasCompactSupport φ →
      (∀ v ∉ Sg, (∀ x ∈ RamanujanSelberg.KO v r, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v x) = φ g ∧ φ (RamanujanSelberg.finitePlaceEmbedding v x * g) = φ g) ∧
        ∀ g, φ g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r) →
      Z.L2 Sg (Z.P φ) ∧ ∀ ν, Z.IsSphericalSpectralMeasure Sg (Z.P φ) ν → ∀ᵐ x ∂ν, ∃ S, IsDatumOfIsobaricSum Sg r S x)
    {w : RamanujanSelberg.G k r → ℂ} (hw : Z.InPoincareClosure Sg w) {ν : Measure (Dat k)} (hsp : Z.IsSphericalSpectralMeasure Sg w ν) :
    ∀ᵐ x ∂ν, ∃ S, IsDatumOfIsobaricSum Sg r S x := by
  have hwL : Z.L2 Sg w := ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩
  have hnP : ∀ φ : RamanujanSelberg.G k r → ℂ, Continuous φ → HasCompactSupport φ →
      (∀ v ∉ Sg, (∀ x ∈ RamanujanSelberg.KO v r, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v x) = φ g ∧ φ (RamanujanSelberg.finitePlaceEmbedding v x * g) = φ g) ∧
        ∀ g, φ g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r) → IsNullVector Z Sg (Z.P φ) := by
    intro φ h1 h2 h3
    obtain ⟨hL, hae⟩ := hP φ h1 h2 h3
    obtain ⟨ν', hsp'⟩ := hSpectralMeasureExists k r Z hr Sg _ hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
    refine ⟨hL, ?_⟩
    rw [Bq_Fo_self_eq_measure_compl hSp2 hr hX hL hsp']
    have h0 := ae_iff.mp (hae ν' hsp')
    rw [show {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x}ᶜ = {a | ¬ ∃ S, IsDatumOfIsobaricSum Sg r S a} from rfl, h0]
    simp
  set W := (eLpNorm w 2 (Z.μ.restrict Z.D)).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hB : ∀ e : ℝ, 0 < e → e ≤ 1 → ‖SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) w w‖ ≤ e * (2 * W + 1) := by
    intro e he he1
    obtain ⟨h, hc, hcs, hbi, hle⟩ := hw.2.2.2.2 e he
    obtain ⟨n, φ, l, hφ, hl, hPh⟩ := hD k r Z hr Sg h hc hcs hbi
    have hu : IsNullVector Z Sg (Z.P h) := by
      rw [hPh]
      exact isNullVector_sum hSp2 hSpectralMeasureExists hL2 hA hC hr hX (fun i => hkW (l i) (Z.P (φ i))) fun i =>
        isNullVector_heckeWord hSp2 hSpectralMeasureExists hL2 hA hC hr hX (hnP (φ i) (hφ i).1 (hφ i).2.1 (hφ i).2.2) (l i) (hl i)
    have hn := near hSp2 hSpectralMeasureExists hr hX hu hwL rfl
    have hδ : (-1 : ℂ) • Z.P h + w = w - Z.P h := by funext g; simp [sub_eq_neg_add]
    rw [hδ] at hn
    have hD0 : 0 ≤ (eLpNorm (w - Z.P h) 2 (Z.μ.restrict Z.D)).toReal := ENNReal.toReal_nonneg
    have hDe : (eLpNorm (w - Z.P h) 2 (Z.μ.restrict Z.D)).toReal ≤ e := ENNReal.toReal_le_of_le_ofReal he.le hle
    rw [← hW] at hn
    nlinarith [mul_le_mul_of_nonneg_right hDe hW0, mul_le_mul hDe hDe hD0 he.le]
  have hz : SpectralSesquilinearForm₂ Z Sg (SupportComplementIndicator Sg r) w w = 0 := by
    refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _))
    have hpos : 0 < 2 * W + 1 := by linarith
    have he : 0 < min 1 (ε / (2 * W + 1)) := lt_min one_pos (div_pos hε hpos)
    have := hB _ he (min_le_left _ _)
    have h2 : min 1 (ε / (2 * W + 1)) * (2 * W + 1) ≤ ε := by
      calc min 1 (ε / (2 * W + 1)) * (2 * W + 1) ≤ ε / (2 * W + 1) * (2 * W + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
        _ = ε := div_mul_cancel₀ _ hpos.ne'
    linarith
  rw [Bq_Fo_self_eq_measure_compl hSp2 hr hX hwL hsp, Complex.ofReal_eq_zero] at hz
  haveI := hsp.1
  have h0 : ν {x : Dat k | ∃ S, IsDatumOfIsobaricSum Sg r S x}ᶜ = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top _ _)
  exact ae_iff.mpr h0

theorem cStep3_of (hL2 : HeckePreservesSphericalL2) (hA : HeckeAdjointSphericalL2) (hC : HeckeCommuteSphericalL2) (hD : St3Dens) : ArtinGalois.BaseChangeLemmaOfInputs.CStep3 := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.CStep3
  intro hAp hSp2 hSpectralMeasureExists hXM hS3P k _ _ r Z hr Sg w ν hUnr hw hsp
  exact step3_gen hSp2 hSpectralMeasureExists hL2 hA hC hD hr (hXM k r Sg).1
    (fun φ h1 h2 h3 => ⟨(hS3P k r Z hr Sg φ 0 hUnr h1 h2 h3).1, fun ν' hs => (hS3P k r Z hr Sg φ ν' hUnr h1 h2 h3).2 hs⟩)
    hw hsp

end ArtinGaloisProofs.SpectralSesquilinearForm
