import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerCoefficients.InductionStep
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerNonvanishing.Main
import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.Nondegenerate
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.ProductMeasures.ShearInvariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.ProductBoxCondition
import Gln.ArtinConjecture.GaloisFields.Adeles.FourierUniqueness.Main
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.ProductMeasures.SumIndexEquivalence
set_option autoImplicit false
open NumberField Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.WhittakerCoefficientInjective
open ArtinGalois.GlobalWhittakerIntegral ArtinGalois.F3G ArtinGaloisProofs.ColumnIntegralInduction ArtinGalois.AdelicMeasuresSpectralDensities

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem alg_inj : Function.Injective (algebraMap K (RamanujanSelberg.Ad K)) :=
  fun _ _ h => (algebraMap K (NumberField.InfiniteAdeleRing K)).injective (congrArg Prod.fst h)

theorem isCuspForm_of_mem_span (hn : 0 < n) {f φ : RamanujanSelberg.G K n → ℂ} (hf : RamanujanSelberg.IsCuspForm f) (hφ : φ ∈ ArtinGalois.Aut.SatakeSpan f)
    (h0 : φ ≠ 0) : RamanujanSelberg.IsCuspForm φ := by
  by_cases hs : ArtinGalois.Aut.Sph f
  · obtain ⟨e, hE⟩ := RamanujanSelberg.exists_adelicModelComparison K n
    obtain ⟨π, -, hR⟩ := (ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds K n e hn hE).1 f hf hs
    exact ArtinGaloisProofs.B3span.isCuspForm_of_mem_spanOfForm e hE π hR hφ h0
  · exfalso
    apply h0
    have hb : ArtinGalois.Aut.SatakeSpan f = ⊥ := by
      unfold ArtinGalois.Aut.SatakeSpan
      rw [Submodule.span_eq_bot]
      intro x hx
      exact absurd hx.1 hs
    rw [hb] at hφ
    exact (Submodule.mem_bot ℂ).1 hφ

theorem columnIntegral_eq_zero_of_whittaker_eq_zero (Z : Fix K n) {φ : RamanujanSelberg.G K n → ℂ} (hφc : Continuous φ)
    (hφi : ∀ (γ : GL (Fin n) K) g, φ (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * g) = φ g)
    (hφb : ∃ C, ∀ g, ‖φ g‖ ≤ C) (hz : ∀ g, Z.WhittakerCoefficientAt φ g = 0) : ∀ g, PartialWhittakerIntegral Z.ψ φ (n - 1) g = 0 := by
  have hs := ArtinGalois.GlobalWhittakerIntegral.shearI_holds
  have hL := ArtinGalois.GlobalWhittakerIntegral.linI_holds
  have hb := ArtinGalois.GlobalWhittakerIntegral.adelicQuotientIntegralBasics_holds
  have hΨ : IsAdeleClassAddChar Z.ψ := ⟨Z.cont, Z.triv⟩
  have hP : ∀ m, m ≤ n - 1 → P Z.ψ φ m := by
    intro m
    induction m with
    | zero => exact fun _ => P_zero Z.ψ φ hφc hφi
    | succ m ih => exact fun h => P_succ hs hb Z.ψ hΨ φ m (by omega) (ih (by omega))
  have hI : ∀ m, m ≤ n - 1 → ∀ g, ∫ u in Z.DU, PartialWhittakerIntegral Z.ψ φ m (u.1 * g) * (Z.χ u.1)⁻¹ ∂Z.μU = 0 := by
    intro m
    induction m with
    | zero => exact fun _ g => hz g
    | succ m ih =>
      intro hm g
      have hm' : m + 1 < n := by omega
      have hPm := hP m (by omega)
      obtain ⟨hc, -, he⟩ := hPm
      have hU : ∀ γ : RamanujanSelberg.G K n, γ ∈ RationalGeneralLinear K n → γ ∈ AdelicUpperUnipotent K n → ∀ h, PartialWhittakerIntegral Z.ψ φ m (γ * h) = PartialWhittakerIntegral Z.ψ φ m h := by
        rintro γ ⟨q, rfl⟩ hγU h
        have hu : IsUpperUnitriangular₂ (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) q) :=
          (ArtinGaloisProofs.SpectralMeasureRelations.adelicUnipotent_eq_upperUnitriangular (k := K) (r := n)).le hγU
        have hq : IsUpperUnitriangular₂ q := by
          refine ⟨fun a b hab => ?_, fun a => ?_⟩
          · have := hu.1 hab
            rw [ArtinGaloisProofs.WhittakerNonvanishing.generalLinearGroup_map_val_apply₂] at this
            exact alg_inj (by rw [this, map_zero])
          · have := hu.2 a
            rw [ArtinGaloisProofs.WhittakerNonvanishing.generalLinearGroup_map_val_apply₂] at this
            exact alg_inj (by rw [this, map_one])
        exact columnIntegral_rational_unitriangular_invariant hL hb hΨ hφc hφi m (hP m (by omega)) q hq h
      rw [step hs Z hΨ m hm' hc (exists_norm_Wc_le hφb m) (ArtinGaloisProofs.WhittakerNonvanishing.partialWhittaker_rational_mul Z.ψ φ hΨ hφc hφi hL hb m) he hU g,
        ih (by omega) g, mul_zero]
  intro g
  have h := hI (n - 1) le_rfl g
  obtain ⟨-, -, he⟩ := hP (n - 1) le_rfl
  have e : ∀ u : AdelicUpperUnipotent K n, PartialWhittakerIntegral Z.ψ φ (n - 1) (u.1 * g) * (Z.χ u.1)⁻¹ = PartialWhittakerIntegral Z.ψ φ (n - 1) g := by
    intro u
    have hu : IsUpperUnitriangular₂ u.1 := (ArtinGaloisProofs.SpectralMeasureRelations.adelicUnipotent_eq_upperUnitriangular (k := K) (r := n)).le u.2
    have hid : ∀ a b : Fin n, b.val + (n - 1) < n → u.1.val a b = if a = b then 1 else 0 := by
      intro a b hb'
      have := b.isLt
      rcases eq_or_ne a b with rfl | hab
      · rw [if_pos rfl, hu.2]
      · rw [if_neg hab]
        have hba : b < a := lt_of_le_of_ne (by rw [Fin.le_def]; omega) (Ne.symm hab)
        exact hu.1 hba
    rw [he u.1 hu hid g]
    have hχ : Z.χ u.1 = (Z.ψ (superdiagonalSum₄ u.1) : ℂ) := rfl
    rw [hχ, mul_comm, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
  have h2 : ∫ u in Z.DU, PartialWhittakerIntegral Z.ψ φ (n - 1) (u.1 * g) * (Z.χ u.1)⁻¹ ∂Z.μU = ∫ u in Z.DU, PartialWhittakerIntegral Z.ψ φ (n - 1) g ∂Z.μU :=
    integral_congr_ae (Filter.Eventually.of_forall e)
  rw [h2, setIntegral_const, Measure.real, Z.one, ENNReal.toReal_one, one_smul] at h
  exact h

end ArtinGaloisProofs.WhittakerCoefficientInjective
