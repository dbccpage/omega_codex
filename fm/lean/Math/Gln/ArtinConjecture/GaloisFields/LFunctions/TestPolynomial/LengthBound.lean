import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.WeightIntegrable
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem mono_zero {m : ℕ} (π : Fin m → Form k) (μ : (base T).P →₀ ℕ) (p : (base T).P) (hp : p ∈ μ.support)
    (hpS : pl p ∈ (W0 T Tw n gc).S) (u : Fin m → ℂ) : mono (bd T Tw n gc π u) μ = 0 := by
  unfold mono Finsupp.prod
  refine Finset.prod_eq_zero hp ?_
  have : bd T Tw n gc π u p = 0 := by
    rw [bd_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    show off (PlacesOfRealSubfield Tw) ((base T).dat (π a)) p * _ = 0
    unfold off
    split_ifs with h
    · exact zero_mul _
    · exact absurd hpS h
  show bd T Tw n gc π u p ^ μ p = 0
  rw [this, zero_pow (Finsupp.mem_support_iff.1 hp)]

theorem mem_core (hax : HasBoundedNormMultiplicity (places k)) (i : Fam Tw) {m : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (K₁ : ℝ)
    (hK : ∀ a p, ‖(base T).dat (π a) p‖ ≤ K₁) (hK0 : 0 ≤ K₁)
    (heps : ∀ a, Continuous (eps Tw i (π a)) ∧ ∃ c > (0 : ℝ), ∀ u : ℂ, u.re = 2 → c ≤ ‖eps Tw i (π a) u‖)
    (Y : ℝ) (hY : 0 < Y) : testPolynomial T Tw n gc i π x Y ∈ (W0 T Tw n gc).LenK i (3 * Y) := by
  have hq : ∀ p : (base T).P, 1 ≤ nm p := fun p => le_trans (by norm_num) (two_le_primeNorm₂ hax p)
  set F := (len_finite (B := (base T).toPlaces) hax (3 * Y)).toFinset with hFdef
  have hF : ∀ μ : (base T).P →₀ ℕ, (len μ : ℝ) < 3 * Y → μ ∈ F := fun μ h => by simpa [hFdef] using h
  set Φ := QuadraticExpSeries (fun p => fun h => (W0 T Tw n gc).x i p h) with hΦ
  set cf : ((base T).P →₀ ℕ) → (Fin m → ℝ) → ℂ := fun μ t =>
    (η₀ (Real.log (len μ / Y)) : ℂ) * mono (bd T Tw n gc π (line 2 t)) μ with hcf
  have hint : ∀ μ, Integrable (fun t => wt T Tw n gc i π x (line 2 t) * cf μ t) := fun μ =>
    integ T Tw n gc hax i π x K₁ hK hK0 heps _ μ
  have hcut : ∀ t : Fin m → ℝ, cut Φ (bd T Tw n gc π (line 2 t)) Y =
      ∑ μ ∈ F, cf μ t • MvPowerSeries.coeff μ Φ := fun t => cut_eq hq Φ _ Y hY F hF
  have heq : testPolynomial T Tw n gc i π x Y = ∑ μ ∈ F,
      (((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, wt T Tw n gc i π x (line 2 t) * cf μ t) • MvPowerSeries.coeff μ Φ := by
    funext g
    have hI : (fun t : Fin m → ℝ => wt T Tw n gc i π x (line 2 t) * cut Φ (bd T Tw n gc π (line 2 t)) Y g) =
        fun t => ∑ μ ∈ F, wt T Tw n gc i π x (line 2 t) * cf μ t * MvPowerSeries.coeff μ Φ g := by
      funext t
      rw [hcut t, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    show ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, wt T Tw n gc i π x (line 2 t) * cut Φ (bd T Tw n gc π (line 2 t)) Y g = _
    rw [hI, integral_finset_sum F fun μ _ => (hint μ).mul_const _, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, integral_mul_const]
    ring
  rw [heq]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hS' : ∀ p ∈ μ.support, pl p ∉ (W0 T Tw n gc).S
  · have hl : (len μ : ℝ) < 3 * Y := by simpa [hFdef] using hμ
    exact Submodule.smul_mem _ _ (monomialSpan_le_LenK (W0 T Tw n gc) i hq μ hS' (3 * Y) hl.le (coeff_quadraticExpSeries_mem₂ _ μ))
  · push_neg at hS'
    obtain ⟨p, hp, hpS⟩ := hS'
    have h0 : (∫ t, wt T Tw n gc i π x (line 2 t) * cf μ t) = 0 := by
      simp [hcf, mono_zero T Tw n gc π μ p hp hpS]
    rw [h0, mul_zero, zero_smul]
    exact zero_mem _

end ArtinGaloisProofs.a12_s12
