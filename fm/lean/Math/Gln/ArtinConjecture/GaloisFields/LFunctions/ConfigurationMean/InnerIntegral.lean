import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.IntegralSplitting
set_option autoImplicit false
open MeasureTheory Complex Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.NonemptyConfigurationTerms
open ArtinGalois.AW ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift

theorem kz_eq_kz_zero_mul_prod_exp {h : ℕ} (vdm : Bool) (η : Fin h → ℝ → ℂ) (j : ℤ) (z : Fin h → ℂ) :
    ArtinGalois.A9.kz vdm η j z = ArtinGalois.A9.kz vdm η 0 z * ∏ k, exp ((j : ℂ) * z k) := by
  simp only [ArtinGalois.A9.kz, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, Finset.prod_mul_distrib]
  ring

theorem hat_conj (η : ℝ → ℂ) (w : ℂ) : conj (hat η (conj w)) = hat (fun ν => conj (η ν)) w := by
  simp only [hat]
  rw [← integral_conj]
  congr 1; funext ν
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_conj, Complex.conj_ofReal]

theorem conj_kz_conj {h : ℕ} (vdm : Bool) (η : Fin h → ℝ → ℂ) (j : ℤ) (z : Fin h → ℂ) :
    conj (ArtinGalois.A9.kz vdm η j (fun k => conj (z k))) = ArtinGalois.A9.kz vdm (fun a ν => conj (η a ν)) j z := by
  simp only [ArtinGalois.A9.kz, map_mul, map_prod]
  congr 1
  · split_ifs
    · rw [RingHom.map_det]
      congr 1
      ext a b
      simp [Matrix.vandermonde, ← Complex.exp_conj]
    · simp
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [hat_conj, ← Complex.exp_conj, map_mul, Complex.conj_conj, map_intCast]

theorem test_conj {h r : ℕ} {b : ℝ} {η : ℝ → ℂ} (hη : Test h r b η) : Test h r b (fun ν => conj (η ν)) := by
  obtain ⟨h1, h2, h3⟩ := hη
  have heq : (fun ν => conj (η ν)) = (Complex.conjLIE : ℂ ≃ₗᵢ[ℝ] ℂ) ∘ η := by funext ν; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]; exact (Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp h1
  · refine le_trans (le_of_eq ?_) h2
    unfold tsupport; congr 1; ext ν; simp
  · intro k hk ν
    rw [heq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact h3 k hk ν

theorem ln_neg_eq_conj {h : ℕ} (b : ℝ) (s : Fin h → ℝ) : ln b (-s) = fun k => conj (ln b s k) := by
  funext k; simp [ln, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]

theorem inner_bound (hD : TwoBlockContourShift) (h d r : ℕ) (C : ℝ) (hC0 : 0 ≤ C) (hCr : C + 2 ≤ r) : ∃ K : ℝ,
    ∀ (vdm : Bool) (a b Bd : ℝ) (j : ℤ) (p₁ p₂ : ℂ[X]) (η : Fin h → ℝ → ℂ) (F : (Fin h → ℂ) → (Fin h → ℂ) → ℂ),
    (vdm = false → d = 0) → 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ j → p₁.Monic → p₁.natDegree = d → p₂.Monic →
    p₂.natDegree = d → (∀ k, Test h r 1 (η k)) → Moves a b Bd C p₁ p₂ F →
    ‖∫ zz : (Fin h → ℝ) × (Fin h → ℝ), ArtinGalois.A9.kz vdm η j (ln b zz.1) * conj (ArtinGalois.A9.kz vdm η j (ln b zz.2)) *
        F (ln b zz.1) (ln b (-zz.2))‖ ≤ K * Bd * Real.exp (2 * (a * j * h + (b - a) * j * d)) := by
  obtain ⟨K, hK⟩ := hD h d r C hC0 hCr
  refine ⟨K, fun vdm a b Bd j p₁ p₂ η F hv ha hab hb hj hp₁ hd₁ hp₂ hd₂ hη hM => ?_⟩
  obtain ⟨G, hG⟩ := hM
  have hmp : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin h → ℝ))
      (MeasurableEquiv.neg (Fin h → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  rw [← hmp.integral_comp']
  have key := hK vdm a b Bd (j : ℝ) p₁ p₂ η (fun a ν => conj (η a ν)) F G hv ha hab hb (by exact_mod_cast hj)
    hp₁ hd₁ hp₂ hd₂ (fun k => ⟨hη k, test_conj (hη k)⟩) hG
  refine le_of_eq_of_le (congrArg norm (integral_congr_ae (Filter.Eventually.of_forall fun zz => ?_))) key
  change ArtinGalois.A9.kz vdm η j (ln b zz.1) * conj (ArtinGalois.A9.kz vdm η j (ln b (-zz.2))) * F (ln b zz.1) (ln b (-(-zz.2))) = _
  rw [neg_neg, ln_neg_eq_conj, conj_kz_conj, kz_eq_kz_zero_mul_prod_exp vdm η j, kz_eq_kz_zero_mul_prod_exp vdm (fun a ν => conj (η a ν)) j]
  push_cast
  ring

end ArtinGaloisProofs.NonemptyConfigurationTerms
