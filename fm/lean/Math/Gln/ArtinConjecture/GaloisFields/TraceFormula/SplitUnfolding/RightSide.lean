import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.Defs
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnfoldingIwasawa
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS
attribute [local instance 2000] LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem ev_Am {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r : ℕ} (f : x.G r → ℂ) (i : IwasawaIndex x r) :
    ev f (IwasawaMatrix D i) = f (GeneralLinearGroup.mkOfDetNeZero (IwasawaMatrix D i) (det_Am_ne D i)) := dif_pos _

theorem iwasawaModulus_ne_zero {x : LocalCorrespondence.LF} {r : ℕ} (i : IwasawaIndex x r) : dl i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => zpow_ne_zero _ (q_ne x)

theorem ψz_ne (Q : QS G) (r' : ℕ) (z : VectorPair₂ Q (r' + 1)) : ψz Q r' z ≠ 0 := by
  unfold ψz
  exact Circle.coe_ne_zero _

theorem isFiniteMeasure_maximalCompactMeasure (Q : QS G) (hK : IsCompactMeasureNormalized Q.D) (r : ℕ) : IsFiniteMeasure (Q.D.dk r) :=
  ⟨by rw [hK r]; exact ENNReal.ofReal_lt_top⟩

theorem splitOrbitalZetaIntegral_int (Q : QS G) (n r' : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G (r' + 1) → ℂ) (s : ℂ)
    (hK : IsCompactMeasureNormalized Q.D) (z : VectorPair₂ Q (r' + 1))
    (hz : Integrable (fun i : IwasawaIndex Q.x (r' + 1) × IwasawaIndex Q.x (r' + 1) => dl i.1 * (dl i.2 *
      (TranslatedOrbitalIntegral Q n r' Φ z (IwasawaMatrix Q.D i.1) (IwasawaMatrix Q.D i.2) * ev W₁ (IwasawaMatrix Q.D i.1) * ev W₂ (IwasawaMatrix Q.D i.2) *
        ((ee (IwasawaMatrix Q.D i.1) (IwasawaMatrix Q.D i.2) : ℝ) : ℂ) ^ (s - ρc n (r' + 1)))))
      ((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1)))) :
    Q.SplitOrbitalZetaIntegral n (r' + 1) (trZ Q n r' Φ z) W₁ W₂ s = ∫ i, dl i.1 * (dl i.2 *
      (TranslatedOrbitalIntegral Q n r' Φ z (IwasawaMatrix Q.D i.1) (IwasawaMatrix Q.D i.2) * ev W₁ (IwasawaMatrix Q.D i.1) * ev W₂ (IwasawaMatrix Q.D i.2) *
        ((ee (IwasawaMatrix Q.D i.1) (IwasawaMatrix Q.D i.2) : ℝ) : ℂ) ^ (s - ρc n (r' + 1)))) ∂((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))) := by
  have := isFiniteMeasure_maximalCompactMeasure Q hK (r' + 1)
  set G0 : IwasawaIndex Q.x (r' + 1) → IwasawaIndex Q.x (r' + 1) → ℂ := fun i₁ i₂ =>
    TranslatedOrbitalIntegral Q n r' Φ z (IwasawaMatrix Q.D i₁) (IwasawaMatrix Q.D i₂) * ev W₁ (IwasawaMatrix Q.D i₁) * ev W₂ (IwasawaMatrix Q.D i₂) *
                               ((ee (IwasawaMatrix Q.D i₁) (IwasawaMatrix Q.D i₂) : ℝ) : ℂ) ^ (s - ρc n (r' + 1)) with hG0
  set F₂ : IwasawaIndex Q.x (r' + 1) → Q.x.G (r' + 1) → ℂ := fun i₁ a₂ =>
    Q.OrS n (r' + 1) (trZ Q n r' Φ z) (IwasawaMatrix Q.D i₁) a₂.val * ev W₁ (IwasawaMatrix Q.D i₁) * W₂ a₂ *
      ((‖(IwasawaMatrix Q.D i₁).det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (s - ((n : ℂ) - (r' + 1 : ℕ) - 1) / 2) with hF₂
  have hF₂e : ∀ i₁ i₂, ev (F₂ i₁) (IwasawaMatrix Q.D i₂) = G0 i₁ i₂ := fun i₁ i₂ => by
    rw [ev_Am]
    rw [hF₂, hG0]
    simp only [← ev_Am]
    rfl
  have hin : ∀ᵐ i₁ ∂νI Q.D (r' + 1), Integrable (fun i₂ => dl i₂ * G0 i₁ i₂) (νI Q.D (r' + 1)) := by
    filter_upwards [hz.prod_right_ae] with i₁ h
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 (iwasawaModulus_ne_zero i₁)) _).1 h
  have hF₁ : ∀ᵐ i₁ ∂νI Q.D (r' + 1), ev (fun a₁ : Q.x.G (r' + 1) => iwasawaIntegral₂ Q.D fun a₂ : Q.x.G (r' + 1) =>
      Q.OrS n (r' + 1) (trZ Q n r' Φ z) a₁.val a₂.val * W₁ a₁ * W₂ a₂ *
        ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (s - ((n : ℂ) - (r' + 1 : ℕ) - 1) / 2)) (IwasawaMatrix Q.D i₁) =
      ∫ i₂, dl i₂ * G0 i₁ i₂ ∂νI Q.D (r' + 1) := by
    filter_upwards [hin] with i₁ h
    rw [ev_Am]
    have e : iwasawaIntegral₂ Q.D (F₂ i₁) = ∫ i₂, dl i₂ * G0 i₁ i₂ ∂νI Q.D (r' + 1) := by
      rw [unipotentQuotientIntegral_eq_integral_iwasawa Q.D (F₂ i₁) (by simpa only [hF₂e] using h)]
      simp only [hF₂e]
    rw [← e, hF₂]
    simp only [← ev_Am]
    rfl
  have hout : Integrable (fun i₁ => dl i₁ * ∫ i₂, dl i₂ * G0 i₁ i₂ ∂νI Q.D (r' + 1)) (νI Q.D (r' + 1)) := by
    refine hz.integral_prod_left.congr (Filter.Eventually.of_forall fun i₁ => ?_)
    exact integral_const_mul (L := ℂ) (dl i₁) (fun i₂ => dl i₂ * G0 i₁ i₂)
  unfold QS.SplitOrbitalZetaIntegral
  rw [unipotentQuotientIntegral_eq_integral_iwasawa Q.D _ (hout.congr (by filter_upwards [hF₁] with i₁ h; rw [h]))]
  rw [integral_prod _ hz]
  refine integral_congr_ae ?_
  filter_upwards [hF₁] with i₁ h
  rw [h, integral_const_mul]


theorem rhs_eq (Q : QS G) (n r' : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G (r' + 1) → ℂ) (s : ℂ)
    (hK : IsCompactMeasureNormalized Q.D) (hI : Integrable (UnfoldedIwasawaIntegrand Q n r' Φ W₁ W₂ s) (μR Q (r' + 1))) :
    Integrable (fun z => Q.SplitOrbitalZetaIntegral n (r' + 1) (trZ Q n r' Φ z) W₁ W₂ s * ψz Q r' z) (dz Q (r' + 1)) ∧
    ∫ z, Q.SplitOrbitalZetaIntegral n (r' + 1) (trZ Q n r' Φ z) W₁ W₂ s * ψz Q r' z ∂dz Q (r' + 1) =
      ∫ w, UnfoldedIwasawaIntegrand Q n r' Φ W₁ W₂ s w ∂μR Q (r' + 1) := by
  have := isFiniteMeasure_maximalCompactMeasure Q hK (r' + 1)
  have hI' : Integrable (UnfoldedIwasawaIntegrand Q n r' Φ W₁ W₂ s) ((dz Q (r' + 1)).prod ((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1)))) := hI
  have key : ∀ᵐ z ∂dz Q (r' + 1), Q.SplitOrbitalZetaIntegral n (r' + 1) (trZ Q n r' Φ z) W₁ W₂ s * ψz Q r' z =
      ∫ i, UnfoldedIwasawaIntegrand Q n r' Φ W₁ W₂ s (z, i) ∂((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))) := by
    filter_upwards [hI'.prod_right_ae] with z hz
    have hz2 : Integrable (fun i : IwasawaIndex Q.x (r' + 1) × IwasawaIndex Q.x (r' + 1) => ψz Q r' z * (dl i.1 * (dl i.2 *
      (TranslatedOrbitalIntegral Q n r' Φ z (IwasawaMatrix Q.D i.1) (IwasawaMatrix Q.D i.2) * ev W₁ (IwasawaMatrix Q.D i.1) * ev W₂ (IwasawaMatrix Q.D i.2) *
        ((ee (IwasawaMatrix Q.D i.1) (IwasawaMatrix Q.D i.2) : ℝ) : ℂ) ^ (s - ρc n (r' + 1))))))
        ((νI Q.D (r' + 1)).prod (νI Q.D (r' + 1))) := hz
    have hz' := (integrable_const_mul_iff (isUnit_iff_ne_zero.2 (ψz_ne Q r' z)) _).1 hz2
    rw [splitOrbitalZetaIntegral_int Q n r' Φ W₁ W₂ s hK z hz', mul_comm, ← integral_const_mul]
    rfl
  refine ⟨hI'.integral_prod_left.congr (key.mono fun z h => h.symm), ?_⟩
  rw [integral_congr_ae key]
  exact (integral_prod _ hI').symm

end ArtinGaloisProofs.SplitUnfoldingIwasawa
