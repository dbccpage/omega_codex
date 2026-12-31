import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.SliceBound
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4

theorem meas_Cc {Bs : Base} {m : ℕ} (π : Fin m → Bs.Form) : Measurable (Cc π) := by
  have : Continuous (Cc π) := by unfold Cc; fun_prop
  exact this.measurable

theorem ofReal_iSup_min (a b : ℝ) (hb : 0 ≤ b) :
    ENNReal.ofReal (a * b) = ⨆ K : ℕ, ENNReal.ofReal (min a K * b) := by
  refine le_antisymm ?_ (iSup_le fun K => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hb))
  obtain ⟨K, hK⟩ := exists_nat_ge a
  exact le_iSup_of_le K (by rw [min_eq_left hK])

def tf {m : ℕ} (a : ℝ) (z : ℂ) : ℂ := (a : ℂ) * (starRingEnd ℂ z / (‖z‖ : ℂ))

theorem truncatedTestFunction_mul {m : ℕ} (a : ℝ) (z : ℂ) : tf (m := m) a z * z = ((a * ‖z‖ : ℝ) : ℂ) := by
  unfold tf
  by_cases h : z = 0
  · simp [h]
  · have h' : (‖z‖ : ℂ) ≠ 0 := by simpa using h
    rw [mul_assoc, div_mul_eq_mul_div, Complex.conj_mul']
    push_cast
    field_simp

theorem norm_truncatedTestFunction {m : ℕ} (a : ℝ) (z : ℂ) (ha : 0 ≤ a) : ‖tf (m := m) a z‖ ≤ a := by
  unfold tf
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
  refine mul_le_of_le_one_right ha ?_
  rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm]
  exact div_self_le_one _

theorem trans_holds : ArtinGaloisProofs.a12_l4n.Trans := by
  intro k _ _ k' L K _ _ hS T r s Λ Sg ν d hsum
  let a : ∀ c : Cf (base T) r, ℕ → (Fin c.1 → ℝ) → ℝ := fun c K t => min (max (Cc c.2.1 t ^ s) 0) K
  have ha0 : ∀ c K t, 0 ≤ a c K t := fun c K t => le_min (le_max_right _ _) (Nat.cast_nonneg _)
  have hmeasd : ∀ c : Cf (base T) r, Measurable (Λ.d c.2.1) := fun c => (Λ.fin _ c.2.1).2.1
  have hmeasa : ∀ c K, Measurable (a c K) := fun c K =>
    (((meas_Cc c.2.1).pow_const s).max measurable_const).min measurable_const
  have key : ∀ (Fs : Finset (Cf (base T) r)) (K : ℕ), ∑ c ∈ Fs, ∫⁻ t, ENNReal.ofReal (a c K t * ‖Λ.d c.2.1 t‖) ∂Λ.ν c.2.1 ≤
      ∑' t, ∫⁻ x, SpectralDataWeight T (Sg t) r s x * ‖d t x‖₊ ∂ν t := by
    intro Fs K
    let G : ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ := fun c t => tf (m := c.1) (a c K t) (Λ.d c.2.1 t)
    have hGm : ∀ c, Measurable (G c) := fun c => by
      have h1 : Measurable fun t => ((a c K t : ℝ) : ℂ) := Complex.measurable_ofReal.comp (hmeasa c K)
      have h2 : Measurable fun t => starRingEnd ℂ (Λ.d c.2.1 t) := Complex.continuous_conj.measurable.comp (hmeasd c)
      have h3 : Measurable fun t => ((‖Λ.d c.2.1 t‖ : ℝ) : ℂ) := Complex.measurable_ofReal.comp (hmeasd c).norm
      exact h1.mul (h2.div h3)
    have hGb : ∀ c t, ‖G c t‖ ≤ a c K t := fun c t => norm_truncatedTestFunction _ _ (ha0 c K t)
    have hs : ∀ c : Cf (base T) r, HasSum (fun t => ∫ x, ArtinGalois.SliceCentralCharacter.lift (Sg t) c.2.1 (G c) x * d t x ∂ν t)
        (∫ u, G c u * Λ.d c.2.1 u ∂Λ.ν c.2.1) := fun c =>
      hsum c.1 c.2.1 c.2.2 (G c) (hGm c) ⟨K, fun t => (hGb c t).trans (min_le_right _ _)⟩
    have hint : ∀ c : Cf (base T) r, ∫ u, G c u * Λ.d c.2.1 u ∂Λ.ν c.2.1 = ((∫ u, a c K u * ‖Λ.d c.2.1 u‖ ∂Λ.ν c.2.1 : ℝ) : ℂ) := by
      intro c
      simp only [G, truncatedTestFunction_mul]
      exact integral_ofReal
    have hI : ∀ c : Cf (base T) r, Integrable (fun u => a c K u * ‖Λ.d c.2.1 u‖) (Λ.ν c.2.1) := by
      intro c
      haveI := (Λ.fin _ c.2.1).1
      refine Integrable.of_bound (((hmeasa c K).mul (hmeasd c).norm).aestronglyMeasurable) K (Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (ha0 c K u) (norm_nonneg _))]
      calc a c K u * ‖Λ.d c.2.1 u‖ ≤ K * 1 :=
            mul_le_mul (min_le_right _ _) ((Λ.fin _ c.2.1).2.2 u) (norm_nonneg _) (Nat.cast_nonneg _)
        _ = K := mul_one _
    have step1 : ∑ c ∈ Fs, ∫⁻ t, ENNReal.ofReal (a c K t * ‖Λ.d c.2.1 t‖) ∂Λ.ν c.2.1 =
        ENNReal.ofReal (∑ c ∈ Fs, ∫ u, a c K u * ‖Λ.d c.2.1 u‖ ∂Λ.ν c.2.1) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun c _ => integral_nonneg fun u => mul_nonneg (ha0 c K u) (norm_nonneg _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hI c) (Eventually.of_forall fun u => mul_nonneg (ha0 c K u) (norm_nonneg _))]
    rw [step1]
    have hA := hasSum_sum (s := Fs) fun c _ => hs c
    calc ENNReal.ofReal (∑ c ∈ Fs, ∫ u, a c K u * ‖Λ.d c.2.1 u‖ ∂Λ.ν c.2.1)
        ≤ ‖∑ c ∈ Fs, ∫ u, G c u * Λ.d c.2.1 u ∂Λ.ν c.2.1‖ₑ := by
          simp only [hint, ← Complex.ofReal_sum]
          rw [← ofReal_norm, Complex.norm_real]
          exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _)
      _ ≤ ∑' t, ‖∑ c ∈ Fs, ∫ x, ArtinGalois.SliceCentralCharacter.lift (Sg t) c.2.1 (G c) x * d t x ∂ν t‖ₑ := enorm_hasSum_le hA
      _ ≤ ∑' t, ∫⁻ x, SpectralDataWeight T (Sg t) r s x * ‖d t x‖₊ ∂ν t :=
          ENNReal.tsum_le_tsum fun t => slice_bound T r s (Sg t) (ν t) (d t) Fs G
            fun c u => (hGb c u).trans (min_le_left _ _)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun Fs => ?_
  have hlim : ∀ c : Cf (base T) r, ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ s * ‖Λ.d c.2.1 t‖) ∂Λ.ν c.2.1 =
      ⨆ K : ℕ, ∫⁻ t, ENNReal.ofReal (a c K t * ‖Λ.d c.2.1 t‖) ∂Λ.ν c.2.1 := by
    intro c
    rw [← lintegral_iSup]
    · refine lintegral_congr fun t => ?_
      rw [← ofReal_iSup_min _ _ (norm_nonneg _)]
      rcases le_total (Cc c.2.1 t ^ s) 0 with h | h
      · rw [max_eq_right h, zero_mul, ENNReal.ofReal_zero]
        exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _))
      · rw [max_eq_left h]
    · exact fun K => ((hmeasa c K).mul (hmeasd c).norm).ennreal_ofReal
    · intro K K' hK t
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min_left _ (by exact_mod_cast hK)) (norm_nonneg _))
  simp only [hlim]
  rw [ENNReal.finsetSum_iSup_of_monotone]
  · exact iSup_le fun K => key Fs K
  · intro c K K' hK
    exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min_left _ (by exact_mod_cast hK)) (norm_nonneg _))

end ArtinGaloisProofs.a12_l4n
