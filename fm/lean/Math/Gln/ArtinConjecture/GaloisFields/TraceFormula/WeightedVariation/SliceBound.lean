import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.Reduction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4

theorem enorm_finsum_mem_le {α : Type} (A : Set α) (f : α → ℂ) (g : α → ℝ≥0∞) (h : ∀ a ∈ A, ‖f a‖ₑ ≤ g a) :
    ‖∑ᶠ a ∈ A, f a‖ₑ ≤ ∑' a : A, g a := by
  rw [finsum_mem_def]
  by_cases hf : (Function.support (A.indicator f)).Finite
  · rw [finsum_eq_sum _ hf]
    refine (enorm_sum_le _ _).trans ?_
    rw [tsum_subtype A g]
    refine le_trans ?_ (ENNReal.sum_le_tsum hf.toFinset)
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a ∈ A
    · simp only [Set.indicator_of_mem ha]; exact h a ha
    · simp [ha]
  · rw [finsum_of_infinite_support hf]; simp

theorem enorm_hasSum_le {ι : Type} {a : ι → ℂ} {A : ℂ} (h : HasSum a A) : ‖A‖ₑ ≤ ∑' i, ‖a i‖ₑ :=
  le_of_tendsto' (continuous_enorm.tendsto A |>.comp h) fun F =>
    (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum F)

theorem sum_lintegral_le {α ι : Type} [MeasurableSpace α] (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

variable {k : Fld} [NumberField k] [IsCMField k]

theorem ofReal_max_zero (a : ℝ) : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · simp [max_eq_right h, ENNReal.ofReal_of_nonpos h]
  · simp [max_eq_left h]

theorem slice_bound {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    (r : ℕ) (s : ℝ) (Sg : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ)
    (Fs : Finset (Cf (base T) r)) (F : ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (hF : ∀ c t, ‖F c t‖ ≤ max (Cc c.2.1 t ^ s) 0) :
    ‖∑ c ∈ Fs, ∫ x, ArtinGalois.SliceCentralCharacter.lift Sg c.2.1 (F c) x * d x ∂ν‖ₑ ≤ ∫⁻ x, SpectralDataWeight T Sg r s x * ‖d x‖₊ ∂ν := by
  refine (enorm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun c _ => enorm_integral_le_lintegral_enorm _) ?_
  refine le_trans (sum_lintegral_le _ _ _) ?_
  refine lintegral_mono fun x => ?_
  simp only [enorm_mul]
  rw [← Finset.sum_mul]
  refine mul_le_mul' ?_ le_rfl
  refine le_trans (Finset.sum_le_sum fun c _ => ?_) (ENNReal.sum_le_tsum Fs)
  unfold ArtinGalois.SliceCentralCharacter.lift
  refine enorm_finsum_mem_le (LiftSummationSet Sg c.2.1 x) (fun t => (Nat.card {e : Equiv.Perm (Fin c.1) // c.2.1 ∘ e = c.2.1 ∧ t ∘ e = t} : ℂ) * F c t)
    (fun t => (Nat.card {e : Equiv.Perm (Fin c.1) // c.2.1 ∘ e = c.2.1 ∧ t ∘ e = t} : ℝ≥0∞) * ENNReal.ofReal (Cc c.2.1 t ^ s)) fun t ht => ?_
  rw [enorm_mul]
  refine mul_le_mul' (by rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]) ?_
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal (hF c t)).trans_eq (ofReal_max_zero _)

end ArtinGaloisProofs.a12_l4n
