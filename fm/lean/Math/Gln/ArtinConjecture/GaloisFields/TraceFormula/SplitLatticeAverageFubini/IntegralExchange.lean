import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.Section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitLatticeFubini
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ} (D : LocalCorrespondence.Ms x)

def wt (x : LocalCorrespondence.LF) (μ : Fin m → ℤ) : ℂ := ∏ i, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * μ i)

def pt (μ : Fin m → ℤ) (k : RamanujanSelberg.KO x.v m) : Matrix (Fin m) (Fin m) x.K :=
  diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val

theorem iwasawaIntegral_eq_tsum (f : x.G m → ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D f = ∑' μ : Fin m → ℤ, wt x μ * ∫ k, LocalCorrespondence.ev f (pt D μ k) ∂D.dk m := rfl

theorem ev_integral {Z : Type} [MeasurableSpace Z] (ν : Measure Z) (f : Z → x.G m → ℂ)
    (M : Matrix (Fin m) (Fin m) x.K) :
    LocalCorrespondence.ev (fun g => ∫ z, f z g ∂ν) M = ∫ z, LocalCorrespondence.ev (f z) M ∂ν := by
  unfold LocalCorrespondence.ev
  by_cases h : M.det ≠ 0
  · simp only [dif_pos h]
  · simp only [dif_neg h, integral_zero]

theorem ev_const_mul (c : ℂ) (f : x.G m → ℂ) (M : Matrix (Fin m) (Fin m) x.K) :
    LocalCorrespondence.ev (fun g => c * f g) M = c * LocalCorrespondence.ev f M := by
  unfold LocalCorrespondence.ev
  by_cases h : M.det ≠ 0
  · simp only [dif_pos h]
  · simp only [dif_neg h, mul_zero]

theorem iwasawaIntegral_const_mul (c : ℂ) (f : x.G m → ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun g => c * f g) = c * LocalCorrespondence.iwasawaIntegral₂ D f := by
  rw [iwasawaIntegral_eq_tsum, iwasawaIntegral_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun μ => ?_
  simp only [ev_const_mul, integral_const_mul]
  ring

theorem integral_iwasawaIntegral_swap {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [SFinite ν] [SFinite (D.dk m)]
    (f : Z → x.G m → ℂ)
    (hint : ∀ μ : Fin m → ℤ, Integrable (fun p : Z × RamanujanSelberg.KO x.v m => LocalCorrespondence.ev (f p.1) (pt D μ p.2)) (ν.prod (D.dk m)))
    (hsum : Summable fun μ : Fin m → ℤ =>
      ‖wt x μ‖ * ∫ p, ‖LocalCorrespondence.ev (f p.1) (pt D μ p.2)‖ ∂(ν.prod (D.dk m))) :
    ∫ z, LocalCorrespondence.iwasawaIntegral₂ D (f z) ∂ν = LocalCorrespondence.iwasawaIntegral₂ D (fun g => ∫ z, f z g ∂ν) := by
  simp only [iwasawaIntegral_eq_tsum]
  have hI : ∀ μ : Fin m → ℤ, Integrable (fun z => wt x μ * ∫ k, LocalCorrespondence.ev (f z) (pt D μ k) ∂D.dk m) ν :=
    fun μ => ((hint μ).integral_prod_left).const_mul _
  rw [← integral_tsum_of_summable_integral_norm hI]
  · refine tsum_congr fun μ => ?_
    rw [integral_const_mul]
    congr 1
    rw [integral_integral_swap (hint μ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    exact (ev_integral ν f (pt D μ k)).symm
  · refine hsum.of_nonneg_of_le (fun μ => integral_nonneg fun _ => norm_nonneg _) fun μ => ?_
    have h1 : ∫ z, ‖wt x μ * ∫ k, LocalCorrespondence.ev (f z) (pt D μ k) ∂D.dk m‖ ∂ν =
        ‖wt x μ‖ * ∫ z, ‖∫ k, LocalCorrespondence.ev (f z) (pt D μ k) ∂D.dk m‖ ∂ν := by
      simp only [norm_mul]; exact integral_const_mul _ _
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [integral_prod _ (hint μ).norm]
    refine integral_mono ((hint μ).integral_prod_left.norm) ((hint μ).norm.integral_prod_left) fun z => ?_
    exact norm_integral_le_integral_norm _

def IwasawaIntegrable {Z : Type} [MeasurableSpace Z] (ν : Measure Z) (f : Z → x.G m → ℂ) : Prop :=
  (∀ μ : Fin m → ℤ, Integrable (fun p : Z × RamanujanSelberg.KO x.v m => LocalCorrespondence.ev (f p.1) (pt D μ p.2)) (ν.prod (D.dk m))) ∧
    Summable fun μ : Fin m → ℤ => ‖wt x μ‖ * ∫ p, ‖LocalCorrespondence.ev (f p.1) (pt D μ p.2)‖ ∂(ν.prod (D.dk m))

theorem integral_iwasawaIntegral_swap_of_iwasawaIntegrable {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [SFinite ν] [SFinite (D.dk m)]
    (f : Z → x.G m → ℂ) (h : IwasawaIntegrable D ν f) :
    ∫ z, LocalCorrespondence.iwasawaIntegral₂ D (f z) ∂ν = LocalCorrespondence.iwasawaIntegral₂ D (fun g => ∫ z, f z g ∂ν) :=
  integral_iwasawaIntegral_swap D ν f h.1 h.2

theorem iwasawaIntegral_congr_ae (f g : x.G m → ℂ)
    (h : ∀ μ : Fin m → ℤ, ∀ᵐ k ∂D.dk m, ∀ a : x.G m, a.val = pt D μ k → f a = g a) :
    LocalCorrespondence.iwasawaIntegral₂ D f = LocalCorrespondence.iwasawaIntegral₂ D g := by
  rw [iwasawaIntegral_eq_tsum, iwasawaIntegral_eq_tsum]
  refine tsum_congr fun μ => ?_
  congr 1
  refine integral_congr_ae ((h μ).mono fun k hk => ?_)
  unfold LocalCorrespondence.ev
  by_cases hd : (pt D μ k).det ≠ 0
  · simp only [dif_pos hd]
    exact hk _ rfl
  · simp only [dif_neg hd]

end ArtinGaloisProofs.SplitLatticeFubini
