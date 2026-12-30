import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalGammaFactor.Monomial
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.SupercuspidalSupport
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LaurentFunctionalEquation
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
variable {x : LocalCorrespondence.LF}

theorem norm_det_of_mem_integralGL₂ {n : ℕ} {k : x.G n} (hk : k ∈ RamanujanSelberg.KO x.v n) : ‖k.val.det‖ = 1 := by
  rw [ArtinGaloisProofs.GodementJacquetCases.integralGL_eq] at hk
  exact SymplecticTransfer.norm_det_integralGLSubgroup hk

theorem norm_det_uniformizer_zpow_mul (D : LocalCorrespondence.Ms x) (a : ℤ) (k : RamanujanSelberg.KO x.v 1) :
    ‖(diagonal (fun _ : Fin 1 => (D.ϖ ^ a).val) * k.1.val).det‖ = (x.q : ℝ) ^ (-a) := by
  rw [det_mul, norm_mul, norm_det_of_mem_integralGL₂ k.2, mul_one, det_diagonal, Fin.prod_univ_one, Units.val_zpow_eq_zpow_val,
    norm_zpow, ArtinGaloisProofs.GodementJacquetCases.norm_pi D, _root_.inv_zpow']
  rfl

theorem cpow_real (a : ℤ) (w : ℂ) : ((((x.q : ℝ) ^ (-a) : ℝ)) : ℂ) ^ w = ((x.q : ℂ) ^ (-w)) ^ a := by
  have hq : (0 : ℝ) < x.q := by exact_mod_cast (Nat.zero_lt_one.trans (q_gt x))
  have h1 : ((((x.q : ℝ) ^ (-a) : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (zpow_pos hq _).ne'
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero (q_ne x), ← Complex.exp_int_mul,
    ← Complex.ofReal_log (zpow_pos hq _).le, Real.log_zpow,
    show (x.q : ℂ) = ((x.q : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log hq.le]
  push_cast; ring_nf

theorem laurent_integral_GL1_of_det_bounded (D : LocalCorrespondence.Ms x) (G0 : x.G 1 → ℂ) (ρ : ℂ) (δ Δ : ℝ) (hδ : 0 < δ)
    (hsupp : ∀ h, G0 h ≠ 0 → δ ≤ ‖h.val.det‖ ∧ ‖h.val.det‖ ≤ Δ) :
    IsLaurentPolynomialInCpow x (fun s => LocalCorrespondence.iwasawaIntegral₂ D (fun h => G0 h * ((‖h.val.det‖ : ℝ) : ℂ) ^ (s - ρ))) := by
  have hq1 : (1 : ℝ) < x.q := by exact_mod_cast q_gt x
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt (max Δ δ⁻¹) hq1
  let I : ℤ → ℂ := fun a => ∫ k, LocalCorrespondence.ev G0 (diagonal (fun _ : Fin 1 => (D.ϖ ^ a).val) * k.1.val) ∂D.dk 1
  have hterm : ∀ s (b : Fin 1 → ℤ), (∏ i : Fin 1, (x.q : ℂ) ^ (((1 : ℤ) - 1 - 2 * i.val) * b i)) *
      ∫ k, LocalCorrespondence.ev (fun h => G0 h * ((‖h.val.det‖ : ℝ) : ℂ) ^ (s - ρ))
        (diagonal (fun i => (D.ϖ ^ b i).val) * k.1.val) ∂D.dk 1 =
      I (b 0) * ((x.q : ℂ) ^ ρ) ^ (b 0) * ((x.q : ℂ) ^ (-s)) ^ (b 0) := by
    intro s b
    have hb : (fun i : Fin 1 => (D.ϖ ^ b i).val) = fun _ => (D.ϖ ^ b 0).val := funext fun i => by rw [Subsingleton.elim i 0]
    simp only [Fin.prod_univ_one, Fin.val_zero, CharP.cast_eq_zero, mul_zero, sub_self, zero_mul,
      zpow_zero, one_mul, hb]
    have hev : ∀ k : RamanujanSelberg.KO x.v 1, LocalCorrespondence.ev (fun h => G0 h * ((‖h.val.det‖ : ℝ) : ℂ) ^ (s - ρ))
        (diagonal (fun _ : Fin 1 => (D.ϖ ^ b 0).val) * k.1.val) =
        LocalCorrespondence.ev G0 (diagonal (fun _ : Fin 1 => (D.ϖ ^ b 0).val) * k.1.val) * ((x.q : ℂ) ^ (-(s - ρ))) ^ (b 0) := by
      intro k
      have hd : (diagonal (fun _ : Fin 1 => (D.ϖ ^ b 0).val) * k.1.val).det ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_det_uniformizer_zpow_mul]; positivity
      simp only [LocalCorrespondence.ev, dif_pos hd]
      rw [← cpow_real]
      congr 3
      exact norm_det_uniformizer_zpow_mul D (b 0) k
    simp only [hev, integral_mul_const, I]
    rw [show -(s - ρ) = ρ + -s by ring, Complex.cpow_add _ _ (q_ne x), mul_zpow]; ring
  have hvan : ∀ a : ℤ, I a ≠ 0 → a ∈ Finset.Icc (-(A : ℤ)) A := by
    intro a ha
    obtain ⟨k, hk⟩ : ∃ k : RamanujanSelberg.KO x.v 1, LocalCorrespondence.ev G0 (diagonal (fun _ : Fin 1 => (D.ϖ ^ a).val) * k.1.val) ≠ 0 := by
      by_contra hno
      simp only [not_exists, not_not] at hno
      exact ha (by simp only [I, hno, integral_zero])
    have hd : (diagonal (fun _ : Fin 1 => (D.ϖ ^ a).val) * k.1.val).det ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_det_uniformizer_zpow_mul]; positivity
    simp only [LocalCorrespondence.ev, dif_pos hd] at hk
    obtain ⟨h1, h2⟩ := hsupp _ hk
    have hn : ‖(GeneralLinearGroup.mkOfDetNeZero _ hd).val.det‖ = (x.q : ℝ) ^ (-a) := norm_det_uniformizer_zpow_mul D a k
    rw [hn] at h1 h2
    have e1 : (x.q : ℝ) ^ (-a) < (x.q : ℝ) ^ (A : ℤ) := by
      rw [zpow_natCast]; exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_max_left _ _) hA)
    have e2 : (x.q : ℝ) ^ (-(A : ℤ)) < (x.q : ℝ) ^ (-a) := by
      rw [_root_.zpow_neg, zpow_natCast]
      calc ((x.q : ℝ) ^ A)⁻¹ < δ := by
            rw [inv_lt_comm₀ (by positivity) hδ]; exact lt_of_le_of_lt (le_max_right _ _) hA
        _ ≤ _ := h1
    have f1 := (zpow_lt_zpow_iff_right₀ hq1).1 e1
    have f2 := (zpow_lt_zpow_iff_right₀ hq1).1 e2
    simp only [Finset.mem_Icc]; omega
  have key : ∀ s, LocalCorrespondence.iwasawaIntegral₂ D (fun h => G0 h * ((‖h.val.det‖ : ℝ) : ℂ) ^ (s - ρ)) =
      ∑' b : Fin 1 → ℤ, ((∏ i : Fin 1, (x.q : ℂ) ^ (((1 : ℤ) - 1 - 2 * i.val) * b i)) *
      ∫ k, LocalCorrespondence.ev (fun h => G0 h * ((‖h.val.det‖ : ℝ) : ℂ) ^ (s - ρ))
        (diagonal (fun i => (D.ϖ ^ b i).val) * k.1.val) ∂D.dk 1) := fun s => rfl
  let S : Finset (Fin 1 → ℤ) := (Finset.Icc (-(A : ℤ)) A).image (fun a => fun _ => a)
  have hT : ∀ T : Finset (Fin 1 → ℤ),
      IsLaurentPolynomialInCpow x (fun s => ∑ b ∈ T, I (b 0) * ((x.q : ℂ) ^ ρ) ^ (b 0) * ((x.q : ℂ) ^ (-s)) ^ (b 0)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact isLaurentPolynomialInCpow_congr (IsLaurentPolynomialInCpow.const 0) (fun s => by simp)
    | insert b T hb ih =>
      exact isLaurentPolynomialInCpow_congr (IsLaurentPolynomialInCpow.add (laurent_monomial₂ _ (b 0)) ih) (fun s => by rw [Finset.sum_insert hb]; rfl)
  refine isLaurentPolynomialInCpow_congr (hT S) (fun s => ?_)
  rw [key s, tsum_eq_sum (s := S) ?_]
  · exact Finset.sum_congr rfl (fun b _ => (hterm s b).symm)
  · intro b hb
    rw [hterm s b]
    by_cases h0 : I (b 0) = 0
    · simp [h0]
    · exfalso; apply hb
      exact Finset.mem_image.2 ⟨b 0, hvan _ h0, funext fun i => by rw [Subsingleton.elim i 0]⟩
end ArtinGaloisProofs.LaurentFunctionalEquation
