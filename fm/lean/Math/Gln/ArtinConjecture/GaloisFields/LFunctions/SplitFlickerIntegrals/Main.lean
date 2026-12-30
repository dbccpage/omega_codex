import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitFlickerIntegrals.FiniteSums
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceFold
open SymplecticTransfer LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SupercuspidalFixedPlace
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem main (h2 : SplitWhittakerPointwiseFormula (F := F) (k := k)) : SplitFoldingIdentity (F := F) (k := k) := by
  intro G m r hm hr Q a εf rr hL hD hDy
  obtain ⟨c, hc⟩ := h2 G m r hm hr Q a εf rr hL hD hDy
  refine ⟨c, fun ω Φ hT σ₁ σ₂ ω₁ ω₂ _ _ _ _ _ _ W₁ hW₁ W₂ hW₂ => ?_⟩
  classical
  have hrn : r + 1 < m + 1 := by omega
  obtain ⟨⟨K, hK, hs⟩, hsb⟩ := lastRowFunction_support_and_schwartzBruhat (r := r + 1) hrn hT
  obtain ⟨t, w, hf⟩ := fold_ker (lastRowFunction (r := r + 1) Q (m + 1) Φ) (isLocallyConstant_lastRowFunction hrn hT)
    (fun g => (hsb g).1.continuous) hK hs W₁ (whittaker_right_invariant_nhds_one hW₁)
  obtain ⟨C, hC⟩ := fold_q Q (r + 1)
  obtain ⟨κ, κ0, hκ⟩ := flickerIntegral_eq Q r
  have hH : ∀ g : Q.x.G (r + 1), IsLocallyConstant (lastRowFunctionFourier Q (m + 1) Φ g) ∧ HasCompactSupport (lastRowFunctionFourier Q (m + 1) Φ g) :=
    fun g => isLocallyConstant_hat_and_hasCompactSupport Q.Dy (hsb g).1 (hsb g).2
  choose B₁ hB₁ using fun g => term₁ (φ := lastRowFunction (r := r + 1) Q (m + 1) Φ) (g := g) (hsb g).1 (hsb g).2 hW₁ hW₂ hκ
  choose B₂ hB₂ using fun g => term₂ (φ := lastRowFunctionFourier (r := r + 1) Q (m + 1) Φ) (g := g) (hH g).1 (hH g).2 hW₁ hW₂ hκ
  have hb : ∀ g ∈ t, B₁ g ≤ ∑ g ∈ t, (|B₁ g| + |B₂ g|) ∧ B₂ g ≤ ∑ g ∈ t, (|B₁ g| + |B₂ g|) := fun g hg => by
    have := Finset.single_le_sum (f := fun g => |B₁ g| + |B₂ g|) (fun i _ => by positivity) hg
    constructor <;> linarith [le_abs_self (B₁ g), le_abs_self (B₂ g), abs_nonneg (B₁ g), abs_nonneg (B₂ g)]
  refine ⟨t ×ˢ {1}, fun g => C * w g.1 / κ, ∑ g ∈ t, (|B₁ g| + |B₂ g|), fun g hg => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [Finset.mem_singleton.1 (Finset.mem_product.1 hg).2, Units.val_one]
    exact hsb g.1
  · have hg : ∀ g ∈ t, B₁ g < s.re := fun g hg => lt_of_le_of_lt (hb g hg).1 hs
    obtain ⟨kc, ki, ke⟩ := hf (lastRowFunction Q (m + 1) Φ) (fun _ _ h => h) (fun _ h => h) (fun g => (hsb g).1.continuous)
      (isLocallyConstant_lastRowFunction hrn hT) (p₁ Q) p₁_cont W₂ (isLocallyConstant_of_mem_whittakerModel hW₂).continuous s fun g h => (hB₁ g s (hg g h)).1
    have e : ∀ (a₁ a₂ : Q.x.G (r + 1)) (b : QL.Tri (r + 1) → Q.x.K),
        LocalCorrespondence.ev (fun c₁ : Q.x.G (r + 1) => Q.SplitPartialOrbitalIntegral (m + 1) (r + 1) Φ c₁.val a₂.val
          (fun i => if i.val + 1 = r + 1 then 1 else 0) * W₁ c₁ * W₂ a₂ *
          ((‖c₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ s) (Q.uT b * a₁.val) =
        ker (lastRowFunction Q (m + 1) Φ) (p₁ Q) W₁ W₂ s (uM b * a₁, a₂) := fun a₁ a₂ b => by
      rw [unipotentMatrix_eq_unipotentChart_val, ← Units.val_mul, LocalCorrespondence.LocalFunctionalEquation.ev_val, partialOrbital_eq_lastRowFunction hrn]
      have p : (fun i : Fin (r + 1) => if i.val + 1 = r + 1 then (1 : Q.y.K) else 0) ᵥ* (pG Q a₂).val = p₁ Q a₂ := by
        funext j
        rw [p₁, pv, row_last a₂ _ fun i => by simp [SymplecticTransfer.eA, Fin.ext_iff], row_last (pG Q a₂) _ fun i => by simp [Fin.ext_iff]]
        rw [val_embeddingPreimage_matrix_apply]
      rw [p]
      rfl
    rw [QS.SplitUnfoldedZetaIntegral]
    simp only [e]
    rw [hC _ kc ki, ke, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g h => ?_
    obtain ⟨-, e2⟩ := hB₁ g s (hg g h)
    simp only [Finset.sum_singleton, Units.val_one, det_one, norm_one, mul_one]
    rw [mul_assoc (C * w g / κ), show ((‖g.val.det‖ : ℝ) : ℂ) ^ s *
      Q.flickerIntegral (fun h => W₁ (h * g)) W₂ (Q.SplitPartialOrbitalIntegral (m + 1) (r + 1) Φ g.val 1) (2 * s) = _ from e2.symm]
    field_simp
  · have hg : ∀ g ∈ t, s.re < -B₂ g := fun g hg => by linarith [(hb g hg).2]
    have hW' : Continuous fun a : Q.x.G (r + 1) => (((nn a)⁻¹ : ℝ) : ℂ) * W₂ a :=
      (Complex.continuous_ofReal.comp (nn_cont.inv₀ fun a => (nn_pos a).ne')).mul (isLocallyConstant_of_mem_whittakerModel hW₂).continuous
    obtain ⟨kc, ki, ke⟩ := hf (lastRowFunctionFourier Q (m + 1) Φ) (fun g g' h => by rw [lastRowFunctionFourier, h, lastRowFunctionFourier])
      (fun g h => by funext b; simp [lastRowFunctionFourier, h, LocalCorrespondence.hat]) (fun g => (hH g).1.continuous)
      ((isLocallyConstant_lastRowFunction hrn hT).comp (LocalCorrespondence.hat Q.Dy)) (p₂ Q) p₂_cont _ hW' s fun g h => (hB₂ g s (hg g h)).1
    have e : ∀ (a₁ a₂ : Q.x.G (r + 1)),
        LocalCorrespondence.ev (fun g₁ : Q.x.G (m + 1) => LocalCorrespondence.ev (fun g₂ : Q.x.G (m + 1) => Q.SplitWhittakerOfTestFunction Φ g₁ g₂)
            (blockShiftPermMatrix (m + 1) (r + 1) * upperLeftBlockEmbed (m + 1) a₂.val)) (blockShiftPermMatrix (m + 1) (r + 1) * upperLeftBlockEmbed (m + 1) a₁.val) *
          W₁ a₁ * W₂ a₂ * ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (s + (((m + 1 : ℕ) : ℂ) - ((r + 1 : ℕ) : ℂ) - 1) / 2) =
        Q.splitProportionalityFactor c ω₁ ω₂ s * ∫ b, ker (lastRowFunctionFourier Q (m + 1) Φ) (p₂ Q) W₁ (fun a => (((nn a)⁻¹ : ℝ) : ℂ) * W₂ a) s
          (uM b * a₁, a₂) ∂Measure.pi fun _ : QL.Tri (r + 1) => Q.splitQuotientMeasure := fun a₁ a₂ => by
      have P0 : ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos (nn_pos a₁) (nn_pos a₂)).ne'
      have hc' := hc ω ω₁ ω₂ Φ hT a₁ a₂ s
      rw [Complex.cpow_add _ _ P0]
      have hi : ∀ b : QL.Tri (r + 1) → Q.x.K,
          ker (lastRowFunctionFourier Q (m + 1) Φ) (p₂ Q) W₁ (fun a => (((nn a)⁻¹ : ℝ) : ℂ) * W₂ a) s (uM b * a₁, a₂) =
          (W₁ a₁ * W₂ a₂ * ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ s) *
            (LocalCorrespondence.hat Q.Dy (Q.SplitPartialOrbitalIntegral (m + 1) (r + 1) Φ (Q.uT b * a₁.val) a₂.val) (firstBasisVector (r + 1)) * conj (Q.splitUnipotentCharacter b)) :=
        fun b => by
          rw [unipotentMatrix_eq_unipotentChart_val, ← Units.val_mul, hat_partialOrbital_eq_lastRowFunctionFourier hrn, genericChar_eq_char_superdiagonalSum, ← inv_addChar_apply_eq_conj]
          simp only [ker, whittaker_unitriangular_mul₂ hW₁ (uniT_uM b), nn_mul, show nn (uM b) = 1 by rw [nn, unipotentChart_val₂, det_one_add_strictUpper₂, norm_one], one_mul]
          rw [p₂]
          simp only [nn]
          ring
      simp only [hi]
      rw [integral_const_mul, mul_left_comm (Q.splitProportionalityFactor c ω₁ ω₂ s), ← hc']
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    rw [QS.SplitDualZetaIntegral₂]
    simp only [e, unipotentQuotientIntegral_const_mul_eq]
    rw [hC _ kc ki, ke, Finset.sum_product, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun g h => ?_)
    obtain ⟨-, e2⟩ := hB₂ g s (hg g h)
    simp only [Finset.sum_singleton, Units.val_one, det_one, norm_one, mul_one]
    rw [mul_assoc (C * w g / κ), show ((‖g.val.det‖ : ℝ) : ℂ) ^ s *
      Q.dualFlickerIntegral (fun h => W₁ (h * g)) W₂ (Q.SplitPartialOrbitalIntegral (m + 1) (r + 1) Φ g.val 1) (1 - 2 * s) = _ from e2.symm]
    field_simp

end ArtinGaloisProofs.SplitPlaceFold

theorem ArtinGalois.EllipticWhittakerLocal.xS3fold_holds : ArtinGalois.EllipticWhittakerLocal.SplitFoldingOfPointwise := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitFoldingOfPointwise
  intro F k _ _ _ _ _ h
  exact ArtinGaloisProofs.SplitPlaceFold.main h
