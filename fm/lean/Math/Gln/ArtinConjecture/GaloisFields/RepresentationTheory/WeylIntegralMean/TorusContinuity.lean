import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.TracePolynomialLimits
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.AW ArtinGalois.AutomorphicAnalyticInputs

theorem diag_unitary {N : ℕ} (d : Fin N → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    diagonal d ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  have : (fun i => d i * (star d) i) = fun _ => (1 : ℂ) := by
    funext i
    rw [Pi.star_apply, ← starRingEnd_apply, mul_conj, normSq_eq_norm_sq, hd i]; simp
  rw [this, diagonal_one]

theorem prod_snocInvProd_exp_eq_one {n : ℕ} (θ : Fin (2 * n) → ℝ) : ∏ j, ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) j = 1 := by
  rw [Fin.prod_univ_castSucc]
  simp only [ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd, Fin.snoc_castSucc, Fin.snoc_last]
  exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => torusExp_ne_zero θ i)

theorem diagonal_snocInvProd_mem_specialUnitary {n : ℕ} {sp : Prop} (hsp : sp) (θ : Fin (2 * n) → ℝ) :
    ∃ hU : diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) ∈ OddUnitaryGroup n, (⟨_, hU⟩ : OddUnitaryGroup n) ∈ grp n sp := by
  refine ⟨diag_unitary _ (norm_snocInvProd_torusExp θ), ?_⟩
  show (if sp then _ else _)
  rw [if_pos hsp]
  show (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))).det = 1
  rw [det_diagonal, prod_snocInvProd_exp_eq_one]

theorem val_mk_diagonal_snocInvProd {n : ℕ} {sp : Prop} (hsp : sp) (θ : Fin (2 * n) → ℝ) :
    (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))).val.val = diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) := by
  unfold ArtinGalois.PW.mkG
  rw [dif_pos (diagonal_snocInvProd_mem_specialUnitary hsp θ)]

theorem continuous_mk_diagonal_snocInvProd {n : ℕ} {sp : Prop} (hsp : sp) :
    Continuous fun θ : Fin (2 * n) → ℝ => ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))) := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
  have : (fun θ : Fin (2 * n) → ℝ => ((ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))).val.val)) =
      fun θ => diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) := funext (val_mk_diagonal_snocInvProd hsp)
  exact (this ▸ (continuous_snocInvProd_torusExp n).matrix_diagonal :)

theorem continuous_normSq_alternant_snocInvProd (n : ℕ) : Continuous fun θ : Fin (2 * n) → ℝ =>
    (((‖weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ^ 2 : ℝ)) : ℂ) := by
  have : Continuous fun θ : Fin (2 * n) → ℝ => weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) := by
    simp only [alternantA_eq_alt_add_rho]
    exact continuous_iff_continuousAt.2 fun θ => (alt_contAt _ (snocInvProd_torusExp_ne_zero θ)).comp
      (f := fun θ : Fin (2 * n) → ℝ => ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) (continuous_snocInvProd_torusExp n).continuousAt
  exact continuous_ofReal.comp ((continuous_norm.comp this).pow 2)

theorem norm_normSq_alternant_snocInvProd_le {n : ℕ} (θ : Fin (2 * n) → ℝ) :
    ‖(((‖weylNumeratorGL (0 : Fin (2 * n + 1) → ℤ) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))‖ ^ 2 : ℝ)) : ℂ)‖ ≤ ((2 * n + 1).factorial : ℝ) ^ 2 := by
  simp only [norm_real, Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_alternantA_zero_le_factorial _ (norm_snocInvProd_torusExp θ)) 2

theorem eq_of_close (a b : ℂ) (K : ℝ) (hK : 0 ≤ K) (h : ∀ ε > (0 : ℝ), ‖a - b‖ ≤ ε * K) : a = b := by
  by_contra hne
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have := h (‖a - b‖ / (2 * (K + 1))) (by positivity)
  have h2 : ‖a - b‖ / (2 * (K + 1)) * K < ‖a - b‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

theorem weyl_ext {n n' : ℕ} {sp : Prop} (μ : Measure (grp n sp)) [IsProbabilityMeasure μ] (c : ℂ)
    (φ : (Fin n' → ℝ) → grp n sp) (hφ : Continuous φ) (w : (Fin n' → ℝ) → ℂ) (hw : Continuous w) (W : ℝ)
    (hW : ∀ θ, ‖w θ‖ ≤ W)
    (hP : ∀ P ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp, ∫ g, P g ∂μ = c * ∫ θ, P (φ θ) * w θ ∂nu n')
    (F : grp n sp → ℂ) (hFc : Continuous F) (hFa : Appr F) (M : ℝ) (hM : ∀ g, ‖F g‖ ≤ M) :
    ∫ g, F g ∂μ = c * ∫ θ, F (φ θ) * w θ ∂nu n' := by
  have : BorelSpace (grp n sp) := ⟨rfl⟩
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0)
  refine eq_of_close _ _ (1 + ‖c‖ * W) (by positivity) fun ε hε => ?_
  obtain ⟨P, hPm, hPF⟩ := hFa ε hε
  obtain ⟨hPc, C, hC⟩ := continuous_bounded_of_mem_tracePolynomials P hPm
  have iF : Integrable F μ := Integrable.of_bound hFc.aestronglyMeasurable M (Eventually.of_forall hM)
  have iP : Integrable P μ := Integrable.of_bound hPc.aestronglyMeasurable C (Eventually.of_forall hC)
  have iFw : Integrable (fun θ => F (φ θ) * w θ) (nu n') :=
    integrable_nu _ ((hFc.comp hφ).mul hw) (M * W) fun θ => by
      rw [norm_mul]; exact mul_le_mul (hM _) (hW θ) (norm_nonneg _) ((norm_nonneg _).trans (hM 1))
  have iPw : Integrable (fun θ => P (φ θ) * w θ) (nu n') :=
    integrable_nu _ ((hPc.comp hφ).mul hw) (C * W) fun θ => by
      rw [norm_mul]; exact mul_le_mul (hC _) (hW θ) (norm_nonneg _) ((norm_nonneg _).trans (hC 1))
  have e1 : ‖∫ g, F g ∂μ - ∫ g, P g ∂μ‖ ≤ ε := by
    rw [← integral_sub iF iP]
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := ε) (Eventually.of_forall hPF)
    simpa using this
  have e2 : ‖∫ θ, F (φ θ) * w θ ∂nu n' - ∫ θ, P (φ θ) * w θ ∂nu n'‖ ≤ ε * W := by
    rw [← integral_sub iFw iPw]
    have := norm_integral_le_of_norm_le_const (μ := nu n') (C := ε * W)
      (f := fun θ => F (φ θ) * w θ - P (φ θ) * w θ) (Eventually.of_forall fun θ => by
        rw [← sub_mul, norm_mul]; exact mul_le_mul (hPF _) (hW θ) (norm_nonneg _) hε.le)
    simpa using this
  rw [hP P hPm] at e1
  calc ‖∫ g, F g ∂μ - c * ∫ θ, F (φ θ) * w θ ∂nu n'‖ =
      ‖(∫ g, F g ∂μ - c * ∫ θ, P (φ θ) * w θ ∂nu n') -
        c * (∫ θ, F (φ θ) * w θ ∂nu n' - ∫ θ, P (φ θ) * w θ ∂nu n')‖ := by congr 1; ring
    _ ≤ ε + ‖c‖ * (ε * W) := by
        refine (norm_sub_le _ _).trans (add_le_add e1 ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left e2 (norm_nonneg _)
    _ = ε * (1 + ‖c‖ * W) := by ring

theorem norm_tSp {n : ℕ} (θ : Fin n → ℝ) (a : Fin (2 * n + 1)) : ‖ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ) a‖ = 1 := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.tSp
  split_ifs <;> simp [norm_torusExp]

theorem tSp_pair {n : ℕ} (θ : Fin n → ℝ) (a b : Fin (2 * n + 1)) (h : a.val + b.val = 2 * n + 1) :
    ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ) a * ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ) b = 1 := by
  have ha := a.isLt; have hb := b.isLt
  unfold ArtinGalois.BaseChangeLemmaOfInputs.tSp
  by_cases ha0 : a.val = 0
  · omega
  by_cases hb0 : b.val = 0
  · omega
  rw [dif_neg ha0, dif_neg hb0]
  by_cases han : a.val ≤ n
  · have hbn : ¬ b.val ≤ n := by omega
    rw [dif_pos han, dif_neg hbn]
    have : (⟨2 * n - b.val, by omega⟩ : Fin n) = ⟨a.val - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [this, mul_inv_cancel₀ (torusExp_ne_zero θ _)]
  · have hbn : b.val ≤ n := by omega
    rw [dif_neg han, dif_pos hbn]
    have : (⟨2 * n - a.val, by omega⟩ : Fin n) = ⟨b.val - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [this, inv_mul_cancel₀ (torusExp_ne_zero θ _)]

theorem diagonal_symplecticTorus_mem_group {n : ℕ} {sp : Prop} (hsp : ¬ sp) (θ : Fin n → ℝ) :
    ∃ hU : diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)) ∈ OddUnitaryGroup n, (⟨_, hU⟩ : OddUnitaryGroup n) ∈ grp n sp := by
  refine ⟨diag_unitary _ (norm_tSp θ), ?_⟩
  show (if sp then _ else _)
  rw [if_neg hsp]
  refine ⟨?_, ?_⟩
  · show (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)))ᵀ * DegenerateAlternatingMatrix n * diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)) = DegenerateAlternatingMatrix n
    rw [diagonal_transpose]
    ext i j
    rw [mul_diagonal, diagonal_mul]
    unfold DegenerateAlternatingMatrix
    simp only [of_apply]
    split_ifs with h1 h2
    · rw [mul_one, tSp_pair θ i j h1]
    · rw [mul_assoc, mul_comm (-1 : ℂ), ← mul_assoc, tSp_pair θ i j h1, one_mul]
    · simp
  · show diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)) *ᵥ Pi.single 0 1 = Pi.single 0 1
    funext i
    rw [mulVec_diagonal]
    by_cases hi : i = 0
    · subst hi; simp [ArtinGalois.BaseChangeLemmaOfInputs.tSp]
    · simp [Pi.single_apply, hi]

theorem val_mk_diagonal_symplecticTorus {n : ℕ} {sp : Prop} (hsp : ¬ sp) (θ : Fin n → ℝ) :
    (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)))).val.val = diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)) := by
  unfold ArtinGalois.PW.mkG
  rw [dif_pos (diagonal_symplecticTorus_mem_group hsp θ)]

theorem cont_tSp (n : ℕ) : Continuous fun θ : Fin n → ℝ => ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ) := by
  refine continuous_pi fun a => ?_
  unfold ArtinGalois.BaseChangeLemmaOfInputs.tSp
  split_ifs
  · exact continuous_const
  · exact (continuous_apply _).comp continuous_torusExp
  · exact ((continuous_apply _).comp continuous_torusExp).inv₀ fun θ => torusExp_ne_zero θ _

theorem continuous_mk_diagonal_symplecticTorus {n : ℕ} {sp : Prop} (hsp : ¬ sp) :
    Continuous fun θ : Fin n → ℝ => ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ))) := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
  have : (fun θ : Fin n → ℝ => ((ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)))).val.val)) =
      fun θ => diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)) := funext (val_mk_diagonal_symplecticTorus hsp)
  exact (this ▸ (cont_tSp n).matrix_diagonal :)

end ArtinGaloisProofs.MatchedMeanOne
