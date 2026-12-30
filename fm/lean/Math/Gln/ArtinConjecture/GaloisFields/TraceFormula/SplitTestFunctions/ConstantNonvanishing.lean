import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalPieces
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.SphericalIndicator
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.UnitriangularIntegral
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitMeasureConstant
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitUnramifiedVector

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem norm_two_mul_dv_ne_zero : ‖(2 : Q.x.K) * Q.dv‖ ≠ 0 := by
  rw [norm_ne_zero_iff, QS.dv, show (2 : Q.x.K) = algebraMap k Q.x.K 2 by rw [map_ofNat], ← map_mul]
  exact (map_ne_zero _).2 (mul_ne_zero two_ne_zero G.δne)

theorem ball_cpt (c : Q.x.K) (hc : c ≠ 0) : IsCompact {a : Q.x.K | ‖a‖ ≤ ‖c‖} := by
  have h := (SymplecticTransfer.isCompact_int (v := Q.x.v)).image (continuous_const_mul c)
  convert h using 1
  ext a
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro ha
    exact ⟨a / c, by rw [norm_div, div_le_one (norm_pos_iff.2 hc)]; exact ha, mul_div_cancel₀ a hc⟩
  · rintro ⟨b, hb, rfl⟩
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hb

theorem auxiliary_property_holds₂ : SigmaFinite Q.splitQuotientMeasure := by
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have : BorelSpace Q.x.K := ⟨rfl⟩
  rw [QS.splitQuotientMeasure]
  have := Measure.IsAddHaarMeasure.smul Q.D.dx
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ((norm_nonneg _).lt_of_ne' (norm_two_mul_dv_ne_zero Q)) (-(1 / 2 : ℝ)))).ne'
    ENNReal.ofReal_ne_top
  infer_instance

theorem qmeas_ball_ne_zero_and_ne_top (c : Q.x.K) (hc : c ≠ 0) :
    Q.splitQuotientMeasure {a | ‖a‖ ≤ ‖c‖} ≠ 0 ∧ Q.splitQuotientMeasure {a | ‖a‖ ≤ ‖c‖} ≠ ⊤ := by
  have hh : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have hb : BorelSpace Q.x.K := ⟨rfl⟩
  have s0 : ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ((norm_nonneg _).lt_of_ne' (norm_two_mul_dv_ne_zero Q)) _)).ne'
  rw [QS.splitQuotientMeasure, Measure.smul_apply, smul_eq_mul]
  refine ⟨mul_ne_zero s0 ?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ball_cpt Q c hc).measure_lt_top.ne⟩
  refine (lt_of_lt_of_le ((Metric.isOpen_ball (x := (0 : Q.x.K)) (ε := ‖c‖)).measure_pos Q.D.dx
    ⟨0, Metric.mem_ball_self (norm_pos_iff.2 hc)⟩) (measure_mono fun a ha => ?_)).ne'
  rw [Metric.mem_ball, dist_zero_right] at ha
  exact ha.le

def bx {n : ℕ} (d : Fin n → Q.x.K) : Set (QL.Tri n → Q.x.K) :=
  Set.pi Set.univ fun p => {a | ‖a‖ ≤ ‖d p.1.1 / d p.1.2‖}

theorem mem_box_iff_norm_conj_entry_le_one {n : ℕ} (d : Fin n → Q.x.K) (hd : ∀ i, d i ≠ 0) (b : QL.Tri n → Q.x.K) :
    b ∈ bx Q d ↔ ∀ p, ‖(d p.1.1)⁻¹ * b p * d p.1.2‖ ≤ 1 := by
  simp only [bx, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  refine forall_congr' fun p => ?_
  rw [norm_mul, norm_mul, norm_inv, norm_div, le_div_iff₀ (norm_pos_iff.2 (hd _)), mul_assoc,
    inv_mul_le_one₀ (norm_pos_iff.2 (hd _))]

theorem conj_integralUnitMatrix {n : ℕ} (t : Q.x.G n) (d : Fin n → Q.x.K) (hd : ∀ i, d i ≠ 0) (ht : t.val = diagonal d)
    (b : QL.Tri n → Q.x.K) :
    IsIntegralUnitMatrix₂ (x := Q.x) ((t⁻¹ : Q.x.G n).val * Q.uT b * t.val) ↔ b ∈ bx Q d := by
  have ti : (t⁻¹ : Q.x.G n).val = diagonal fun i => (d i)⁻¹ := by
    rw [Matrix.coe_units_inv]
    refine inv_eq_right_inv ?_
    rw [ht, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd i)
  have en : ∀ i j, ((t⁻¹ : Q.x.G n).val * Q.uT b * t.val) i j = (d i)⁻¹ * Q.uT b i j * d j := by
    intro i j
    rw [ti, ht, mul_diagonal, diagonal_mul]
  rw [mem_box_iff_norm_conj_entry_le_one Q d hd]
  refine ⟨fun h p => ?_, fun h => ⟨fun i j => ?_, ?_⟩⟩
  · have := h.1 p.1.1 p.1.2
    rw [en, QS.uT, of_apply, if_neg (ne_of_lt p.2), dif_pos p.2] at this
    exact this
  · rw [en, QS.uT, of_apply]
    split_ifs with e e'
    · subst e
      simp [hd i]
    · exact h ⟨(i, j), e'⟩
    · simp
  · rw [det_mul, det_mul, show (Q.uT b).det = 1 from det_unitriangularMatrix b, mul_one, ← det_mul, Units.inv_mul, det_one, norm_one]

theorem unit_eq {n : ℕ} (hn : n ≠ 0) (t : Q.x.G n) (d : Fin n → Q.x.K) (hd : ∀ i, d i ≠ 0)
    (ht : t.val = diagonal d) (b : QL.Tri n → Q.x.K) :
    ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator Q t (Q.uT b)⁻¹ = if b ∈ bx Q d then 1 else 0 := by
  set M := (t⁻¹ : Q.x.G n).val * Q.uT b * t.val with hM
  have du : IsUnit t.val.det := (Matrix.isUnit_iff_isUnit_det _).1 t.isUnit
  have md : M.det = 1 := by
    rw [hM, det_mul, det_mul, show (Q.uT b).det = 1 from det_unitriangularMatrix b, mul_one, ← det_mul, Units.inv_mul, det_one]
  have mi : (t⁻¹ : Q.x.G n).val * (Q.uT b)⁻¹ * t.val = M⁻¹ := by
    rw [hM, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.coe_units_inv, nonsing_inv_nonsing_inv _ du,
      Matrix.mul_assoc]
  rw [ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator, mi]
  by_cases hb : b ∈ bx Q d
  · rw [if_pos hb, if_pos]
    refine ⟨1, ?_⟩
    rw [Units.val_one, inv_one, one_smul]
    exact ((conj_integralUnitMatrix Q t d hd ht b).2 hb).inv
  · rw [if_neg hb, if_neg]
    rintro ⟨z, hz⟩
    apply hb
    refine (conj_integralUnitMatrix Q t d hd ht b).1 ?_
    rw [← hM]
    have h2 := hz.2
    rw [det_smul, norm_mul, norm_pow, det_nonsing_inv, md, Ring.inverse_one, norm_one, mul_one, norm_inv,
      Fintype.card_fin, pow_eq_one_iff_of_nonneg (inv_nonneg.2 (norm_nonneg _)) hn, inv_eq_one] at h2
    have k : IsIntegralUnitMatrix₂ (x := Q.x) ((z : Q.x.K)⁻¹ • M⁻¹) := hz
    have k' := k.inv
    rw [← smul_inv z (by rw [md]; exact isUnit_one), nonsing_inv_nonsing_inv] at k'
    · refine ⟨fun i j => ?_, by rw [md, norm_one]⟩
      have := k'.1 i j
      rwa [Matrix.smul_apply, smul_eq_mul, norm_mul, h2, one_mul] at this
    · rw [det_smul]
      exact (z.isUnit.pow _).mul (by rw [md]; exact isUnit_one)

theorem psi_one {m : ℕ} (t : Q.x.G (m + 1)) (d : Fin (m + 1) → Q.x.K) (hd : ∀ i, d i ≠ 0)
    (ht : t.val = diagonal d) (hC : ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.Cond Q t) (b : QL.Tri (m + 1) → Q.x.K) (hb : b ∈ bx Q d) :
    Q.splitUnipotentCharacter b = 1 := by
  have hs : ∀ (s : Finset (QL.Tri (m + 1))) (g : QL.Tri (m + 1) → Q.x.K),
      (∀ p, Q.D.ψ (g p) = 1) → Q.D.ψ (∑ p ∈ s, g p) = 1 := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih => rw [Finset.sum_insert hp, AddChar.map_add_eq_mul, hg p, ih, one_mul]
  rw [QS.splitUnipotentCharacter, hs _ _ fun p => ?_, Circle.coe_one]
  split_ifs with hp
  · have h := (hC p.1.1 p.1.2 hp.symm).1 ((d p.1.1)⁻¹ * b p * d p.1.2) ((mem_box_iff_norm_conj_entry_le_one Q d hd b).1 hb p)
    rw [ht, diagonal_apply_eq, diagonal_apply_eq] at h
    rw [← h]
    congr 1
    field_simp [hd]
  · exact AddChar.map_zero_eq_one _

end ArtinGaloisProofs.SplitMeasureConstant

open ArtinGaloisProofs.SplitMeasureConstant ArtinGalois.EllipticWhittakerLocal in
theorem ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.kappaNe_holds : ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.KappaNe := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.KappaNe
  intro m F k _ _ _ _ _ G Q t hdiag hC
  obtain ⟨d, ht⟩ : ∃ d, t.val = diagonal d := ⟨_, (Matrix.IsDiag.diagonal_diag hdiag).symm⟩
  have hd : ∀ i, d i ≠ 0 := by
    have h := (Matrix.isUnit_iff_isUnit_det _).1 t.isUnit
    rw [ht, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at h
    exact fun i => h i (Finset.mem_univ i)
  have f : ∀ b : QL.Tri (m + 1) → Q.x.K,
      ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator Q t (((1 : Q.x.G (m + 1)).val)⁻¹ * (Q.uT b)⁻¹ * (1 : Q.x.G (m + 1)).val) * conj (Q.splitUnipotentCharacter b) =
        (bx Q d).indicator (fun _ => (1 : ℂ)) b := by
    intro b
    rw [Units.val_one, inv_one, one_mul, mul_one, unit_eq Q (Nat.succ_ne_zero m) t d hd ht b, Set.indicator_apply]
    split_ifs with hb
    · rw [psi_one Q t d hd ht hC b hb, map_one, one_mul]
    · rw [zero_mul]
  have := auxiliary_property_holds₂ Q
  have hm : MeasurableSet (bx Q d) :=
    MeasurableSet.univ_pi fun p => ArtinGaloisProofs.SplitUnramifiedVector.measurableSet_norm_le _
  simp only [QS.SplitWhittakerOfTestFunction, f]
  rw [integral_indicator_const _ hm, measureReal_def, bx, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [Complex.real_smul, mul_one, ne_eq, Complex.ofReal_eq_zero]
  exact Finset.prod_ne_zero_iff.2 fun p _ =>
    ENNReal.toReal_ne_zero.2 (qmeas_ball_ne_zero_and_ne_top Q _ (div_ne_zero (hd _) (hd _)))
