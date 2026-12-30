import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslatedNorms.AgreementOnSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslationPolynomialStatement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem norm_natCast_le_one_ultrametric (k : ℕ) : ‖(k : Cp)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one.1 inferInstance) k

theorem shiftedGaussAbs_shift {a b : lieVarIndex S → closedGaussVariableField S} (h : shiftedGaussAbs S a = shiftedGaussAbs S b)
    (c : lieVarIndex S → closedGaussVariableField S) : shiftedGaussAbs S (a + c) = shiftedGaussAbs S (b + c) := by
  ext x
  rw [← shiftedGaussAbs_tau, ← shiftedGaussAbs_tau, h]

theorem shiftedGaussAbs_fix (ρ1 : ℝ)
    (hag : ∀ dz : lieVarIndex S → closedGaussVariableField S, (∀ x, ‖((dz x : closedGaussVariableField S) : Cp)‖ ≤ ρ1) →
      ∀ e ∈ lieBaseSubfield S, shiftedGaussAbs S dz e = shiftedGaussAbs S 0 e)
    (dz : lieVarIndex S → closedGaussVariableField S) (hdz : ∀ x, ‖((dz x : closedGaussVariableField S) : Cp)‖ ≤ ρ1) :
    shiftedGaussAbs S ((Module.finrank (lieBaseSubfield S) (lieFunctionField S)).factorial • dz) = shiftedGaussAbs S 0 := by
  classical
  have := finiteDimensional_lieFunctionField S
  set n := Module.finrank (lieBaseSubfield S) (lieFunctionField S)
  have hsm : ∀ k : ℕ, ∀ x, ‖(((k • dz) x : closedGaussVariableField S) : Cp)‖ ≤ ρ1 := by
    intro k x
    rw [Pi.smul_apply, nsmul_eq_mul, Subfield.coe_mul, norm_mul]
    calc ‖((k : closedGaussVariableField S) : Cp)‖ * ‖((dz x : closedGaussVariableField S) : Cp)‖
        ≤ 1 * ‖((dz x : closedGaussVariableField S) : Cp)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have := norm_natCast_le_one_ultrametric (Cp := Cp) k
          simpa using this
      _ ≤ ρ1 := by rw [one_mul]; exact hdz x
  set w : Fin (n + 1) → AbsoluteValue (lieFunctionField S) ℝ := fun k => shiftedGaussAbs S ((k : ℕ) • dz)
  have hyp : agreeingAbsoluteValuesHyp (lieBaseSubfield S) w := by
    refine ⟨fun i => isUltrametricAbsoluteValue_shiftedGaussAbs S _, fun i j c hc => ?_, fun i a b ha hab => ?_⟩
    · simp only [w]
      rw [hag _ (hsm i) c hc, hag _ (hsm j) c hc]
    · obtain ⟨c0, hc0, h1, h2⟩ := exists_mem_C_norm_btwn S ha hab
      refine ⟨lieFieldConst S ⟨c0, C_le_C1 S hc0⟩, lieFieldConst_mem S _, ?_, ?_⟩
      · simp only [w]; rw [shiftedGaussAbs_lieFieldConst]; exact h1
      · simp only [w]; rw [shiftedGaussAbs_lieFieldConst]; exact h2
  have hninj : ¬ Function.Injective w := by
    intro hinj
    have := card_agreeingAbsoluteValues_le_finrank hyp hinj
    omega
  obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin (n + 1), w i = w j ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    exact hninj fun i j h => hc i j h
  have hper : ∀ i j : Fin (n + 1), w i = w j → (i : ℕ) < j →
      shiftedGaussAbs S (((j : ℕ) - i) • dz) = shiftedGaussAbs S 0 := by
    intro i j h hlt
    have e : ((j : ℕ) • dz) = ((j : ℕ) - i) • dz + (i : ℕ) • dz := by
      rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
    have h1 := shiftedGaussAbs_shift S h.symm (-((i : ℕ) • dz))
    rw [e, add_neg_cancel_right, add_neg_cancel] at h1
    exact h1
  obtain ⟨k, hk1, hkn, hk⟩ : ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ shiftedGaussAbs S (k • dz) = shiftedGaussAbs S 0 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨(j : ℕ) - i, by omega, by have := j.isLt; omega, hper i j hij hlt⟩
    · exact ⟨(i : ℕ) - j, by omega, by have := i.isLt; omega, hper j i hij.symm hlt⟩
  have hmul : ∀ m : ℕ, shiftedGaussAbs S ((m * k) • dz) = shiftedGaussAbs S 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : ((m + 1) * k) • dz = (m * k) • dz + k • dz := by
        rw [← add_nsmul]; congr 1; ring
      rw [e]
      have := shiftedGaussAbs_shift S ih (k • dz)
      rw [this, zero_add, hk]
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hk1 hkn
  rw [hm, mul_comm]
  exact hmul m

theorem shiftedGaussAbs_eq : ∃ ρ > 0, ∀ dz : lieVarIndex S → closedGaussVariableField S,
    (∀ x, ‖((dz x : closedGaussVariableField S) : Cp)‖ ≤ ρ) → shiftedGaussAbs S dz = shiftedGaussAbs S 0 := by
  obtain ⟨ρ1, hρ1, hag⟩ := shiftedGaussAbs_eq_on_lieBaseSubfield S
  set n := Module.finrank (lieBaseSubfield S) (lieFunctionField S)
  have hf0 : ((n.factorial : ℕ) : Cp) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hfpos : 0 < ‖((n.factorial : ℕ) : Cp)‖ := norm_pos_iff.2 hf0
  refine ⟨‖((n.factorial : ℕ) : Cp)‖ * ρ1, mul_pos hfpos hρ1, fun dz hdz => ?_⟩
  have hf0' : ((n.factorial : ℕ) : closedGaussVariableField S) ≠ 0 := by
    intro h; apply hf0; have := congrArg Subtype.val h; simpa using this
  set dz0 : lieVarIndex S → closedGaussVariableField S := fun x => ((n.factorial : ℕ) : closedGaussVariableField S)⁻¹ * dz x
  have hdz0 : ∀ x, ‖((dz0 x : closedGaussVariableField S) : Cp)‖ ≤ ρ1 := by
    intro x
    simp only [dz0, Subfield.coe_mul, Subfield.coe_inv, norm_mul, norm_inv]
    have : ((((n.factorial : ℕ) : closedGaussVariableField S)) : Cp) = ((n.factorial : ℕ) : Cp) := by simp
    rw [this, inv_mul_le_iff₀ hfpos]
    exact hdz x
  have hfix := shiftedGaussAbs_fix S ρ1 hag dz0 hdz0
  have e : (n.factorial • dz0) = dz := by
    funext x
    simp only [dz0, Pi.smul_apply, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hf0', one_mul]
  rw [← e]
  exact hfix

theorem polydiscPolyGauss_eq : ∃ ρ > 0, ∀ dz : lieVarIndex S → closedGaussVariableField S,
    (∀ x, ‖((dz x : closedGaussVariableField S) : Cp)‖ ≤ ρ) → ∀ P : liePolyRing S,
      polydiscPolyGauss S (polydiscEval S dz P) = polydiscPolyGauss S (polydiscEval S 0 P) := by
  obtain ⟨ρ, hρ, h⟩ := shiftedGaussAbs_eq S
  refine ⟨ρ, hρ, fun dz hdz P => ?_⟩
  rw [← shiftedGaussAbs_alg, ← shiftedGaussAbs_alg, h dz hdz]

theorem eval_map_eq_polydiscEval (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp)
    (hδ : ∀ j, δ j ∈ closedGaussVariableField S) (hδ' : ∀ l, δ' l ∈ closedGaussVariableField S)
    (P' : liePolyRing S) :
    AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PolynomialTranslation.translatedLieEval S δ δ' (MvPolynomial.map (closedGaussVariableField S).subtype P') =
      ((polydiscEval S (Sum.elim (fun j => ⟨δ j, hδ j⟩) (fun l => ⟨δ' l, hδ' l⟩)) P' :
        polydiscPolyRing S) : MvPowerSeries (Fin S.g) Cp) := by
  have h : ((AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PolynomialTranslation.translatedLieEval S δ δ').toRingHom.comp
      (MvPolynomial.map (closedGaussVariableField S).subtype)) =
      (MvPolynomial.coeToMvPowerSeries.ringHom).comp
        (polydiscEval S (Sum.elim (fun j => ⟨δ j, hδ j⟩) (fun l => ⟨δ' l, hδ' l⟩))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PolynomialTranslation.translatedLieEval, polydiscEval_C₂, MvPowerSeries.algebraMap_apply,
        MvPolynomial.coe_C]
    · intro x
      simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, polydiscEval_X]
      rcases x with j | l
      · simp [AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PolynomialTranslation.translatedLieEval, lieVarImage, MvPolynomial.coe_C, MvPolynomial.coe_X,
          MvPolynomial.coe_add, MvPolynomial.coe_mul]
      · simp [AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PolynomialTranslation.translatedLieEval, lieVarImage, MvPolynomial.coe_C, MvPolynomial.coe_X,
          MvPolynomial.coe_add]
  exact congrArg (fun F => F P') h

end

theorem polynomialTranslationInvariance_holds : AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PolynomialTranslation.polynomialTranslationInvariance := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S _
  obtain ⟨ρ, hρ, h⟩ := polydiscPolyGauss_eq S
  refine ⟨ρ, hρ, fun δ δ' hδ hδ' hδn hδ'n P hP => ?_⟩
  classical
  set P' : liePolyRing S := ∑ n ∈ P.support, MvPolynomial.monomial n ⟨P.coeff n, hP n⟩
  have hPP : MvPolynomial.map (closedGaussVariableField S).subtype P' = P := by
    ext n
    simp only [P', MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [map_sum]
    simp only [apply_ite, map_zero, Subfield.coe_subtype]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · exact (MvPolynomial.notMem_support_iff.1 hn).symm
  have h0 : (0 : Cp) ∈ closedGaussVariableField S := zero_mem _
  have hz : (Sum.elim (fun j : Fin (S.d + 1) => (⟨(0 : Fin (S.d + 1) → Cp) j, h0⟩ : closedGaussVariableField S))
      (fun l : Fin S.e => (⟨(0 : Fin S.e → Cp) l, h0⟩ : closedGaussVariableField S))) = 0 := by
    funext x; rcases x with j | l <;> rfl
  rw [← hPP, eval_map_eq_polydiscEval S δ δ' hδ hδ' P', eval_map_eq_polydiscEval S 0 0 (fun _ => h0) (fun _ => h0) P', hz]
  have := h (Sum.elim (fun j => ⟨δ j, hδ j⟩) (fun l => ⟨δ' l, hδ' l⟩)) (fun x => by
    rcases x with j | l
    · exact hδn j
    · exact hδ'n l) P'
  exact this

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues
