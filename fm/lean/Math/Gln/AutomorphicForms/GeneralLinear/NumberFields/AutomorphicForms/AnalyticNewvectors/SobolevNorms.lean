import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.SobolevNormsOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace DerivativeNormBounds
open DerivativeWords
variable [AdeleTopologyProperties k] (H : St_lie k)
include H
theorem seg {y : GL (Fin n) (EE k)} (hy : ‖y.val - 1‖ < 1 / 2) {ψ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ ψ) {B : ℝ}
    (h : ∀ W : ArchimedeanMatrix₂ k n, Commute y.val W → ‖W‖ ≤ 2 * ‖y.val - 1‖ → ‖der W ψ‖ ≤ B) : ‖RightTranslationOperator₂ (jE y) ψ - ψ‖ ≤ B := by
  have := FiniteDimensional.complete ℝ (ArchimedeanMatrix₂ k n)
  generalize hZ : y.val - 1 = Z at hy h
  have c : Commute y.val Z := hZ ▸ (Commute.refl _).sub_right (Commute.one_right _)
  have sz : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖x • Z‖ < 1 / 2 := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg hx.1]; exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans_lt hy
  have u : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ g : GL (Fin n) (EE k), g.val = 1 + x • Z := fun x hx =>
    ⟨Units.oneSub (-(x • Z)) (by rw [norm_neg]; linarith [sz x hx]), sub_neg_eq_add _ _⟩
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun x : ℝ => orb ψ (1 + x • Z)) (f' := fun x => fderiv ℝ (orb ψ) (1 + x • Z) Z) (C := B)
    (fun x hx => by
      obtain ⟨g, e⟩ := u x hx
      have d := ((hasDerivAt_id x).smul_const Z).const_add 1
      simp only [id, one_smul] at d
      exact (HasFDerivAt.comp_hasDerivAt x (l := orb ψ) (e ▸ ((s.contDiffAt (SmoothVectorOrbitMap.nh g)).differentiableAt (by simp)).hasFDerivAt) d).hasDerivWithinAt)
    fun x hx => by
      obtain ⟨g, e⟩ := u x (Set.Ico_subset_Icc_self hx)
      rw [← e, (H.rt n ψ g Z s).2]
      refine (norm_rightTranslate_le₄ _ _).trans (h _ ((Commute.units_inv_right (u := g) (e ▸ (Commute.one_right _).add_right (c.smul_right x))).mul_right c) ?_)
      have a : g.inv * Z = Z - x • Z * (g.inv * Z) := by
        rw [eq_sub_iff_add_eq, ← one_add_mul, ← e, ← mul_assoc, g.val_inv, one_mul]
      have b := (norm_sub_le Z (x • Z * (g.inv * Z))).trans (add_le_add le_rfl (norm_mul_le _ _))
      rw [← a] at b
      nlinarith [sz x (Set.Ico_subset_Icc_self hx), norm_nonneg (g.inv * Z)]
  rwa [one_smul, zero_smul, add_zero, ← hZ, add_sub_cancel, orb_unit, show orb ψ 1 = ψ from SmoothVectorOrbitMap.orb_one (pE k n) ψ] at this
theorem pw (y : GL (Fin n) (EE k)) {φ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ φ) (r : ℕ) : IsSmoothVector₃ (((RightTranslationOperator₂ (jE y) - 1) ^ r) φ) ∧
    ∀ W, Commute y.val W → der W (((RightTranslationOperator₂ (jE y) - 1) ^ r) φ) = ((RightTranslationOperator₂ (jE y) - 1) ^ r) (der W φ) := by
  induction r with
  | zero => exact ⟨s, fun _ _ => rfl⟩
  | succ r ih =>
    have e : ∀ ψ : AdelicBoundedContinuous k n, ((RightTranslationOperator₂ (jE y) - 1) ^ (r + 1)) ψ = (-1 : ℂ) • ((RightTranslationOperator₂ (jE y) - 1) ^ r) ψ + RightTranslationOperator₂ (jE y) (((RightTranslationOperator₂ (jE y) - 1) ^ r) ψ) := fun ψ => by
      rw [pow_succ', neg_one_smul, neg_add_eq_sub]; rfl
    have := H.lin n _ _ (-1) ih.1 ((H.sm n _ ih.1).2.1 y)
    refine ⟨e φ ▸ this.1, fun W c => ?_⟩
    rw [e, e, this.2, (H.rt n _ y W ih.1).1, mul_assoc, ← c.eq, ← mul_assoc, y.inv_val, one_mul, ih.2 W c]
theorem near {y : GL (Fin (m + 1)) (EE k)} (hy : ‖y.val - 1‖ < 1 / 2) (r : ℕ) : ∀ (φ : AdelicBoundedContinuous k (m + 1)) A, IsSmoothVector₃ φ → IsSobolevNormLe r 1 A φ →
    ‖((RightTranslationOperator₂ (jE y) - 1) ^ r) φ‖ ≤ (2 * ‖y.val - 1‖) ^ r * A := by
  induction r with
  | zero => exact fun φ A _ a => by simpa using norm_le_of_sobolevBound a
  | succ r ih =>
    intro φ A s a
    rw [pow_succ']
    refine seg H hy (pw H y s r).1 fun W c w => ?_
    have b := wordNormBound_deriv H s a W
    rw [lastDiag_one_eq_one, one_mul] at b
    rw [(pw H y s r).2 W c, pow_succ, mul_assoc]
    have := nonneg_of_sobolevBound a
    exact (ih _ _ ((H.sm _ _ s).1 W) b).trans (by gcongr)
end DerivativeNormBounds

open DerivativeWords DerivativeNormBounds in
theorem sobolevNormRules_holds (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_lie k → SobolevNormRules k := fun H =>
  { ex := fun m r => ex H r
    mono := fun m r r' t u A A' φ a b c d => ⟨norm_le_of_sobolevBound a, fun L e f => by
      have := wordNormBound_mono a b c (L.map (dl u * ·)) (by simpa using e) (List.forall_mem_map.2 fun X hX => mul_le (norm_lastDiag_le d le_rfl) (f X hX))
      simpa only [List.map_map, Function.comp_def, ← mul_assoc, lastDiag_mul] using this⟩
    inv := fun m r t A φ s b a => by
      have := pass H (T := id) (u := 1) zero_le_one (inv_le t b).2 (by simp) (fun X hX => ⟨dl (pinf t.inv) * X, mul_le (norm_lastDiag_le (inv_le t b).1 (inv_le t b).2) hX,
        fun φ _ => by rw [← mul_assoc, lastDiag_mul, ← map_mul, t.val_inv, map_one]; rfl⟩) r φ A s a
      rwa [one_mul] at this
    pn := fun m r => ⟨4 ^ r, fun A φ s a => by
      have := nonneg_of_sobolevBound a
      refine pN_le_of_norm_translate_difference_le (by positivity) fun y => ?_
      rw [mul_right_comm, ← mul_pow]
      rcases lt_or_ge ‖y.val - 1‖ (1 / 2) with h | h
      · exact (near H h r φ A s a).trans (by gcongr; norm_num)
      · exact (norm_rightTranslate_sub_one_pow_le _ r φ).trans (mul_le_mul (pow_le_pow_left₀ zero_le_two (by linarith) r) (norm_le_of_sobolevBound a) (norm_nonneg _) (by positivity))⟩
    mv := fun m r t A φ g s ht h a => by
      obtain ⟨q, q1, q2⟩ := mir (p := g⁻¹) ht (h.imp_left (((ReductionMatrixProperties.main _ _).qs m).2.2 g))
      have b := norm_mul_le g.val g.inv
      rw [g.val_inv, norm_one_archimedeanMatrix] at b
      have c : (‖g.inv‖ + 1) * ‖g.val‖ ≤ nm g ^ 2 := by unfold nm; nlinarith [sq_nonneg (‖g.val‖ - 1), sq_nonneg ‖g.inv‖, norm_nonneg g.val]
      have := pass H (T := RightTranslationOperator₂ (jE g)) (u := t) (K := nm g ^ 2) zero_le_one (by nlinarith [norm_nonneg g.val]) (by simpa using norm_rightTranslate_le₄ _)
        (fun X hX => ⟨q * X * g.val, (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (mul_le q1 hX) (norm_nonneg _)).trans c), fun φ s => by
          rw [(H.rt _ φ g _ s).1, ← mul_assoc, show g.inv * dl t = _ from q2]; simp only [mul_assoc]⟩) r φ A s a
      rwa [one_mul, ← pow_mul] at this
    map := fun m r t A φ ν h s => by
      let T : AdelicBoundedContinuous k (m + 1) →L[ℂ] AdelicBoundedContinuous k (m + 1) := ∑ y ∈ ν.support, ν y • RightTranslationOperator₂ y
      have c : ∀ y, T * RightTranslationOperator₂ (jE y) = RightTranslationOperator₂ (jE y) * T := fun y => Commute.sum_left _ _ _ fun z hz => Commute.smul_left (by
        show RtH z * RtH _ = RtH _ * RtH z
        rw [← map_mul, ← map_mul, comm (GeneralLinearForms.Main.Top.adelicAnalysis_aux_three_holds k _) (h z hz)]) _
      refine ⟨T φ, funext fun g => ?_, ((rtA k _).sm T φ c s).1, fun a => ?_⟩
      · simp only [T, act, Finsupp.sum, _root_.sum_apply, _root_.smul_apply, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
        rfl
      · have := pass H (T := T) (u := t) (c := ν.sum fun _ c => ‖c‖) (Finset.sum_nonneg fun _ _ => norm_nonneg _) le_rfl (fun ψ => by
          simp only [T, Finsupp.sum, _root_.sum_apply, _root_.smul_apply, Finset.sum_mul]
          exact norm_sum_le_of_le _ fun y _ => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_rightTranslate_le₄ _ _) (norm_nonneg _)))
          (fun X hX => ⟨X, hX, fun ψ s => H.map _ T ψ _ c s⟩) r φ A s a
        rwa [one_pow, mul_one] at this }

end GeneralLinearForms.Growth
