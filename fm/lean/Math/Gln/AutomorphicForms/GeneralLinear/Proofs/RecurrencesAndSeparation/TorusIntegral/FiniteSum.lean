import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.ResidueCardinality
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.FinitePlaceComplements
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.FiniteIndexMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.GodementJacquet.TateLocalIntegral (Ctx ScaleCoordinate int_D norm_eq_of_norm_sub_lt₅)
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (IsUniformlyLocallyConstantBounded uniformlyLocallyConstant_of_aux isLocallyConstant_and_hasCompactSupport_of_ul)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

noncomputable def dL (L : GL (Fin n) (v.adicCompletion k) → ℂ) (d : Fin n → v.adicCompletion k) : ℂ :=
  if h : ∀ i, d i ≠ 0 then L (dg fun i => Units.mk0 (d i) (h i)) else 0
noncomputable def fac (s : ℂ) (d : Fin n → v.adicCompletion k) : ℂ := ∏ i : Fin n, exp ((s - (n + 1) / 2 + i.val) * Real.log ‖d i‖)

theorem diagonal_fun_mul {R : Type} [CommRing R] (a b : Fin n → Rˣ) : dg (fun i => a i * b i) = dg a * dg b := by
  refine Units.ext ?_
  show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1

theorem diagonal_mem_congruence (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} (w : Fin n → (v.adicCompletion k)ˣ) (h1 : ∀ i, ‖(w i).val‖ = 1) (h2 : ∀ i, ‖(w i).val - 1‖ ≤ ‖t‖) :
    dg w ∈ PrincipalCongruenceSubgroup₉ v n t := by
  refine ⟨(C.ko v _).2 fun a b => ⟨?_, ?_⟩, fun a b => ?_⟩
  · show ‖(Matrix.diagonal fun i => ((w i : (v.adicCompletion k)ˣ) : v.adicCompletion k)) a b‖ ≤ 1
    by_cases e : a = b
    · subst e; rw [Matrix.diagonal_apply_eq, h1]
    · rw [Matrix.diagonal_apply_ne _ e, norm_zero]; exact zero_le_one
  · show ‖(Matrix.diagonal fun i => (((w i)⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k)) a b‖ ≤ 1
    by_cases e : a = b
    · subst e; rw [Matrix.diagonal_apply_eq, Units.val_inv_eq_inv_val, norm_inv, h1, inv_one]
    · rw [Matrix.diagonal_apply_ne _ e, norm_zero]; exact zero_le_one
  · show ‖((Matrix.diagonal fun i => ((w i : (v.adicCompletion k)ˣ) : v.adicCompletion k)) - 1) a b‖ ≤ ‖t‖
    rw [Matrix.sub_apply]
    by_cases e : a = b
    · subst e; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; exact h2 a
    · rw [Matrix.diagonal_apply_ne _ e, Matrix.one_apply_ne e, sub_zero, norm_zero]; exact norm_nonneg _

theorem dL_eq_of_norm_sub_le [ProperSpace (v.adicCompletion k)] {μ : Measure (v.adicCompletion k)} {ϖ : v.adicCompletion k} {ρ : ℝ} (hc : Ctx μ ϖ ρ) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k}
    {L : GL (Fin n) (v.adicCompletion k) → ℂ} (hL : HasLevelAlong v (MonoidHom.id _) t L) {d d' : Fin n → v.adicCompletion k} (hd : ∀ i, d i ≠ 0)
    (h : ∀ i, ‖d' i - d i‖ < ‖d i‖) (h' : ∀ i, ‖d' i - d i‖ ≤ ‖t‖ * ‖d i‖) : dL L d' = dL L d := by
  have hn : ∀ i, ‖d' i‖ = ‖d i‖ := fun i => norm_eq_of_norm_sub_lt₅ hc (h i)
  have hd' : ∀ i, d' i ≠ 0 := fun i => norm_pos_iff.1 (by rw [hn]; exact norm_pos_iff.2 (hd i))
  unfold dL
  rw [dif_pos hd, dif_pos hd']
  have e : (dg fun i => Units.mk0 (d' i) (hd' i)) = (dg fun i => Units.mk0 (d i) (hd i)) * dg fun i => (Units.mk0 (d i) (hd i))⁻¹ * Units.mk0 (d' i) (hd' i) := by
    rw [← diagonal_fun_mul]; congr 1; funext i; rw [mul_inv_cancel_left]
  rw [e]
  refine hL _ (diagonal_mem_congruence C _ (fun i => ?_) fun i => ?_) _
  · rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv]
    show ‖d i‖⁻¹ * ‖d' i‖ = 1
    rw [hn, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hd i))]
  · rw [Units.val_mul, Units.val_inv_eq_inv_val]
    show ‖(d i)⁻¹ * d' i - 1‖ ≤ ‖t‖
    have : (d i)⁻¹ * d' i - 1 = (d i)⁻¹ * (d' i - d i) := by rw [mul_sub, inv_mul_cancel₀ (hd i)]
    rw [this, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (hd i)), mul_comm]
    exact h' i

theorem fac_congr (s : ℂ) {d d' : Fin n → v.adicCompletion k} (h : ∀ i, ‖d' i‖ = ‖d i‖) : fac s d' = fac s d := by
  unfold fac
  exact Finset.prod_congr rfl fun i _ => by rw [h i]

theorem fin_sum [ProperSpace (v.adicCompletion k)] {μ : Measure (v.adicCompletion k)} [μ.IsAddHaarMeasure] {ϖ : v.adicCompletion k} {ρ : ℝ} (hc : Ctx μ ϖ ρ) (C : AdelicGLComponentProperties k n)
    {t : v.adicCompletion k} (ht : t ≠ 0) {ϑ : (Fin n → v.adicCompletion k) → ℂ} (hϑ : IsUniformlyLocallyConstantBounded ϑ) {r : ℝ} (r0 : 0 < r) (hr : ∀ d, ϑ d ≠ 0 → ∀ i, r ≤ ‖d i‖) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (x : Fin N → Fin n → v.adicCompletion k), ∀ L, HasLevelAlong v (MonoidHom.id _) t L → ∀ s : ℂ,
      ∫ d, dL L d * ϑ d * fac s d ∂(Measure.pi fun _ => μ) = ∑ j, c j * (dL L (x j) * ϑ (x j) * fac s (x j)) := by
  obtain ⟨⟨δ, δ0, h1⟩, R, R0, h2⟩ := hϑ
  have t0 : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hG : IsUniformlyLocallyConstantBounded (fun (d : Fin n → v.adicCompletion k) (y : {L // HasLevelAlong v (MonoidHom.id _) t L} × ℂ) => dL y.1.1 d * ϑ d * fac y.2 d) := by
    refine ⟨⟨min δ (r * min 1 ‖t‖), lt_min δ0 (mul_pos r0 (lt_min one_pos t0)), fun d d' hdd => ?_⟩, R, R0, fun d hd => h2 d fun e => hd ?_⟩
    · have e1 := h1 d d' (hdd.trans_le (min_le_left _ _))
      funext y
      show dL y.1.1 d * ϑ d * fac y.2 d = dL y.1.1 d' * ϑ d' * fac y.2 d'
      by_cases z : ϑ d = 0
      · rw [← e1, z]; simp
      · have hi : ∀ i, ‖d' i - d i‖ < r * min 1 ‖t‖ := fun i => by
          refine lt_of_le_of_lt (norm_le_pi_norm (d' - d) i) ?_
          rw [← dist_eq_norm, dist_comm]
          exact hdd.trans_le (min_le_right _ _)
        have hd0 : ∀ i, d i ≠ 0 := fun i => norm_pos_iff.1 (r0.trans_le (hr d z i))
        have a1 : ∀ i, ‖d' i - d i‖ < ‖d i‖ := fun i => (hi i).trans_le ((mul_le_of_le_one_right r0.le (min_le_left _ _)).trans (hr d z i))
        have a2 : ∀ i, ‖d' i - d i‖ ≤ ‖t‖ * ‖d i‖ := fun i => (hi i).le.trans (by
          rw [mul_comm]; exact mul_le_mul (min_le_right _ _) (hr d z i) r0.le t0.le)
        rw [dL_eq_of_norm_sub_le hc C y.1.2 hd0 a1 a2, e1, fac_congr y.2 fun i => norm_eq_of_norm_sub_lt₅ hc (a1 i)]
    · funext y; show dL y.1.1 d * ϑ d * fac y.2 d = 0; rw [e]; simp
  obtain ⟨N, A, x, hA, hs⟩ := GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds.split _ hG
  refine ⟨N, fun j => ∫ d, A j d ∂(Measure.pi fun _ => μ), x, fun L hL s => ?_⟩
  have e : ∀ d, dL L d * ϑ d * fac s d = ∑ j, A j d * (dL L (x j) * ϑ (x j) * fac s (x j)) := fun d => hs d (⟨L, hL⟩, s)
  rw [show (fun d => dL L d * ϑ d * fac s d) = fun d => ∑ j, A j d * (dL L (x j) * ϑ (x j) * fac s (x j)) from funext e]
  rw [integral_finset_sum]
  · exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _
  · intro j _
    exact ((isLocallyConstant_and_hasCompactSupport_of_ul (hA j)).1.continuous.integrable_of_hasCompactSupport (isLocallyConstant_and_hasCompactSupport_of_ul (hA j)).2).mul_const _

end GeneralLinearForms.Proofs₂.LocalTorusIntegral
