import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.CongruenceIndicator
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InducedZetaIntegral.ConvolutionOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierFinitePlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalFourierIndicator (orth nle um norm_add_le_iff_of_norm_le)
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (IsUniformlyLocallyConstantBounded uniformlyLocallyConstant_of_aux isLocallyConstant_and_hasCompactSupport_of_ul)

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k} {ρ : ℝ}

theorem UL_Fv_of_UL (Bs : AdeleComponentProperties k) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]
    (h : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ) {t : v.adicCompletion k} (ht : t ≠ 0) (ht1 : ‖t‖ < 1) {Ψ : Mx n (v.adicCompletion k) → ℂ} (hΨ : IsUniformlyLocallyConstantBounded Ψ) : IsUniformlyLocallyConstantBounded (LocalMatrixFourierTransform₂ v μ Ψ) := by
  have i0 : (Measure.pi fun _ : Fin n => μ).IsAddLeftInvariant := inferInstance
  have i2 : (muM μ n n).IsAddLeftInvariant := Measure.pi.isAddLeftInvariant (fun _ : Fin n => Measure.pi fun _ : Fin n => μ)
  obtain ⟨⟨δ, hδ, hc⟩, R, hR, hs⟩ := hΨ
  have R1 : 0 < R + 1 := by linarith
  refine ⟨⟨ρ / (R + 1), div_pos h.pos R1, fun y y' hd => ?_⟩, ?_⟩
  · unfold LocalMatrixFourierTransform₂
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : Ψ x = 0
    · simp only [hx, zero_mul]
    · have e : pr x y = pr x y' + pr x (y - y') := by rw [matrixPairing_sub_right]; ring
      have e1 : psi (ev v (pr x (y - y'))) = 1 := triv Bs h (hs x hx) (by
        rw [dist_eq_norm] at hd
        calc R * ‖y - y'‖ ≤ (R + 1) * (ρ / (R + 1)) := mul_le_mul (by linarith) hd.le (norm_nonneg _) R1.le
          _ = ρ := mul_div_cancel₀ _ R1.ne')
      show Ψ x * conj (psi (ev v (pr x y))) = Ψ x * conj (psi (ev v (pr x y')))
      rw [e, h.add, e1, mul_one]
  · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ ht1
    have p0 : 0 < ‖t ^ m‖ := norm_pos_iff.2 (pow_ne_zero _ ht)
    refine ⟨ρ / ‖t ^ m‖, div_nonneg h.pos.le p0.le, fun y hy => ?_⟩
    by_contra hcc
    rw [nle _ (div_nonneg h.pos.le p0.le)] at hcc
    push Not at hcc
    obtain ⟨a, b, hab⟩ := hcc
    obtain ⟨z, z1, z2⟩ := nontriv h (c := t ^ m) le_rfl (y := y) (a := a) (b := b) (by rw [norm_mul]; rwa [div_lt_iff₀' p0] at hab)
    refine hy (orth _ _ z (conj (psi (ev v (pr z y)))) (fun e => z2 ?_) fun x => ?_)
    · have := congrArg conj e
      rwa [Complex.conj_conj, map_one] at this
    · show Ψ (x + z) * conj (psi (ev v (pr (x + z) y))) = _ * (Ψ x * conj (psi (ev v (pr x y))))
      rw [hc (x + z) x (by rw [dist_eq_norm, add_sub_cancel_left]; exact z1.trans_lt (by rw [norm_pow]; exact hm)), matrixPairing_add, h.add, map_mul]
      ring

theorem UL_Fb_of_UL_Fv {μ : Measure (v.adicCompletion k)} {Ψ : Mx n (v.adicCompletion k) → ℂ} (h : IsUniformlyLocallyConstantBounded (LocalMatrixFourierTransform₂ v μ Ψ)) : IsUniformlyLocallyConstantBounded (ConjTransposeFourierTransform v μ Ψ) := by
  obtain ⟨⟨δ, hδ, hc⟩, R, hR, hs⟩ := h
  refine ⟨⟨δ, hδ, fun y y' hd => ?_⟩, R, hR, fun y hy => ?_⟩
  · show conj (LocalMatrixFourierTransform₂ v μ Ψ (tp y)) = conj (LocalMatrixFourierTransform₂ v μ Ψ (tp y'))
    rw [hc (tp y) (tp y') (by rw [dist_eq_norm] at hd ⊢; exact (norm_transpose_eq (y - y')).trans_lt hd)]
  · rw [← norm_transpose_eq]
    exact hs _ fun e => hy (by show conj (LocalMatrixFourierTransform₂ v μ Ψ (tp y)) = 0; rw [e, map_zero])

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)}
def RightMulMatrix₂ (A : Matrix (Fin n) (Fin n) K) (x : Mx n K) : Mx n K := of.symm (of x * A)
theorem continuous_rightMulMatrix₂ (A : Matrix (Fin n) (Fin n) K) : Continuous (RightMulMatrix₂ A) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [RightMulMatrix₂, Matrix.of_symm_apply, Matrix.mul_apply, Matrix.of_apply]
  exact continuous_finsetSum _ fun c _ => by fun_prop
def eB (κ : GL (Fin n) K) : Mx n K ≃ᵐ Mx n K where
  toFun := RightMulMatrix₂ κ.val
  invFun := RightMulMatrix₂ (κ⁻¹ : GL (Fin n) K).val
  left_inv := fun x => by simp only [RightMulMatrix₂, Equiv.apply_symm_apply, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]; rfl
  right_inv := fun x => by simp only [RightMulMatrix₂, Equiv.apply_symm_apply, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]; rfl
  measurable_toFun := (continuous_rightMulMatrix₂ _).measurable
  measurable_invFun := (continuous_rightMulMatrix₂ _).measurable
theorem int_right (hlin : St_lin) (hL : Lc μ Kp Ts) (κ : GL (Fin n) K) (hdet : ‖κ.val.det‖ = 1) (H : Mx n K → ℂ) :
    ∫ x, H (RightMulMatrix₂ κ.val x) ∂muM μ n n = ∫ x, H x ∂muM μ n n := by
  have hmap := (((hlin K μ Kp Ts hL).2 n n).2.2.2 κ)
  rw [hdet, inv_one, one_pow, ENNReal.ofReal_one, one_smul] at hmap
  have := integral_map_equiv (eB κ) H (μ := muM μ n n)
  rw [show ((eB κ : Mx n K → Mx n K)) = fun x => of.symm (of x * κ.val) from rfl, hmap] at this
  exact this.symm
end

theorem matrixPairing_transpose_eq_trace (x y : Mx n (v.adicCompletion k)) : pr x (tp y) = (of x * of y).trace := by
  simp [pr, tp, Matrix.trace, Matrix.mul_apply]

theorem bi (hlin : St_lin) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) (hL : Lc μ (KO v) (TsF _)) {t : v.adicCompletion k}
    {Ψ : Mx n (v.adicCompletion k) → ℂ} (hB : IsCongruenceBiInvariant v t Ψ) : IsCongruenceBiInvariant v t (ConjTransposeFourierTransform v μ Ψ) := by
  intro κ hκ y
  have hdet := ((hL.cpt n).2 κ hκ.1).2.1
  constructor
  · rw [fb_eq, fb_eq, ← int_right hlin hL κ hdet (fun x => conj (Ψ x) * psi (ev v (pr x (tp y))))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show conj (Ψ x) * psi (ev v (pr x (tp (of.symm (κ.val * of y))))) = conj (Ψ (of.symm (of x * κ.val))) * psi (ev v (pr (of.symm (of x * κ.val)) (tp y)))
    rw [(hB κ hκ x).2, matrixPairing_transpose_eq_trace, matrixPairing_transpose_eq_trace]
    simp only [Equiv.apply_symm_apply, Matrix.mul_assoc]
  · rw [fb_eq, fb_eq, ← GeneralLinearForms.GodementJacquet.ZetaCutoffLimit.int_left hlin hL κ hdet (fun x => conj (Ψ x) * psi (ev v (pr x (tp y))))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show conj (Ψ x) * psi (ev v (pr x (tp (of.symm (of y * κ.val))))) = conj (Ψ (of.symm (κ.val * of x))) * psi (ev v (pr (of.symm (κ.val * of x)) (tp y)))
    rw [(hB κ hκ x).1, matrixPairing_transpose_eq_trace, matrixPairing_transpose_eq_trace]
    simp only [Equiv.apply_symm_apply]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

end GeneralLinearForms.Proofs₂.FourierFinitePlace
