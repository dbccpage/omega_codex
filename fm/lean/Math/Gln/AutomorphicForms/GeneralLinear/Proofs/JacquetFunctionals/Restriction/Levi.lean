import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.LeviInducedSpace

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetRestrictionProperties
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

variable {m : ℕ}

theorem r0_sub (G G' : GL (Fin (m + 1)) 𝕜 → ℂ) : r0 G - r0 G' = r0 (G - G') := by
  funext h; simp only [Pi.sub_apply, r0]; ring

theorem main : St_k1 → LieDerivativeRules → InducedSpaceStability → St_k2 → SmoothNormPolynomialGrowth → SmoothNormTranslationLipschitz → JacquetFunctionals.St_hs → LastColumnRestrictionBounds := by
  intro k1 k1b k1d _ k3 k4 hs 𝕜 _ m x₁ X
  refine ⟨fun F hF x => ?_, fun F x hF => ?_, fun R ϱ N => ?_⟩
  · rw [rsp_eq_r0_comp_mul_uc]; exact leviRestriction_mem_inducedSpace k1 (UniquenessOpenCellFormula.translate_right_mem_inducedSpace k1d hF _)
  · simp only [rsp_eq_r0_comp_mul_uc]
    exact hs_r0 k1 hs _ ((hs 𝕜 (m + 1) F F (fun _ => 0) hF hF (differentiable_const _)).2.2.2.1 (uc x))
  · obtain ⟨A', r', h3⟩ := k3 𝕜 (m + 1) (x₁ :: X) R (N + 1)
    obtain ⟨A₄, δ, d0, h4⟩ := k4 𝕜 (m + 1) (x₁ :: X) R N
    obtain ⟨Cr, C1, hCr⟩ := exists_PBk_r0_const_mul (𝕜 := 𝕜) (m := m) k1 k1b N
    set P : ℝ := |A'| * (1 + |ϱ|) ^ r' with hP
    have P0 : 0 ≤ P := by positivity
    set Q : ℝ := |A₄| * P + 2 * P / δ with hQ
    have Q0 : 0 ≤ Q := by positivity
    refine ⟨Cr * (P + Q), fun M hM F hF B hB x hx => ?_⟩
    have B0 : 0 ≤ B := JacquetIntegralBound₂.nonneg_of_PBk hB
    have tr : ∀ x : Fin m → 𝕜, ‖x‖ ≤ ϱ → PBk (N + 1) (fun g => F (g * uc x)) (P * B) := by
      intro x hx
      refine UniquenessOpenCellFormula.derivBound_mono_bound ((h3 M hM F hF).2 B (uc x) (1 + ‖x‖) (by linarith [norm_nonneg x]) (Bn_one_add_norm_uc x) hB) ?_
      refine mul_le_mul_of_nonneg_right ?_ B0
      exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) (by linarith [le_abs_self ϱ]) _) (by positivity) (abs_nonneg _)
    refine ⟨?_, fun x' hx' => ?_⟩
    · rw [rsp_eq_r0_comp_mul_uc]
      refine UniquenessOpenCellFormula.derivBound_mono_bound (hCr _ (UniquenessOpenCellFormula.translate_right_mem_inducedSpace k1d hF _).1 _ (UniquenessOpenCellFormula.PBk_of_PBk_succ (tr x hx))) ?_
      have : 0 ≤ Cr * Q * B := by positivity
      nlinarith
    · rw [rsp_eq_r0_comp_mul_uc, rsp_eq_r0_comp_mul_uc, r0_sub]
      have i1 := UniquenessOpenCellFormula.translate_right_mem_inducedSpace k1d hF (uc x)
      have i2 := UniquenessOpenCellFormula.translate_right_mem_inducedSpace k1d hF (uc x')
      have hD : PBk N ((fun g => F (g * uc x)) - fun g => F (g * uc x')) (Q * B * ‖x - x'‖) := by
        by_cases hd : ‖x - x'‖ ≤ δ
        · have := h4 M hM _ i2 _ (uc (x - x')) ‖x - x'‖ (norm_nonneg _) hd (norm_unipotentColumn_sub_one_le _) (tr x' hx')
          have e : ∀ g : GL (Fin (m + 1)) 𝕜, g * uc (x - x') * uc x' = g * uc x := fun g => by rw [mul_assoc, unipotentColumn_mul_unipotentColumn, sub_add_cancel]
          simp only [e] at this
          refine UniquenessOpenCellFormula.derivBound_mono_bound this ?_
          have a1 : A₄ * ‖x - x'‖ * (P * B) ≤ |A₄| * ‖x - x'‖ * (P * B) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) (by positivity)
          have a2 : 0 ≤ 2 * P / δ * B * ‖x - x'‖ := by positivity
          rw [hQ]; nlinarith
        · push Not at hd
          have a := UniquenessOpenCellFormula.derivBound_add k1b k1d i1 (UniquenessOpenCellFormula.smul_mem_inducedSpace k1d i2 (-1)) (UniquenessOpenCellFormula.PBk_of_PBk_succ (tr x hx)) (UniquenessOpenCellFormula.derivBound_smul (UniquenessOpenCellFormula.PBk_of_PBk_succ (tr x' hx')) (-1))
          have e : (fun g => F (g * uc x)) + (-1 : ℂ) • (fun g => F (g * uc x')) = (fun g => F (g * uc x)) - fun g => F (g * uc x') := by
            rw [neg_smul, one_smul, sub_eq_add_neg]
          rw [e] at a
          refine UniquenessOpenCellFormula.derivBound_mono_bound a ?_
          have n1 : ‖(-1 : ℂ)‖ = 1 := by simp
          rw [n1, one_mul, hQ]
          have a1 : 2 * P * B ≤ 2 * P / δ * B * ‖x - x'‖ := by
            have : 2 * P / δ * B * ‖x - x'‖ = 2 * P * B * (‖x - x'‖ / δ) := by field_simp
            rw [this]
            exact le_mul_of_one_le_right (by positivity) ((one_le_div d0).2 hd.le)
          have a2 : 0 ≤ |A₄| * P * B * ‖x - x'‖ := by positivity
          nlinarith
      refine UniquenessOpenCellFormula.derivBound_mono_bound (hCr _ (UniquenessOpenCellFormula.inducedSpace_sub_mem k1d i1 i2).1 _ hD) ?_
      have : 0 ≤ Cr * P * B * ‖x - x'‖ := by positivity
      nlinarith

end GeneralLinearForms.Proofs₂.JacquetRestrictionProperties
