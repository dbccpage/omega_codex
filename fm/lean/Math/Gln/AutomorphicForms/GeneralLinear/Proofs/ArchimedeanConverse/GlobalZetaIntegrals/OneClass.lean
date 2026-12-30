import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GlobalIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.ClassTranslation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.UnipotentClosed

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuotientMeasureTorusModulus
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem unipotentStep_diagonalGL_conj (hm : St_mat) (t : Fin m → (Ad k)ˣ) {y : G k m} (h : IsUnipotentTrivialColumns₂ 0 y) : IsUnipotentTrivialColumns₂ 0 (dg t * y * (dg t)⁻¹) := by
  have e : (dg t)⁻¹ = dg t⁻¹ := Units.ext rfl
  have := (hm _ m).dg.2.2.2 0 t⁻¹ y h
  rwa [← e, inv_inv] at this

theorem infComponent_diagonalGL_of_infPart_eq_one (t : Fin m → (Ad k)ˣ) (ht : ∀ i, pinf (t i).val = 1) : glInfiniteComponent (dg t : G k m) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show pinf ((diagonal fun i => (t i).val) a b) = (1 : Matrix (Fin m) (Fin m) (EE k)) a b
  by_cases e : a = b
  · subst e; rw [diagonal_apply_eq, one_apply_eq, ht]
  · rw [diagonal_apply_ne _ e, one_apply_ne e, map_zero]

theorem invariantZ_l (hm : St_mat) (t : Fin m → (Ad k)ˣ) {F : G k m → ℂ} (hZ : IsInvariantUnipotentTrivialColumns 0 F) : IsInvariantUnipotentTrivialColumns 0 fun g => F (dg t * g) := by
  intro y g hy
  show F (dg t * (y * g)) = F (dg t * g)
  rw [← hZ _ (dg t * g) (unipotentStep_diagonalGL_conj hm t hy)]
  congr 1; group

theorem integral_diagonal_mul_eq_modulus_mul [AdeleTopologyProperties k] (hmod : St_mod) (G₀ : G k m → ℂ) (hG : Measurable G₀) (hZ : IsInvariantUnipotentTrivialColumns 0 G₀) (t : Fin m → (Ad k)ˣ) :
    (Integrable (fun g => G₀ (dg t * g)) (qm k m 0) ↔ Integrable G₀ (qm k m 0)) ∧
      ∫ g, G₀ (dg t * g) ∂qm k m 0 = (Real.exp (∑ i : Fin m, ((m : ℝ) - 1 - 2 * i.val) * ln (t i)) : ℝ) * ∫ g, G₀ g ∂qm k m 0 :=
  GeneralLinearForms.Proofs₂.SliceTranslationInvariance.main (G k m) (G k m) (qm k m 0) (qm k m 0) (fun g => G₀ (dg t * g)) G₀ _ (Real.exp_pos _)
    (hG.comp (continuous_const.mul continuous_id).measurable) hG (fun h hh _ =>
      (hmod k m).1 (fun g => h (G₀ g)) t (hh.comp hG) fun y g hy => by show h (G₀ (y * g)) = h (G₀ g); rw [hZ y g hy])

theorem main : ConverseTheoremPreliminaries.St_base → ReductionTheory.St_mod → ArchimedeanParameters.St_mInf → IntegralOverOneUnipotentClass := fun B hmod hmI k _ _ _ 𝕜 _ _ _ ι _ A μ hμ m ν M hν hM => by
  obtain ⟨c₀, hc0, H⟩ := hmI k 𝕜 ι A μ hμ m ν M hν hM
  refine ⟨c₀, hc0, fun t κ C Ψ F ht hκ hF hZ hsup hval hΨ => ?_⟩
  have hc := B.cmp k m
  have hm := B.mat
  have hgt := infComponent_diagonalGL_of_infPart_eq_one t ht
  by_cases hC : C = 0
  · have h0 : F = fun _ => 0 := by
      funext g
      by_contra hg
      obtain ⟨y, x, σ, hy, hσ, e⟩ := hsup g hg
      apply hg
      rw [e, mul_assoc, mul_assoc, hZ y _ (((hm _ m).z0 y).2.1.1 hy), ← mul_assoc, hval x σ hσ, hC, zero_mul]
    subst h0
    exact ⟨integrable_zero _ _ _, by simp [hC]⟩
  · have hκ' := GeneralLinearForms.Proofs₂.InvariantMeasureUnfolding.near_inv hc hκ
    have hG1 : Measurable fun g => F (dg t * g) := hF.comp (continuous_const.mul continuous_id).measurable
    have hZ1 := invariantZ_l hm t hZ
    obtain ⟨hi, he⟩ := H Ψ (fun g => C⁻¹ * F (dg t * (g * κ)))
      ((hG1.comp (continuous_id.mul continuous_const).measurable).const_mul _)
      (fun y g hy => by
        show C⁻¹ * F (dg t * (y * g * κ)) = C⁻¹ * F (dg t * (g * κ))
        rw [mul_assoc y g κ]; exact congrArg _ (hZ1 y (g * κ) hy))
      (fun g hg => by
        obtain ⟨y, x, σ, hy, hσ, e⟩ := hsup (dg t * (g * κ)) (right_ne_zero_of_mul hg)
        refine ⟨(dg t)⁻¹ * y * dg t, x, κ * σ * κ⁻¹, ((hm _ m).z0 _).2.1.2 ((hm _ m).dg.2.2.2 0 t y (((hm _ m).z0 y).2.1.1 hy)),
          GeneralLinearForms.Proofs₂.OpenFinitePart.normal hc hκ hσ, ?_⟩
        calc g = (dg t)⁻¹ * (dg t * (g * κ)) * κ⁻¹ := by group
          _ = (dg t)⁻¹ * (y * jE x * (dg t * κ) * σ) * κ⁻¹ := by rw [e]
          _ = (dg t)⁻¹ * y * (jE x * dg t) * (κ * σ * κ⁻¹) := by group
          _ = (dg t)⁻¹ * y * (dg t * jE x) * (κ * σ * κ⁻¹) := by rw [GeneralLinearForms.Proofs₂.OpenFinitePart.arch_embedding_comm_of_infinite_part_eq_one hc x _ hgt]
          _ = _ := by group)
      (fun x σ hσ => by
        have hn := GeneralLinearForms.Proofs₂.OpenFinitePart.normal hc hκ' hσ
        rw [inv_inv] at hn
        have e : dg t * (jE x * σ * κ) = jE x * (dg t * κ) * (κ⁻¹ * σ * κ) := by
          calc dg t * (jE x * σ * κ) = (dg t * jE x) * (σ * κ) := by group
            _ = (jE x * dg t) * (σ * κ) := by rw [GeneralLinearForms.Proofs₂.OpenFinitePart.arch_embedding_comm_of_infinite_part_eq_one hc x _ hgt]
            _ = _ := by group
        show C⁻¹ * F (dg t * (jE x * σ * κ)) = _
        rw [e, hval x _ hn, inv_mul_cancel_left₀ hC])
      hΨ
    obtain ⟨r1, r2⟩ := GeneralLinearForms.Proofs₂.OpenFinitePart.rinv B.right hm (fun g => F (dg t * g)) hG1 hZ1 κ
    obtain ⟨l1, l2⟩ := integral_diagonal_mul_eq_modulus_mul hmod F hF hZ t
    have hi' : Integrable (fun g => F (dg t * (g * κ))) (qm k m 0) := by
      have := hi.const_mul C
      refine this.congr (Filter.Eventually.of_forall fun g => ?_)
      show C * (C⁻¹ * F (dg t * (g * κ))) = _
      rw [mul_inv_cancel_left₀ hC]
    refine ⟨l1.1 (r1.1 hi'), ?_⟩
    rw [integral_const_mul, r2, l2] at he
    have hE : ((Real.exp (∑ i : Fin m, ((m : ℝ) - 1 - 2 * i.val) * ln (t i)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.exp_pos _).ne'
    rw [Real.exp_neg, Complex.ofReal_inv]
    field_simp
    field_simp at he
    rw [mul_comm, he]

end GeneralLinearForms.Proofs₂.QuotientMeasureTorusModulus
