import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.ClassicalCuspIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClassicalFormInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.Proofs₂.ClassicalCuspIntegral

variable {n : ℕ}

theorem gvZ (hB : AdeleComponentProperties ℚ) (v : Pl ℚ) (σ : SpecialLinearGroup (Fin n) ℤ) (a b : Fin n) :
    (gv v (specialLinearIntToAdelic σ)).val a b = ((σ.val a b : ℤ) : v.adicCompletion ℚ) := by
  show pv v ((specialLinearIntToAdelic σ).val a b) = _
  rw [zQ_val_eq_algebraMap, (hB.alg _).2.1 v]
  simp

theorem nInt (hB : AdeleComponentProperties ℚ) (v : Pl ℚ) (c : ℤ) : ‖(c : v.adicCompletion ℚ)‖ ≤ 1 := (hB.nrm v _).1.2 (intCast_mem _ c)

theorem koZ (hB : AdeleComponentProperties ℚ) (hC : AdelicGLComponentProperties ℚ n) (v : Pl ℚ) (σ : SpecialLinearGroup (Fin n) ℤ) : gv v (specialLinearIntToAdelic σ) ∈ KO v n := by
  refine (hC.ko v _).2 fun a b => ⟨by rw [gvZ hB]; exact nInt hB v _, ?_⟩
  have e : (gv v (specialLinearIntToAdelic σ)).inv = (gv v (specialLinearIntToAdelic σ⁻¹)).val := by
    rw [← zQ_inv_eq, map_inv]; rfl
  rw [e, gvZ hB]
  exact nInt hB v _

theorem cgZ (hB : AdeleComponentProperties ℚ) (v : Pl ℚ) (N : ℕ) (σ : SpecialLinearGroup (Fin n) ℤ) (hσ : GaR Set.univ N σ) (a b : Fin n) :
    ‖((gv v (specialLinearIntToAdelic σ)).val - 1) a b‖ ≤ ‖(N : v.adicCompletion ℚ)‖ := by
  obtain ⟨c, hc⟩ := hσ a (Set.mem_univ a) b
  have e : ((gv v (specialLinearIntToAdelic σ)).val - 1) a b = (((σ.val - 1) a b : ℤ) : v.adicCompletion ℚ) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, gvZ hB, one_apply, one_apply]
    split_ifs <;> simp
  rw [e, hc]
  push_cast
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (nInt hB v c)

theorem main : ConverseTheoremPreliminaries.St_base → ClassicalMaassForms.InfinitesimalCharacterAlongIff → ClassicalMaassForms.St_q0 → PositiveRealScalarAtInfinity → ClassicalFunctionInvariance := by
  intro hb hi1 hq hz2 n τ e F M y N hQ hzi hlev hrot hy hCj
  have hB := hb.bas ℚ
  have hC := hb.cmp ℚ n
  have hyc : ∀ x, Commute y (infinitePlaceEmbedding _ e x) := fun x => (hq n τ e).2.2.2.2.1 y x hy
  have hinv : ∀ γ : GL (Fin n) ℚ, ∀ x, F (rat γ * x) = F x := fun γ x => hQ γ x fun a b h => absurd a.2 (not_lt.2 h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ hσ g
    obtain ⟨κ, hκd⟩ : ∃ κ : G ℚ n, κ = (infinitePlaceEmbedding _ e (integralToRealGL σ))⁻¹ * specialLinearIntToAdelic σ := ⟨_, rfl⟩
    have hκ : gr τ κ = 1 := by rw [hκd, map_mul, map_inv, realComponent_integral_matrix hq τ e, ((hq n τ e).1 _).1, inv_mul_cancel]
    have hcom : ∀ x, Commute κ (infinitePlaceEmbedding _ e x) := fun x => (hq n τ e).2.2.2.2.1 κ x hκ
    have hg1 : glInfiniteComponent κ = 1 := ((hq n τ e).2.2.2.1 κ).1 hκ
    have hgv : ∀ v, gv v κ = gv v (specialLinearIntToAdelic σ) := fun v => by
      rw [hκd, map_mul, map_inv, ((hq n τ e).1 _).2 v, inv_one, one_mul]
    have hN := hCj κ hg1 fun v => by
      rw [hgv v]; exact ⟨koZ hB hC v σ, cgZ hB v N σ hσ⟩
    rw [← hlev _ (infinitePlaceEmbedding _ e (integralToRealGL σ * g) * y) hN]
    have e1 : infinitePlaceEmbedding _ e (integralToRealGL σ * g) * y * (y⁻¹ * κ * y) = specialLinearIntToAdelic σ * (infinitePlaceEmbedding _ e g * y) := by
      rw [map_mul]
      calc infinitePlaceEmbedding _ e (integralToRealGL σ) * infinitePlaceEmbedding _ e g * y * (y⁻¹ * κ * y) = infinitePlaceEmbedding _ e (integralToRealGL σ) * (infinitePlaceEmbedding _ e g * κ) * y := by group
        _ = infinitePlaceEmbedding _ e (integralToRealGL σ) * (κ * infinitePlaceEmbedding _ e g) * y := by rw [(hcom g).eq]
        _ = _ := by rw [hκd]; group
    rw [e1]
    exact hinv _ _
  · intro o h1 h2 g
    show F (infinitePlaceEmbedding _ e (g * o) * y) = F (infinitePlaceEmbedding _ e g * y)
    rw [map_mul, mul_assoc, ← (hyc o).eq, ← mul_assoc]
    exact hrot o h1 h2 _
  · intro g o t ht ho
    obtain ⟨x, hx⟩ := hz2 n τ e (Units.mk0 t ht.ne') ht
    have eo : o = blockScalarDiagonal n (Units.mk0 t ht.ne') := by
      apply Units.ext
      rw [ho]
      ext a b
      simp [blockScalarDiagonal, diagonal_apply, one_apply, a.2]
    have ec : g * o = o * g := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, ho]
      simp
    rw [ec, map_mul, mul_assoc, eo, ← hx]
    exact hzi x _
  · intro l hl
    have h := (hi1 n _ (infinitePlaceEmbedding _ e) F l).1 hl y
    have ef : (fun x : GL (Fin n) ℝ => F (infinitePlaceEmbedding _ e x * y)) = fun h => F (y * infinitePlaceEmbedding _ e h) := funext fun x => by rw [(hyc x).eq]
    rw [ef]
    exact h

end GeneralLinearForms.Proofs₂.ClassicalFormInvariance
