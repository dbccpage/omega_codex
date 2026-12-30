import Gln.AutomorphicForms.GeneralLinear.StandardFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ZetaIntegrals.SingularMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiIntegral.Units

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelPoissonSummation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.GodementJacquetMeasurability GeneralLinearForms.Proofs₂.GodementJacquetConvergence

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem lnb (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (D : (Ad k)ˣ) : ∃ B : ℝ, ∀ (S : Finset (Pl k)) (d : (Ad k)ˣ), pinf d.val = 1 → (∀ u ∈ S, pv u d.val = 1) →
    (∀ u ∉ S, ‖pv u d.val‖ = ‖pv u D.val‖) → |ln d| ≤ B := by
  have hfin : {v : Pl k | ¬ ‖pv v D.val‖ = 1}.Finite := GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation.norm_unit_ae hb D
  refine ⟨∑ v ∈ hfin.toFinset, |Real.log ‖pv v D.val‖|, fun S d h1 h2 h3 => ?_⟩
  rw [hl.fin d hfin.toFinset h1 (fun v hv => by
    by_cases hS : v ∈ S
    · rw [h2 v hS, norm_one]
    · rw [h3 v hS]
      by_contra hn
      exact hv (hfin.mem_toFinset.2 hn))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  by_cases hS : v ∈ S
  · rw [h2 v hS, norm_one, Real.log_one, abs_zero]; exact abs_nonneg _
  · rw [h3 v hS]

theorem schwartzBruhat_congr (P : Finset (Pl k)) (Ψ Ψ' : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (h : ∀ u ∈ P, Ψ u = Ψ' u) (b : (Fin (n * n) → EE k) → ℂ) :
    AdelicProductTestFunction P Ψ b = AdelicProductTestFunction P Ψ' b := by
  funext x
  unfold AdelicProductTestFunction
  rw [Finset.prod_congr rfl fun u hu => by rw [h u hu]]

theorem schwartzBruhat_eq_prod_mul (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ) (x : Fin (n * n) → Ad k) :
    AdelicProductTestFunction P Ψ b x = (∏ u ∈ P, Ψ u (mv u x)) * AdelicProductTestFunction P (fun _ _ => 1) b x := by
  unfold AdelicProductTestFunction
  split_ifs with h
  · simp only [Finset.prod_const_one, mul_one]; ring
  · rw [mul_zero]

theorem schwartzBruhat_vanishing_condition (v : Pl k) (P : Finset (Pl k)) (hvP : v ∈ P) (b : (Fin (n * n) → EE k) → ℂ) : Nov v (AdelicProductTestFunction (n := n) P (fun _ _ => 1) b) := by
  intro x x' h1 h2
  unfold AdelicProductTestFunction
  have hc : (∀ u ∉ P, ∀ i, ‖pv u (x i)‖ ≤ 1) ↔ (∀ u ∉ P, ∀ i, ‖pv u (x' i)‖ ≤ 1) := by
    refine forall_congr' fun u => forall_congr' fun hu => forall_congr' fun i => ?_
    rw [h2 u (fun h => hu (h ▸ hvP)) i]
  rw [h1]; simp only [hc]

theorem schwartzBruhat_list_aux (hb : AdeleComponentProperties k) (V l : Finset (Pl k)) (hl : l ⊆ V) (M : (Ad k)ˣ) (hM : ∀ u ∈ V, ‖pv u M.val‖ < 1)
    (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ) (y : G k n) :
    (∏ u ∈ V \ l, Ψ u (gv u y).val) * (AvV l n M).indicator (fun _ => (1 : ℂ)) y * AdelicProductTestFunction V (fun _ _ => 1) b (MatrixZetaIntegrals.vec y.val)
      = AdelicProductTestFunction V (fun u => if u ∈ l then IK u (pv u M.val) else Ψ u) b (MatrixZetaIntegrals.vec y.val) := by
  have e2 : ∏ u ∈ V, (if u ∈ l then IK u (pv u M.val) else Ψ u) (mv u (MatrixZetaIntegrals.vec y.val)) = (∏ u ∈ V \ l, Ψ u (gv u y).val) * ∏ u ∈ l, IK u (pv u M.val) (gv u y).val := by
    rw [← Finset.prod_sdiff hl]
    congr 1
    · exact Finset.prod_congr rfl fun u hu => by rw [if_neg (Finset.mem_sdiff.1 hu).2, localMatrix_vec_eq]
    · exact Finset.prod_congr rfl fun u hu => by rw [if_pos hu, localMatrix_vec_eq]
  rw [schwartzBruhat_eq_prod_mul V (fun u => if u ∈ l then IK u (pv u M.val) else Ψ u), e2, GeneralLinearForms.Proofs₂.GodementJacquetComparison.ind_l hb l M (fun u hu => hM u (hl hu))]

theorem characterAt_trivial (u : Pl k) : IsUnramifiedWithValueAt (1 : (Ad k)ˣ →* ℂ) u 1 := by
  intro t j _
  simp

theorem pinf_comp_inv_mul_of_pinf_eq_one (d : (Ad k)ˣ) (hd : pinf d.val = 1) (y : Fin (n * n) → Ad k) : (pinf ∘ fun i => (d⁻¹).val * y i) = pinf ∘ y := by
  have h1 : pinf (d⁻¹).val = 1 := by
    have : pinf (d⁻¹).val * pinf d.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    rwa [hd, mul_one] at this
  funext i; simp [h1]

theorem schwartzBruhat_eq_zero_of_arch_eq_zero (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ) (b : (Fin (n * n) → EE k) → ℂ) (x : Fin (n * n) → Ad k)
    (h : b (pinf ∘ x) = 0) : AdelicProductTestFunction P Ψ b x = 0 := by
  unfold AdelicProductTestFunction
  split_ifs
  · rw [h, zero_mul]
  · rfl

end GeneralLinearForms.Proofs₂.LevelPoissonSummation
