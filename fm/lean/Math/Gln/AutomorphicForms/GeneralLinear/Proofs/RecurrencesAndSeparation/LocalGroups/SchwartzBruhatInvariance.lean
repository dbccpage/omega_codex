import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.OpenStabilisers
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.UniformlyLocallyConstant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_unif (Bs : AdeleComponentProperties k) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) : ‖ϖ.val‖ < 1 ∧ 0 < ‖ϖ.val‖ := by
  refine ⟨?_, norm_pos_iff.2 ϖ.ne_zero⟩
  rw [((Bs.nrm v ϖ.val).2.1 1).1 hϖ, _root_.zpow_neg, zpow_one]
  exact inv_lt_one_of_one_lt₀ (q_gt v)

theorem schwartzBruhat_biinvariant_congruence_subgroup (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) {Ψ : Mx n (v.adicCompletion k) → ℂ} (hΨ : Ψ ∈ TsF (v.adicCompletion k) n) :
    ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ < 1 ∧ ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ x, Ψ (of.symm (κ.val * of x)) = Ψ x ∧ Ψ (of.symm (of x * κ.val)) = Ψ x := by
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨n1, n0⟩ := norm_unif Bs hϖ
  have U := uniformlyLocallyConstant_of_aux hΨ.1 hΨ.2
  obtain ⟨ε, hε, -, h1⟩ := exists_lt_eq_self_near_one_of_ul U
  obtain ⟨ε', hε', -, h2⟩ := exists_lt_eq_self_near_one_of_ul (ul_comp_transpose U)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (lt_min hε hε') n1
  refine ⟨ϖ.val ^ (m + 1), pow_ne_zero _ ϖ.ne_zero, ?_, fun κ hκ x => ⟨?_, ?_⟩⟩
  · rw [norm_pow]; exact pow_lt_one₀ n0.le n1 (by omega)
  · have le : ‖ϖ.val ^ (m + 1)‖ ≤ ε := by
      rw [norm_pow, pow_succ]
      exact (mul_le_of_le_one_right (pow_nonneg n0.le _) n1.le).trans (hm.le.trans (min_le_left _ _))
    exact congrFun (h1 κ ((C.ko v κ).1 hκ.1) fun a b => (hκ.2 a b).trans le) x
  · have le : ‖ϖ.val ^ (m + 1)‖ ≤ ε' := by
      rw [norm_pow, pow_succ]
      exact (mul_le_of_le_one_right (pow_nonneg n0.le _) n1.le).trans (hm.le.trans (min_le_right _ _))
    let κt : GL (Fin n) (v.adicCompletion k) := ⟨κ.valᵀ, κ.invᵀ, by rw [← Matrix.transpose_mul, κ.inv_val, Matrix.transpose_one], by rw [← Matrix.transpose_mul, κ.val_inv, Matrix.transpose_one]⟩
    have := congrFun (h2 κt (fun a b => ⟨((C.ko v κ).1 hκ.1 b a).1, ((C.ko v κ).1 hκ.1 b a).2⟩) fun a b => by
      have := (hκ.2 b a).trans le
      have e : (κt.val - 1) a b = (κ.val - 1) b a := by
        show κ.val b a - (1 : Matrix (Fin n) (Fin n) _) a b = κ.val b a - (1 : Matrix (Fin n) (Fin n) _) b a
        rw [Matrix.one_apply, Matrix.one_apply]; simp only [eq_comm]
      rw [e]; exact this) (fun a b => x b a)
    have e1 : (fun a b => (κt.val * of fun a b => x b a : Matrix (Fin n) (Fin n) _) b a) = of.symm (of x * κ.val) := by
      funext a b
      show (κ.valᵀ * (of x)ᵀ) b a = (of x * κ.val) a b
      rw [← Matrix.transpose_mul]; rfl
    have : Ψ (fun a b => (κt.val * of fun a b => x b a : Matrix (Fin n) (Fin n) _) b a) = Ψ x := this
    rw [e1] at this
    exact this

end GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance
