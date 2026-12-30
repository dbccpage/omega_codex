import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Characters.LocalComponent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.CuspFormsOnGL1
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co (blockScalar_mul)

variable {k : Type} [Field k] [NumberField k]
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance

theorem small (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k 1) {φ : G k 1 → ℂ} (hc : Continuous φ) {χ : (Ad k)ˣ →* ℂ} (hχ : ∀ y g, φ (g * y) = χ (GeneralLinearGroup.det y) * φ g) {g₀ : G k 1} (hg₀ : φ g₀ ≠ 0)
    (l : Pl k) : ∃ t : l.adicCompletion k, t ≠ 0 ∧ ∀ x : (l.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ l x = 1 := by
  have hU : {y : G k 1 | ‖φ (g₀ * y) / φ g₀ - 1‖ < 1 / 2} ∈ 𝓝 (1 : G k 1) := by
    refine (isOpen_lt (((hc.comp (continuous_const.mul continuous_id)).div_const _).sub continuous_const).norm continuous_const).mem_nhds ?_
    show ‖φ (g₀ * 1) / φ g₀ - 1‖ < 1 / 2
    rw [mul_one, div_self hg₀, sub_self, norm_zero]; norm_num
  obtain ⟨ε, M, ε0, hM, hN⟩ := C.nhd _ hU {l}
  obtain ⟨ϖ, hϖ⟩ := unif_ex l
  obtain ⟨p1, p0⟩ := norm_unif Bs hϖ
  have M0 : pv l M.val ≠ 0 := (M.isUnit.map (pv l)).ne_zero
  have M1 : ‖pv l M.val‖ ≤ 1 := hM.2.1 l
  have tle : ‖pv l M.val * ϖ.val‖ ≤ ‖pv l M.val‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) p1.le
  have tlt : ‖pv l M.val * ϖ.val‖ < 1 := by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right M1 (norm_nonneg _) p1
  refine ⟨pv l M.val * ϖ.val, mul_ne_zero M0 ϖ.ne_zero, fun x hx => no_small fun m => ?_⟩
  have h1 := pow_near Bs tlt hx m
  have h2 : ‖(x ^ m).val - 1‖ ≤ ‖pv l M.val * ϖ.val‖ := by rw [Units.val_pow_eq_pow_val]; exact h1
  have h3 : (finitePlaceEmbedding l (blockScalarDiagonal 1 (x ^ m)) : G k 1) ∈ {y : G k 1 | ‖φ (g₀ * y) / φ g₀ - 1‖ < 1 / 2} := hN _ (near_singleton_local_scalar_GL1 Bs C l ε0 M (norm_one_of Bs (h2.trans_lt tlt)) (h2.trans tle))
  have h4 : ‖φ (g₀ * finitePlaceEmbedding l (blockScalarDiagonal 1 (x ^ m))) / φ g₀ - 1‖ < 1 / 2 := h3
  rw [hχ, mul_div_cancel_right₀ _ hg₀] at h4
  rw [← localCharacter_pow]
  exact h4.le

theorem partialScalar_one_pow {R : Type} [CommRing R] {n : ℕ} (x : Rˣ) (m : ℕ) : (blockScalarDiagonal 1 x : GL (Fin n) R) ^ m = blockScalarDiagonal 1 (x ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, dia_one_one_eq_one]
  | succ m ih => rw [pow_succ, pow_succ, ih, blockScalar_mul]

theorem fin_ord (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k 1) {χ : (Ad k)ˣ →* ℂ} (l : Pl k) (hK : IsCompact (KO l 1 : Set (GL (Fin 1) (l.adicCompletion k)))) {t : l.adicCompletion k} (ht : t ≠ 0)
    (h : ∀ x : (l.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ l x = 1) : ∃ d : ℕ, 0 < d ∧ ∀ x : (l.adicCompletion k)ˣ, ‖x.val‖ = 1 → cu χ l x ^ d = 1 := by
  refine ⟨(KlS Bs C l t).relIndex (KO l 1), Nat.pos_of_ne_zero (congruenceSubgroup_relIndex_ne_zero Bs C l ht hK), fun x hx => ?_⟩
  have hκ : (blockScalarDiagonal 1 x : GL (Fin 1) (l.adicCompletion k)) ∈ KO l 1 := blockScalar_mem_integralGL Bs C ((val_one Bs _).2 hx)
  haveI : ((KlS Bs C l t).subgroupOf (KO l 1)).Normal := ⟨fun n hn g => by
    have : g * n * g⁻¹ = n := by rw [show g * n = n * g from Subtype.ext (comm1 _ _), mul_inv_cancel_right]
    rw [this]; exact hn⟩
  have hp := Subgroup.pow_index_mem ((KlS Bs C l t).subgroupOf (KO l 1)) ⟨_, hκ⟩
  rw [Subgroup.mem_subgroupOf] at hp
  have hp' : (blockScalarDiagonal 1 x : GL (Fin 1) (l.adicCompletion k)) ^ (KlS Bs C l t).relIndex (KO l 1) ∈ PrincipalCongruenceSubgroup₉ l 1 t := hp
  rw [partialScalar_one_pow] at hp'
  rw [← localCharacter_pow]
  exact h _ (hp'.2 0 0)

end GeneralLinearForms.Proofs₂.CuspFormsOnGL1
