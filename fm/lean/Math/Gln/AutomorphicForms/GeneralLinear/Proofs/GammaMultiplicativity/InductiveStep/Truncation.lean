import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.LowerBlockEmbedding
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.CharacterMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.SchwartzBruhatInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem localLevel_mono₂ {H : Type} [Group H] {j : GL (Fin n) (v.adicCompletion k) →* H} {t t' : v.adicCompletion k} {Φ : H → ℂ} (h : HasLevelAlong v j t Φ) (ht : ‖t'‖ ≤ ‖t‖) : HasLevelAlong v j t' Φ :=
  fun κ hκ g => h κ ⟨hκ.1, fun a b => (hκ.2 a b).trans ht⟩ g

theorem ent_le (M : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (a b) : ‖M a b‖ ≤ ∑ a, ∑ b, ‖M a b‖ :=
  (Finset.single_le_sum (f := fun b => ‖M a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖M a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))

theorem conj_kl' (Bs : AdeleComponentProperties k) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (g : GL (Fin n) (v.adicCompletion k)) {t : v.adicCompletion k} (ht : t ≠ 0) :
    ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ ‖t'‖ < 1 ∧ ‖t'‖ ≤ ‖t‖ ∧ ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t', g⁻¹ * κ * g ∈ PrincipalCongruenceSubgroup₉ v n t := by
  obtain ⟨w1, w0⟩ := GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance.norm_unif Bs hϖ
  obtain ⟨A, A0, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ a b, ‖g⁻¹.val a b‖ ≤ A := ⟨_, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, ent_le _⟩
  obtain ⟨B, B0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ a b, ‖g.val a b‖ ≤ B := ⟨_, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, ent_le _⟩
  have m0 : 0 < min 1 ‖t‖ := lt_min one_pos (norm_pos_iff.2 ht)
  have d0 : 0 < A * B + 1 := add_pos_of_nonneg_of_pos (mul_nonneg A0 B0) one_pos
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos m0 d0) w1
  have e1 : ‖(ϖ.val ^ (N + 1))‖ ≤ min 1 ‖t‖ / (A * B + 1) := by
    rw [norm_pow, pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg w0.le _) w1.le).trans hN.le
  have e0 : ‖(ϖ.val ^ (N + 1))‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ w0.le w1 (by omega)
  have e2 : min 1 ‖t‖ / (A * B + 1) ≤ min 1 ‖t‖ := div_le_self m0.le (by nlinarith [mul_nonneg A0 B0])
  have e3 : A * ‖(ϖ.val ^ (N + 1))‖ * B ≤ min 1 ‖t‖ := by
    have : ‖(ϖ.val ^ (N + 1))‖ * (A * B + 1) ≤ min 1 ‖t‖ := (le_div_iff₀ d0).1 e1
    nlinarith [norm_nonneg (ϖ.val ^ (N + 1))]
  refine ⟨ϖ.val ^ (N + 1), pow_ne_zero _ ϖ.ne_zero, e0, (e1.trans e2).trans (min_le_right _ _), fun κ hκ => ?_⟩
  have key : ∀ X : Matrix (Fin n) (Fin n) (v.adicCompletion k), (∀ a b, ‖X a b‖ ≤ ‖(ϖ.val ^ (N + 1))‖) → ∀ a b, ‖(g⁻¹.val * X * g.val) a b‖ ≤ min 1 ‖t‖ := fun X hX a b =>
    (mul_bd _ _ _ _ (mul_nonneg A0 (norm_nonneg _)) B0 (mul_bd _ _ _ _ A0 (norm_nonneg _) hA hX) hB a b).trans e3
  refine kl_of Bs t _ (min 1 ‖t‖) (min_le_left _ _) (min_le_right _ _) ?_ ?_
  · have e : (g⁻¹ * κ * g).val - 1 = g⁻¹.val * (κ.val - 1) * g.val := by
      rw [mul_sub, sub_mul, mul_one, ← Units.val_mul g⁻¹ g, inv_mul_cancel]; rfl
    rw [e]; exact key _ hκ.2
  · have e : (g⁻¹ * κ * g)⁻¹.val - 1 = g⁻¹.val * (κ⁻¹.val - 1) * g.val := by
      rw [mul_sub, sub_mul, mul_one, ← Units.val_mul g⁻¹ g, inv_mul_cancel]
      have : (g⁻¹ * κ * g)⁻¹ = g⁻¹ * κ⁻¹ * g := by group
      rw [this]; rfl
    rw [e]; exact key _ (kl_inv Bs _ κ hκ)

theorem lo_kl (Bs : AdeleComponentProperties k) {i l : ℕ} (h : i + l = n) {t : v.adicCompletion k} {κ : GL (Fin l) (v.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v l t) (ht : ‖t‖ ≤ 1) : lo h κ ∈ PrincipalCongruenceSubgroup₉ v n t := by
  have key : ∀ X : GL (Fin l) (v.adicCompletion k), (∀ a b, ‖(X.val - 1) a b‖ ≤ ‖t‖) → ∀ a b, ‖((lo h X).val - 1) a b‖ ≤ ‖t‖ := by
    intro X hX a b
    rw [Matrix.sub_apply, lo_val]
    split_ifs with h1 h2
    · have := hX ⟨a.val - i, by omega⟩ ⟨b.val - i, by omega⟩
      rw [Matrix.sub_apply] at this
      have e : (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b = (1 : Matrix (Fin l) (Fin l) (v.adicCompletion k)) ⟨a.val - i, by omega⟩ ⟨b.val - i, by omega⟩ := by
        simp only [Matrix.one_apply, Fin.ext_iff]
        congr 1; apply propext; omega
      rw [e]; exact this
    · subst h2; simp
    · simp [Matrix.one_apply_ne h2]
  refine kl_of Bs t _ ‖t‖ ht le_rfl (key κ hκ.2) ?_
  rw [← lo_inv]; exact key _ (kl_inv Bs _ κ hκ)

theorem trunc (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} {Φ : GL (Fin n) (v.adicCompletion k) → ℂ} (hΦ : HasLevelAlong v (MonoidHom.id _) t Φ) (S : Finset (GL (Fin n) (v.adicCompletion k))) :
    ∃ (Φ' : GL (Fin n) (v.adicCompletion k) → ℂ) (c : ℝ), HasLevelAlong v (MonoidHom.id _) t Φ' ∧ (∀ y, ‖Φ' y‖ ≤ c) ∧ ∀ s ∈ S, Φ' s = Φ s := by
  refine ⟨fun y => if ∃ s ∈ S, s⁻¹ * y ∈ KlS Bs C v t then Φ y else 0, ∑ s ∈ S, ‖Φ s‖, ?_, ?_, ?_⟩
  · intro κ hκ g
    have e : (∃ s ∈ S, s⁻¹ * (g * (MonoidHom.id _) κ) ∈ KlS Bs C v t) ↔ ∃ s ∈ S, s⁻¹ * g ∈ KlS Bs C v t := by
      refine exists_congr fun s => and_congr_right fun _ => ?_
      rw [← mul_assoc]
      exact (KlS Bs C v t).mul_mem_cancel_right hκ
    simp only [e, hΦ κ hκ g]
  · intro y
    dsimp only
    split_ifs with h1
    · obtain ⟨s, hs, h2⟩ := h1
      have : Φ y = Φ s := by
        have := hΦ _ h2 s
        simpa using this
      rw [this]
      exact Finset.single_le_sum (f := fun s => ‖Φ s‖) (fun _ _ => norm_nonneg _) hs
    · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · intro s hs
    exact if_pos ⟨s, hs, by rw [inv_mul_cancel]; exact one_mem _⟩

end GeneralLinearForms.Proofs₂.GammaInductiveStep
