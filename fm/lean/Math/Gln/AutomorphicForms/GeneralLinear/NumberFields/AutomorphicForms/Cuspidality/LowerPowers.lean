import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.TensorFactorReduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CommutantCriterion
open Matrix Finset
open LanglandsGroupTheory.Statement (symmetric exterior)
open LanglandsGroupTheory.Forms (tensorPower)
open Equiv (Perm)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted
namespace Ten
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ}
theorem uni_diag' (U : UnitaryMatrixGroup₂ n) : ∃ (V : ComplexSquareMatrix₅ n) (l : Fin n → ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ U.val = V * diagonal l * Vᴴ ∧ ∀ i, l i * star (l i) = 1 := by
  obtain ⟨V, l, v1, v2, e⟩ := uni_diag U
  refine ⟨V, l, v1, v2, e, fun i => ?_⟩
  have h : Vᴴ * (U.val * U.valᴴ * V) = 1 := by rw [show U.val * U.valᴴ = 1 from U.2.2, one_mul, v1]
  have v : ∀ M, Vᴴ * (V * M) = M := fun M => by rw [← mul_assoc, v1, one_mul]
  simp only [e, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, v, v1, mul_one, diagonal_conjTranspose, diagonal_mul_diagonal] at h
  simpa using congrFun₂ h i i
theorem effective_powerCharacter_param (b k) (ρ : Param Γ n) : Eff (pw b k ρ) := by
  obtain ⟨e, σ, -, -, -, t, -⟩ := exists_param_range_proj b k ρ
  exact ⟨e, (unitaryGroup _ ℂ).subtype.comp σ.toMonoidHom, continuous_subtype_val.comp σ.continuous, fun g => (σ g).2, congrFun t⟩
theorem pw_eq_det_mul_star_pw {j k : ℕ} (h : j + k = n) (ρ : Param Γ n) (g) : pw false k ρ g = (ρ g).val.det * star (pw false j ρ g) := by
  obtain ⟨V, l, v1, v2, e, u⟩ := uni_diag' (ρ g)
  have d : (ρ g).val.det = ∏ i, l i := by rw [e, det_mul_comm, ← mul_assoc, v1, one_mul, det_diagonal]
  show (exterior k _).sum = _ * star (exterior j _).sum
  rw [d, e, roots_conj v1, sum_exterior, sum_exterior, star_sum, mul_sum]
  refine sum_nbij' compl compl ?_ ?_ (by simp) (by simp) fun a _ => ?_
  · simp only [mem_powersetCard_univ, card_compl, Fintype.card_fin]; omega
  · simp only [mem_powersetCard_univ, card_compl, Fintype.card_fin]; omega
  · rw [← prod_mul_prod_compl a, star_prod, mul_assoc, ← prod_mul_distrib]; simp only [u, prod_const_one, mul_one]
theorem irred_dual {j k : ℕ} (h : j + k = n) (ρ : Param Γ n) (i : Irred (pw false j ρ)) : Irred (pw false k ρ) := by
  refine ⟨effective_powerCharacter_param .., ?_⟩
  convert i.2 using 1
  ext g
  have := (det_of_mem_unitary (ρ g).2).2
  simp only [Pi.mul_apply, Pi.star_apply, pw_eq_det_mul_star_pw h, star_mul', star_star]
  linear_combination (pw false j ρ g * star (pw false j ρ g)) * this
theorem down_one (t : St_tensor) (ρ : Param Γ n) (hn : 0 < n) (b k) (hb : b = false → 2 * k < n) (i : Irred (pw b (k + 1) ρ)) : Irred (pw b k ρ) := by
  rw [(t.2 Γ n ρ hn b _).2] at i ⊢
  refine ⟨fun e => by have := hb e; omega, fun A hA => ?_⟩
  cases k with
  | zero =>
    refine ⟨A default default, ?_⟩
    have : A = A default default • 1 := by ext s t; simp [Subsingleton.elim s default, Subsingleton.elim t default]
    rw [this]; simp [proj_proj]
  | succ k =>
    obtain ⟨c, hc⟩ := i.2 (pre 1 A) fun g => by rw [tensorPower_succ_eq_pre, Commute, SemiconjBy, pre_mul, pre_mul, (hA g).eq, mul_one, one_mul]
    refine ⟨c, sub_eq_zero.1 (down_zero hn hb ?_ ?_ ?_)⟩
    · rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_smul_comm, proj_proj]
    · rw [sub_mul, mul_assoc, smul_mul_assoc, proj_proj]
    · have : pre 1 (proj b _ n * A * proj b _ n) = pre 1 (proj b _ n) * pre 1 A * pre 1 (proj b _ n) := by simp only [pre_mul, mul_one]
      rw [map_sub, map_smul, this, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, proj_Q, mul_assoc, Q_proj, hc, mul_smul_comm, proj_Q, smul_mul_assoc, proj_proj, sub_self]
end Ten
open Ten

theorem s_down (_c : St_char) (t : St_tensor) : St_down := by
  refine fun Γ _ _ n ρ hn => ⟨?_, fun j k h => irred_dual h ρ⟩
  have key : ∀ b j k, j ≤ k → (b = false → 2 * k ≤ n) → Irred (pw b k ρ) → Irred (pw b j ρ) := fun b j k h => by
    induction h with
    | refl => exact fun _ i => i
    | step _ ih => exact fun hb i => ih (fun e => by have := hb e; omega) (down_one t ρ hn b _ (fun e => by have := hb e; omega) i)
  intro b j k h hb i
  by_cases c : b = false → 2 * k ≤ n
  · exact key b j k h c i
  · obtain ⟨rfl, c⟩ := Classical.not_imp.1 c
    have := hb rfl
    exact key false j (n - k) (by omega) (fun _ => by omega) (irred_dual (by omega) ρ i)
end GeneralLinearForms.Cuspidal
