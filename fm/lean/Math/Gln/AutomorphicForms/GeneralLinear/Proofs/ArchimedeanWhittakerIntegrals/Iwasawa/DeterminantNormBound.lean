import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantAdjugateBound
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem det_bd (M : Matrix (Fin n) (Fin n) 𝕜) (D : ℝ) (hD : ∀ a b, ‖M a b‖ ≤ D) :
    ‖M.det‖ ≤ (n.factorial : ℝ) * D ^ n := by
  have := Matrix.det_le (A := M) (abv := NormedField.toAbsoluteValue 𝕜) (x := D) hD
  have h2 : ‖M.det‖ ≤ (Fintype.card (Fin n)).factorial • D ^ Fintype.card (Fin n) := this
  simpa using h2

theorem adj_bd (M : Matrix (Fin n) (Fin n) 𝕜) (N : ℝ) (hN : ∀ a b, ‖M a b‖ ≤ N) (a b : Fin n) :
    ‖M.adjugate a b‖ ≤ (n.factorial : ℝ) * (1 + N) ^ n := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN a b)
  rw [Matrix.adjugate_apply]
  refine det_bd _ _ fun c e => ?_
  by_cases h : c = b
  · subst h
    rw [Matrix.updateRow_self]
    by_cases h2 : e = a
    · subst h2; simp [hN0]
    · rw [Pi.single_eq_of_ne h2]; simp; positivity
  · rw [Matrix.updateRow_ne h]
    linarith [hN c e]

theorem inv_le (u : ℝ) (hu : 0 ≤ u) (d : ℕ) (hd : 0 < d) : u ≤ 1 + u ^ d := by
  rcases le_total u 1 with h | h
  · have := pow_nonneg hu d; linarith
  · have := le_self_pow₀ h hd.ne'; linarith

theorem realDegree_pos₆ : 0 < dd 𝕜 := by
  have : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
  exact Module.finrank_pos

theorem bn (x : GL (Fin n) 𝕜) :
    HasEntriesBoundedBy ((n.factorial : ℝ) * ((1 + ‖(fun a b => x.val a b : Mx n 𝕜)‖) * (1 + (md (dt x).val)⁻¹)) ^ (n + 1)) x := by
  set N := ‖(fun a b => x.val a b : Mx n 𝕜)‖ with hNd
  set m := (md (dt x).val)⁻¹ with hmd
  have hN0 : 0 ≤ N := norm_nonneg _
  have hm0 : 0 ≤ m := inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
  have hN : ∀ a b, ‖x.val a b‖ ≤ N := fun a b =>
    (norm_le_pi_norm ((fun a b => x.val a b : Mx n 𝕜) a) b).trans (norm_le_pi_norm (fun a b => x.val a b : Mx n 𝕜) a)
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hP1 : 1 + N ≤ (1 + N) * (1 + m) := le_mul_of_one_le_right (by positivity) (by linarith)
  have hP2 : 1 + m ≤ (1 + N) * (1 + m) := le_mul_of_one_le_left (by positivity) (by linarith)
  have hP : 1 ≤ (1 + N) * (1 + m) := by linarith
  intro a b
  constructor
  · calc ‖x.val a b‖ ≤ (1 + N) * (1 + m) := by linarith [hN a b]
      _ ≤ ((1 + N) * (1 + m)) ^ (n + 1) := le_self_pow₀ hP (Nat.succ_ne_zero n)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hf
  · have e1 : x.inv a b = (x.val.det)⁻¹ * x.val.adjugate a b := by
      have : x.inv = (x.val)⁻¹ := Matrix.coe_units_inv x
      rw [this, Matrix.inv_def, Ring.inverse_eq_inv']
      rfl
    have e2 : ‖(x.val.det)⁻¹‖ ≤ 1 + m := by
      rw [norm_inv]
      have := inv_le ‖x.val.det‖⁻¹ (inv_nonneg.mpr (norm_nonneg _)) (dd 𝕜) realDegree_pos₆
      rw [inv_pow] at this
      exact this
    rw [e1, norm_mul]
    calc ‖(x.val.det)⁻¹‖ * ‖x.val.adjugate a b‖ ≤ (1 + m) * ((n.factorial : ℝ) * (1 + N) ^ n) :=
          mul_le_mul e2 (adj_bd _ N hN a b) (norm_nonneg _) (by positivity)
      _ ≤ ((1 + N) * (1 + m)) * ((n.factorial : ℝ) * ((1 + N) * (1 + m)) ^ n) :=
          mul_le_mul hP2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hP1 n) (by positivity))
            (by positivity) (by positivity)
      _ = _ := by ring

theorem main : ModerateGrowthTranslateBound := by
  intro 𝕜 _ n H _ j w ⟨r, hr⟩
  refine ⟨(n + 1) * r, fun g => ?_⟩
  obtain ⟨-, B, hB⟩ := hr g
  refine ⟨B * (n.factorial : ℝ) ^ r, fun x => ?_⟩
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm0 : 0 ≤ (md (dt x).val)⁻¹ := inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
  have hP : 1 ≤ (1 + ‖(fun a b => x.val a b : Mx n 𝕜)‖) * (1 + (md (dt x).val)⁻¹) :=
    one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg (fun a b => x.val a b : Mx n 𝕜)]) (by linarith)
  have := hB x _ (one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hP)) (bn x)
  refine this.trans (le_of_eq ?_)
  rw [mul_pow, ← pow_mul]
  ring

end GeneralLinearForms.Proofs₂.DeterminantAdjugateBound
