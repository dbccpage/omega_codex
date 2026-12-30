import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaSizeBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

section pure
variable {K : Type} [NormedField K]

theorem det_ne_zero_of_norm_sub_one_lt_one (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {n : ℕ} (X : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, ‖X i j - (1 : Matrix (Fin n) (Fin n) K) i j‖ < 1) : X.det ≠ 0 := by
  let A : Subring K :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        show ‖a * b‖ ≤ 1
        rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
      one_mem' := by show ‖(1 : K)‖ ≤ 1; simp
      add_mem' := fun {a b} ha hb => (hu a b).trans (max_le ha hb)
      zero_mem' := by show ‖(0 : K)‖ ≤ 1; simp
      neg_mem' := fun {a} ha => by show ‖-a‖ ≤ 1; rw [norm_neg]; exact ha }
  let I : Ideal A :=
    { carrier := {x | ‖x.1‖ < 1}
      add_mem' := fun {a b} ha hb => (hu a.1 b.1).trans_lt (max_lt ha hb)
      zero_mem' := by show ‖(0 : K)‖ < 1; simp
      smul_mem' := fun c x hx => by
        show ‖c.1 * x.1‖ < 1
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c.2) hx }
  have hone : ∀ i j, ‖(1 : Matrix (Fin n) (Fin n) K) i j‖ ≤ 1 := fun i j => by
    by_cases e : i = j
    · subst e; simp
    · simp [one_apply_ne e]
  have hX : ∀ i j, ‖X i j‖ ≤ 1 := fun i j => by
    have := hu (X i j - (1 : Matrix (Fin n) (Fin n) K) i j) ((1 : Matrix (Fin n) (Fin n) K) i j)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (h i j).le (hone i j))
  let X' : Matrix (Fin n) (Fin n) A := of fun i j => ⟨X i j, hX i j⟩
  have e1 : X'.map (Ideal.Quotient.mk I) = 1 := by
    ext i j
    rw [map_apply]
    have : (1 : Matrix (Fin n) (Fin n) (A ⧸ I)) i j = Ideal.Quotient.mk I ((1 : Matrix (Fin n) (Fin n) A) i j) := by
      by_cases e : i = j
      · subst e; simp
      · simp [one_apply_ne e]
    rw [this, Ideal.Quotient.eq]
    show ‖(X' i j - (1 : Matrix (Fin n) (Fin n) A) i j).1‖ < 1
    have e2 : (X' i j - (1 : Matrix (Fin n) (Fin n) A) i j).1 = X i j - (1 : Matrix (Fin n) (Fin n) K) i j := by
      by_cases e : i = j
      · subst e; simp [X']
      · simp [one_apply_ne e, X']
    rw [e2]; exact h i j
  have e3 : Ideal.Quotient.mk I X'.det = Ideal.Quotient.mk I 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, e1, det_one, map_one]
  rw [Ideal.Quotient.eq] at e3
  have e4 : ‖(X'.det - 1 : A).1‖ < 1 := e3
  have e5 : (X'.det : A).1 = X.det := by
    have := RingHom.map_det A.subtype X'
    rw [RingHom.mapMatrix_apply] at this
    have e6 : X'.map A.subtype = X := by ext i j; rfl
    rw [e6] at this; exact this
  intro h0
  have : (X'.det - 1 : A).1 = -1 := by
    show (X'.det : A).1 - 1 = -1
    rw [e5, h0]; ring
  rw [this, norm_neg, norm_one] at e4
  exact lt_irrefl _ e4

theorem det_ne (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {n : ℕ} (X : Matrix (Fin n) (Fin n) K) (c : K)
    (h : ∀ i j, ‖X i j - c * (1 : Matrix (Fin n) (Fin n) K) i j‖ < ‖c‖) : X.det ≠ 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  have hc : c ≠ 0 := by
    intro e
    have := h ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, Nat.pos_of_ne_zero hn⟩
    rw [e, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  have h1 := det_ne_zero_of_norm_sub_one_lt_one hu (c⁻¹ • X) fun i j => by
    have : (c⁻¹ • X) i j - (1 : Matrix (Fin n) (Fin n) K) i j = c⁻¹ * (X i j - c * (1 : Matrix (Fin n) (Fin n) K) i j) := by
      rw [Matrix.smul_apply, smul_eq_mul]; field_simp
    rw [this, norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 hc), mul_one]
    exact h i j
  intro e
  apply h1
  rw [det_smul, e, mul_zero]

theorem dec {E : Type} [SeminormedAddCommGroup E] {m P : ℕ} (u : Fin m → E) (R t C : ℝ) (hR : ∀ i, ‖u i‖ ≤ R)
    (h : t * (1 + R) ^ (P * m) ≤ C) (ht : 0 ≤ t) : t ≤ C * ∏ i, ((1 + ‖u i‖) ^ P)⁻¹ := by
  have h1 : ∏ i, (1 + ‖u i‖) ^ P ≤ (1 + R) ^ (P * m) := by
    calc ∏ i, (1 + ‖u i‖) ^ P ≤ ∏ _i : Fin m, (1 + R) ^ P :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
            pow_le_pow_left₀ (by positivity) (by linarith [hR i]) _
      _ = (1 + R) ^ (P * m) := by simp [pow_mul]
  have h2 : 0 < ∏ i, (1 + ‖u i‖) ^ P := Finset.prod_pos fun i _ => by positivity
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ h2]
  exact (mul_le_mul_of_nonneg_left h1 ht).trans h
end pure

theorem vec_pair {R : Type} {n : ℕ} (x : Matrix (Fin n) (Fin n) R) (i j : Fin n) : MatrixZetaIntegrals.vec x (finProdFinEquiv (i, j)) = x i j := by
  have := finProdFinEquiv.symm_apply_apply (i, j)
  have h1 : (finProdFinEquiv (i, j)).divNat = i := congrArg Prod.fst this
  have h2 : (finProdFinEquiv (i, j)).modNat = j := congrArg Prod.snd this
  unfold MatrixZetaIntegrals.vec; rw [h1, h2]

end GeneralLinearForms.Proofs₂.MatrixZetaSizeBound
