import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CongruenceSubgroupConjugation
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → CongruenceSubgroupConjugate := by
  intro hbas hcmp k _ _ v n t y ht
  have B := hbas k
  haveI : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((B.nrm v x).2.2 y).2
  have um : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => ((B.nrm v x).2.2 y).2
  have mulB : ∀ (A A' : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (c c' : ℝ), 0 ≤ c → 0 ≤ c' → (∀ a b, ‖A a b‖ ≤ c) → (∀ a b, ‖A' a b‖ ≤ c') → ∀ a b, ‖(A * A') a b‖ ≤ c * c' := by
    intro A A' c c' hc hc' hA hA' a b
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hc') fun i _ => by
      rw [norm_mul]; exact mul_le_mul (hA a i) (hA' i b) (norm_nonneg _) hc
  have bd : ∀ A : Matrix (Fin n) (Fin n) (v.adicCompletion k), ∃ c : ℝ, 1 ≤ c ∧ ∀ a b, ‖A a b‖ ≤ c := fun A =>
    ⟨1 + ∑ a, ∑ b, ‖A a b‖, le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _), fun a b => by
      have h1 : ‖A a b‖ ≤ ∑ b, ‖A a b‖ := Finset.single_le_sum (f := fun b => ‖A a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
      have h2 : ∑ b, ‖A a b‖ ≤ ∑ a, ∑ b, ‖A a b‖ := Finset.single_le_sum (f := fun a => ∑ b, ‖A a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
      linarith⟩
  obtain ⟨c1, h1, hy⟩ := bd y.val
  obtain ⟨c2, h2, hy'⟩ := bd y⁻¹.val
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hm : 0 < min ‖t‖ 1 := lt_min hn one_pos
  have hcc : 0 < c1 * c2 := by positivity
  obtain ⟨ϖ, hϖ⟩ := exUnif v
  have hlt : ‖ϖ.val‖ < 1 := by
    by_contra h
    push_neg at h
    have := (((B.nrm v (1 : v.adicCompletion k)).2.2 ϖ.val).1).1 (by rwa [norm_one])
    rw [map_one, hϖ] at this
    exact absurd this (not_le.2 (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hm hcc) hlt
  have hs : c1 * ‖ϖ.val ^ N‖ * c2 ≤ min ‖t‖ 1 := by
    rw [norm_pow]
    have := (lt_div_iff₀ hcc).1 hN
    nlinarith
  have hs0 : ‖ϖ.val ^ N‖ ≤ min ‖t‖ 1 := by
    have p := norm_nonneg (ϖ.val ^ N)
    have : ‖ϖ.val ^ N‖ ≤ c1 * ‖ϖ.val ^ N‖ * c2 := by nlinarith [mul_nonneg p (by linarith : 0 ≤ c1 - 1), mul_nonneg (mul_nonneg (by linarith : 0 ≤ c1) p) (by linarith : 0 ≤ c2 - 1)]
    linarith
  refine ⟨ϖ.val ^ N, pow_ne_zero _ ϖ.ne_zero, le_trans hs0 (min_le_left _ _), fun κ hκ => ?_⟩
  have int : ∀ (A : Matrix (Fin n) (Fin n) (v.adicCompletion k)), (∀ a b, ‖(A - 1) a b‖ ≤ 1) → ∀ a b, ‖A a b‖ ≤ 1 := fun A hA a b => by
    have e : A a b = (A - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by simp
    rw [e]
    refine le_trans (um _ _) (max_le (hA a b) ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  have conj : ∀ A : Matrix (Fin n) (Fin n) (v.adicCompletion k), (∀ a b, ‖(A - 1) a b‖ ≤ ‖ϖ.val ^ N‖) → ∀ a b, ‖(y.val * A * y⁻¹.val - 1) a b‖ ≤ min ‖t‖ 1 := fun A hA a b => by
    have e : y.val * A * y⁻¹.val - 1 = y.val * (A - 1) * y⁻¹.val := by
      rw [mul_sub, sub_mul, mul_one, ← Units.val_mul, mul_inv_cancel]; rfl
    rw [e]
    exact le_trans (mulB _ _ _ _ (mul_nonneg (by linarith) (norm_nonneg _)) (by linarith) (mulB _ _ _ _ (by linarith) (norm_nonneg _) hy hA) hy' a b) hs
  have hκi : ∀ a b, ‖(κ⁻¹.val - 1) a b‖ ≤ ‖ϖ.val ^ N‖ := fun a b => by
    have e : κ⁻¹.val - 1 = -(κ⁻¹.val * (κ.val - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel]; simp
    rw [e, Matrix.neg_apply, norm_neg]
    have := mulB κ⁻¹.val (κ.val - 1) 1 _ zero_le_one (norm_nonneg _) (fun a b => (((hcmp k n).ko v κ).1 hκ.1 a b).2) hκ.2 a b
    rwa [one_mul] at this
  have v1 := conj κ.val hκ.2
  have v2 := conj κ⁻¹.val hκi
  refine ⟨((hcmp k n).ko v _).2 fun a b => ⟨int _ (fun a b => le_trans (v1 a b) (min_le_right _ _)) a b, ?_⟩, fun a b => le_trans (v1 a b) (min_le_left _ _)⟩
  have e : (y * κ * y⁻¹).inv = y.val * κ⁻¹.val * y⁻¹.val := by
    show ((y * κ * y⁻¹)⁻¹).val = _
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc]; rfl
  rw [e]
  exact int _ (fun a b => le_trans (v2 a b) (min_le_right _ _)) a b

end GeneralLinearForms.Proofs₂.CongruenceSubgroupConjugation
