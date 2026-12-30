import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.ResiduesOfPairs

open Filter Complex Set
open scoped ComplexConjugate Classical NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductShiftBound

theorem key {ι κ : Type} (Q : ι → ℝ) (hQ : ∀ p, 1 < Q p) (hP : GeneralLinearForms.DirichletAnalysis.DirichletSeriesPoleRules Q) (hmean : GeneralLinearForms.DirichletAnalysis.St_mean)
    (W : ι → ℝ) (hW : ∀ p, 0 ≤ W p) (U : κ → ι → ℂ) (E : κ → κ → Prop) (hE : ∀ e, E e e)
    (h1 : ∀ e e', GeneralLinearForms.DirichletAnalysis.PoleOn Q (Ici 1) (fun p => U e p * conj (U e' p) * W p) (if E e e' then 1 else 0))
    (Cc D : ι → ℂ) (aD : ℂ) (h2 : GeneralLinearForms.DirichletAnalysis.PoleOn Q (Ici 1) (fun p => D p * conj (D p) * W p) aD)
    (m : Multiset (ℝ × κ)) (h3 : ∀ p, W p ≠ 0 → Cc p * D p = (m.map fun x => ((Q p ^ x.1 : ℝ) : ℂ) * U x.2 p).sum)
    (n l : ℝ) (h4 : ∀ p, W p ≠ 0 → ‖Cc p‖ ≤ n * Q p ^ l) :
    ∀ x ∈ m, x.1 ≤ l := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀, hlt⟩ := hcon
  have hm : m ≠ 0 := fun h => by simp [h] at hx₀
  obtain ⟨xs, hxs, hmax⟩ := Multiset.exists_max_image Prod.fst hm
  obtain ⟨Y, hY⟩ : ∃ Y, Y = xs.1 := ⟨_, rfl⟩
  rw [← hY] at hmax
  have hYl : l < Y := lt_of_lt_of_le hlt (hmax x₀ hx₀)
  have hsumP := hP.sum _ (m ×ˢ m) (Ici 1) _ _ (pairs Q hP W U E h1 m Y hmax)
  have hDP := hP.smul _ _ _ ((n : ℂ) ^ 2) (hP.down _ _ (2 * (Y - l)) (by linarith) h2)
  have hG := hP.add _ _ _ _ _ hDP (hP.smul _ _ _ (-1) hsumP)
  have hq : ∀ p, 0 < Q p := fun p => lt_trans zero_lt_one (hQ p)
  have hRnn : ∀ p, 0 ≤ (n ^ 2 * Q p ^ (-(2 * (Y - l))) * ‖D p‖ ^ 2 - Q p ^ (-(2 * Y)) * ‖Cc p * D p‖ ^ 2) * W p := by
    intro p
    by_cases hw : W p = 0
    · rw [hw, mul_zero]
    have hb : ‖Cc p‖ ^ 2 ≤ (n * Q p ^ l) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h4 p hw) 2
    have e : -(2 * (Y - l)) = -(2 * Y) + l + l := by ring
    rw [e, Real.rpow_add (hq p), Real.rpow_add (hq p), norm_mul]
    have hy : 0 ≤ Q p ^ (-(2 * Y)) := Real.rpow_nonneg (hq p).le _
    have e2 : (n ^ 2 * (Q p ^ (-(2 * Y)) * Q p ^ l * Q p ^ l) * ‖D p‖ ^ 2 - Q p ^ (-(2 * Y)) * (‖Cc p‖ * ‖D p‖) ^ 2) * W p
        = Q p ^ (-(2 * Y)) * ‖D p‖ ^ 2 * ((n * Q p ^ l) ^ 2 - ‖Cc p‖ ^ 2) * W p := by ring
    rw [e2]
    apply mul_nonneg _ (hW p)
    apply mul_nonneg (mul_nonneg hy (by positivity))
    linarith

  have hpt : ∀ p, (n : ℂ) ^ 2 * (((Q p ^ (-(2 * (Y - l))) : ℝ) : ℂ) * (D p * conj (D p) * W p)) +
      -1 * ((m ×ˢ m).map fun x => ((Q p ^ (x.1.1 + x.2.1 - 2 * Y) : ℝ) : ℂ) * (U x.1.2 p * conj (U x.2.2 p) * W p)).sum
      = ((((n ^ 2 * Q p ^ (-(2 * (Y - l))) * ‖D p‖ ^ 2 - Q p ^ (-(2 * Y)) * ‖Cc p * D p‖ ^ 2) * W p).toNNReal : ℝ) : ℂ) := by
    intro p
    rw [Real.coe_toNNReal _ (hRnn p)]
    by_cases hw : W p = 0
    · simp [hw]
    have e1 : (Cc p * D p) * conj (Cc p * D p) = ((m ×ˢ m).map fun x =>
        ((Q p ^ x.1.1 : ℝ) : ℂ) * ((Q p ^ x.2.1 : ℝ) : ℂ) * (U x.1.2 p * conj (U x.2.2 p))).sum := by
      rw [h3 p hw, map_multiset_sum, Multiset.map_map, psum]
      apply congrArg
      apply Multiset.map_congr rfl
      intro x _
      simp only [Function.comp, map_mul, Complex.conj_ofReal]
      ring
    have e2 : ((m ×ˢ m).map fun x => ((Q p ^ (x.1.1 + x.2.1 - 2 * Y) : ℝ) : ℂ) * (U x.1.2 p * conj (U x.2.2 p) * W p)).sum
        = ((Q p ^ (-(2 * Y)) : ℝ) : ℂ) * (W p : ℂ) * ((Cc p * D p) * conj (Cc p * D p)) := by
      rw [e1, ← Multiset.sum_map_mul_left]
      apply congrArg
      apply Multiset.map_congr rfl
      intro x _
      have : Q p ^ (x.1.1 + x.2.1 - 2 * Y) = Q p ^ x.1.1 * Q p ^ x.2.1 * Q p ^ (-(2 * Y)) := by
        rw [sub_eq_add_neg, Real.rpow_add (hq p), Real.rpow_add (hq p)]
      rw [this]
      push_cast
      ring
    rw [e2, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hG' := poleOn_congr Q (Ici 1) _ _ _ hG hpt
  obtain ⟨r, hr, -⟩ := hmean ι Q _ _ hQ hG'
  have hK : ((m ×ˢ m).map fun x => (Nf E Y x : ℂ)).sum = (((m ×ˢ m).map (Nf E Y)).sum : ℕ) := by
    rw [Nat.cast_multiset_sum, Multiset.map_map]
    rfl
  rw [hK] at hr
  have hK1 : 1 ≤ ((m ×ˢ m).map (Nf E Y)).sum := by
    have hmem : Nf E Y (xs, xs) ∈ (m ×ˢ m).map (Nf E Y) :=
      Multiset.mem_map_of_mem _ (Multiset.mem_product.2 ⟨hxs, hxs⟩)
    have h1' : Nf E Y (xs, xs) = 1 := by
      have : ¬ (xs.1 + xs.1 - 2 * Y < 0) := by rw [hY]; linarith
      simp [Nf, this, hE]
    have := Multiset.le_sum_of_mem hmem
    omega
  obtain ⟨K, hKdef⟩ : ∃ K, K = ((m ×ˢ m).map (Nf E Y)).sum := ⟨_, rfl⟩
  rw [← hKdef] at hr hK1
  have hr2 : ((r : ℝ) : ℂ) = ((-(K : ℝ) : ℝ) : ℂ) := by
    rw [hr]
    push_cast
    ring
  have hre : (r : ℝ) = -(K : ℝ) := by exact_mod_cast hr2
  have : (0 : ℝ) ≤ r := r.2
  have hK2 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  linarith

end GeneralLinearForms.Proofs₂.EulerProductShiftBound
