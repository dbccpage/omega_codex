import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
private theorem pick (N : ℕ) (X : Type) (t : Finset X) (a : Fin N → X → ℂ) (h : ∀ μ : Fin N → ℂ, (∀ x ∈ t, ∑ i, μ i * a i x = 0) → μ = 0) :
    ∃ y : Fin N → X, (∀ j, y j ∈ t) ∧ (Matrix.of fun i j => a i (y j)).det ≠ 0 := by
  let v : t → Fin N → ℂ := fun x i => a i x
  have hs : Submodule.span ℂ (Set.range v) = ⊤ := by
    by_contra hc
    obtain ⟨φ, h0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hc)
    have := h (fun i => φ fun j => if i = j then 1 else 0) fun x hx => by
      have := hφ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
      simpa [v, mul_comm] using this
    refine h0 (LinearMap.ext fun w => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_eq_zero fun i _ => by rw [show (φ fun j => if i = j then 1 else 0) = 0 from congrFun this i, smul_zero]
  obtain ⟨κ, b, hb, hsp, hli⟩ := exists_linearIndependent' ℂ v
  let B := Module.Basis.mk hli (hsp.trans hs).ge
  let e : Fin N ≃ κ := (Pi.basisFun ℂ (Fin N)).indexEquiv B
  refine ⟨fun j => b (e j), fun j => (b (e j)).2, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  exact hli.comp e e.injective
theorem gram_holds : Gram := by
  intro N X s t a Q ε hQ hε hN hts h1 h2
  have main : ∀ μ : Fin N → ℂ, Q * ∑ i, ‖μ i‖ ^ 2 ≤ 2 * ∑ x ∈ t, ‖∑ i, μ i * a i x‖ ^ 2 := by
    intro μ
    set m := ∑ i, ‖μ i‖ ^ 2 with hm
    have m0 : 0 ≤ m := by positivity
    have hA : ∑ x ∈ s \ t, ‖∑ i, μ i * a i x‖ ^ 2 ≤ m * (N * (ε * Q)) := by
      calc _ ≤ ∑ x ∈ s \ t, m * ∑ i, ‖a i x‖ ^ 2 := Finset.sum_le_sum fun x _ => by
            refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖μ i‖) fun i => ‖a i x‖)
            gcongr
            exact (norm_sum_le _ _).trans (by simp)
        _ ≤ _ := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            gcongr
            exact (Finset.sum_le_card_nsmul _ _ _ fun i _ => (h1 i).2).trans (by simp)
    have hB : ∑ x ∈ s, ‖∑ i, μ i * a i x‖ ^ 2 =
        ∑ i, ∑ j, (μ i * (starRingEnd ℂ) (μ j) * ∑ x ∈ s, a i x * (starRingEnd ℂ) (a j x)).re := by
      simp_rw [← Complex.re_sum, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    have hC : ∀ i j, (if i = j then Q * ‖μ i‖ ^ 2 else 0) - ε * Q * (‖μ i‖ * ‖μ j‖) ≤
        (μ i * (starRingEnd ℂ) (μ j) * ∑ x ∈ s, a i x * (starRingEnd ℂ) (a j x)).re := by
      intro i j
      split_ifs with e
      · subst e
        simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
        nlinarith [(h1 i).1, sq_nonneg ‖μ i‖]
      · refine le_trans ?_ (neg_le_of_abs_le (Complex.abs_re_le_norm _))
        rw [zero_sub, neg_le_neg_iff, norm_mul, norm_mul, Complex.norm_conj, mul_comm]
        gcongr
        exact h2 i j e
    have hD : Q * m - ε * Q * (∑ i, ‖μ i‖) ^ 2 ≤ ∑ x ∈ s, ‖∑ i, μ i * a i x‖ ^ 2 := by
      rw [hB]
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hC i j)
      rw [sq (∑ i, _), Finset.sum_mul_sum]
      simp [Finset.mul_sum, hm]
    have hE : (∑ i, ‖μ i‖) ^ 2 ≤ N * m := by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖μ i‖)
    rw [← Finset.sum_sdiff hts] at hD
    have := mul_le_mul_of_nonneg_left hE (mul_nonneg hε hQ.le)
    have := mul_le_mul_of_nonneg_left hN.le (mul_nonneg hQ.le m0)
    nlinarith
  refine ⟨pick N X t a fun μ hμ => ?_, main⟩
  have := main μ
  rw [Finset.sum_eq_zero (s := t) fun x hx => by rw [hμ x hx]; simp, mul_zero] at this
  have h0 : ∑ i, ‖μ i‖ ^ 2 = 0 := le_antisymm (by by_contra c; nlinarith [mul_pos hQ (not_le.1 c)]) (by positivity)
  funext i
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h0 i (Finset.mem_univ i)
end PadicSections.G.FunctionFieldLanglands
