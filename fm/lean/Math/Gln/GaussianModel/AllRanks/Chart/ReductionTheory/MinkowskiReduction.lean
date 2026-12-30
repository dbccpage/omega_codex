import Gln.GaussianModel.AllRanks.Chart.ReductionTheory.QuadraticForms

noncomputable section

namespace Grand.Tube

open Matrix Submodule Set
open scoped InnerProductSpace

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {j : ℕ} {a b : Fin j → V}

theorem independent_of_span (h : LinearIndependent ℝ b) (e : span ℤ (range a) = span ℤ (range b)) : LinearIndependent ℝ a := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank] at h ⊢
  rwa [← span_span_of_tower ℤ, e, span_span_of_tower]

theorem exists_le_norm (h : LinearIndependent ℝ b) : ∃ δ > 0, ∀ x ∈ span ℤ (range b), x ≠ 0 → δ ≤ ‖x‖ := by
  obtain ⟨K, k, hK⟩ := (Fintype.linearCombination ℝ b).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 h.fintypeLinearCombination_injective)
  refine ⟨K⁻¹, by positivity, fun x hx z => ?_⟩
  obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hx
  obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by contrapose! z; simp [z]
  have a := hK.le_mul_norm (map_zero _) (pt t)
  have c : (1 : ℝ) ≤ ‖pt t i‖ := by rw [pt_apply, Real.norm_eq_abs]; exact_mod_cast Int.one_le_abs hi
  simp only [Fintype.linearCombination_apply, pt_apply, Int.cast_smul_eq_zsmul] at a
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  exact (c.trans (norm_le_pi_norm _ i)).trans a

theorem exists_short_basis {b : Fin (j + 1) → V} (h : LinearIndependent ℝ b) : ∃ a : Fin (j + 1) → V,
    span ℤ (range a) = span ℤ (range b) ∧
    ∀ a' : Fin (j + 1) → V, span ℤ (range a') = span ℤ (range b) → ∀ i, 3 * ‖a 0‖ ≤ 4 * ‖a' i‖ := by
  obtain ⟨δ, d, hδ⟩ := exists_le_norm h
  let S := {a : Fin (j + 1) → V // span ℤ (range a) = span ℤ (range b)}
  have : Nonempty S := ⟨⟨b, rfl⟩⟩
  have l (a : S) : δ ≤ ‖a.1 0‖ := hδ _ (a.2.le (subset_span (mem_range_self 0))) ((independent_of_span h a.2).ne_zero 0)
  obtain ⟨a, ha⟩ := exists_lt_of_ciInf_lt (f := fun a : S => ‖a.1 0‖) (b := 4 / 3 * ⨅ a : S, ‖a.1 0‖) (by linarith [le_ciInf l])
  refine ⟨a.1, a.2, fun a' e i => ?_⟩
  have := ciInf_le (f := fun a : S => ‖a.1 0‖) ⟨δ, forall_mem_range.2 l⟩
    ⟨a' ∘ Equiv.swap 0 i, by rwa [(Equiv.surjective _).range_comp]⟩
  simp only [Function.comp_apply, Equiv.swap_apply_left] at this
  linarith

variable (V j) in
theorem exists_reduced_basis : ∃ C ≥ 0, ∀ b : Fin j → V, LinearIndependent ℝ b → ∃ a : Fin j → V,
    span ℤ (range a) = span ℤ (range b) ∧ ∀ (t : Fin j → ℝ) i, ‖t i • a i‖ ≤ C * ‖∑ k, t k • a k‖ := by
  induction j with
  | zero => exact ⟨0, le_rfl, fun b _ => ⟨b, rfl, fun _ i => i.elim0⟩⟩
  | succ j ih => ?_
  obtain ⟨C, c, ih⟩ := ih
  refine ⟨1 + (j + 1) * (3 * C), by positivity, fun b hb => ?_⟩
  obtain ⟨a, ha, short⟩ := exists_short_basis hb
  have ia := independent_of_span hb ha
  rw [← ha] at short ⊢
  obtain ⟨P, P0, Ple, Peq⟩ : ∃ P : V →ₗ[ℝ] V, P (a 0) = 0 ∧ (∀ x, ‖P x‖ ≤ ‖x‖) ∧ ∀ x, ∃ s : ℝ, s • a 0 = x - P x := by
    refine ⟨(ℝ ∙ a 0)ᗮ.starProjection.toLinearMap, ?_, fun x => norm_starProjection_apply_le _ x, fun x => ?_⟩
    · exact starProjection_orthogonal_apply_eq_zero (mem_span_singleton_self _)
    · exact mem_span_singleton.1 (by simp)
  obtain ⟨w, hw, red⟩ := ih (fun i => P (a i.succ)) <| Fintype.linearIndependent_iff.2 fun t ht i => by
    obtain ⟨s, hs⟩ := Peq (∑ i, t i • a i.succ)
    simp only [map_sum, map_smul, ht, sub_zero] at hs
    exact Fintype.linearIndependent_iff.1 ia (Fin.cons (-s) t) (by simp [Fin.sum_univ_succ, hs]) i.succ
  have mem (i) : a i ∈ span ℤ (range a) := subset_span (mem_range_self i)
  have lift (i) : ∃ x ∈ span ℤ (range a), P x = w i ∧ ‖x‖ ≤ ‖w i‖ + ‖a 0‖ / 2 := by
    obtain ⟨t, ht⟩ := (mem_span_range_iff_exists_fun ℤ).1 (hw ▸ subset_span (mem_range_self i) : w i ∈ span ℤ (range fun i : Fin j => P (a i.succ)))
    have e : P (∑ i, t i • a i.succ) = w i := by simpa using ht
    obtain ⟨s, hs⟩ := Peq (∑ i, t i • a i.succ)
    refine ⟨∑ i, t i • a i.succ - round s • a 0, sub_mem (sum_mem fun i _ => smul_mem _ _ (mem _)) (smul_mem _ _ (mem 0)),
      by rw [map_sub, e, map_zsmul, P0]; simp, ?_⟩
    rw [show ∑ i, t i • a i.succ - round s • a 0 = w i + (s - round s) • a 0 by rw [sub_smul, hs, e, Int.cast_smul_eq_zsmul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]; nlinarith [abs_sub_round s, norm_nonneg (a 0)]
  choose x xm xP xn using lift
  have sp : span ℤ (range (Fin.cons (a 0) x : Fin (j + 1) → V)) = span ℤ (range a) := by
    have mem' (i) : (Fin.cons (a 0) x : Fin (j + 1) → V) i ∈ span ℤ (range (Fin.cons (a 0) x : Fin (j + 1) → V)) :=
      subset_span (mem_range_self i)
    refine le_antisymm (span_le.2 (range_subset_iff.2 (Fin.cases (mem 0) xm))) (span_le.2 (range_subset_iff.2 (Fin.cases (mem' 0) fun i => ?_)))
    obtain ⟨t, ht⟩ := (mem_span_range_iff_exists_fun ℤ).1 (hw.ge (subset_span (mem_range_self i)))
    obtain ⟨s, hs⟩ := Peq (a i.succ - ∑ k, t k • x k)
    simp only [map_sub, map_sum, map_zsmul, xP, ht, sub_self, sub_zero] at hs
    obtain ⟨u, hu⟩ := (mem_span_range_iff_exists_fun ℤ).1 (sub_mem (mem i.succ) (sum_mem (t := .univ) fun k _ => smul_mem _ (t k) (xm k)))
    have e : (u 0 : ℝ) = s := by
      have := Fintype.linearIndependent_iffₛ.1 ia (pt u) (Pi.single 0 s) (by simp [Int.cast_smul_eq_zsmul, hu, hs]) 0
      simpa using this
    rw [← e, Int.cast_smul_eq_zsmul, eq_sub_iff_add_eq] at hs
    rw [SetLike.mem_coe, ← hs]
    exact add_mem (smul_mem _ _ (mem' 0)) (sum_mem fun k _ => smul_mem _ _ (mem' k.succ))
  refine ⟨_, sp, fun t => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  generalize hy : t 0 • a 0 + ∑ k : Fin j, t k.succ • x k = y
  have key (i : Fin j) : ‖t i.succ • x i‖ ≤ 3 * C * ‖y‖ := by
    have p := Ple y
    nth_rw 1 [← hy] at p
    simp only [map_add, map_smul, map_sum, P0, xP, smul_zero, zero_add] at p
    have r := (red (fun i => t i.succ) i).trans (mul_le_mul_of_nonneg_left p c)
    have s := short _ sp i.succ
    rw [Fin.cons_succ] at s
    have : ‖x i‖ ≤ 3 * ‖w i‖ := by linarith [xn i]
    rw [norm_smul] at r ⊢; nlinarith [norm_nonneg (t i.succ)]
  have n1 : 0 ≤ 3 * C * ‖y‖ := by positivity
  refine Fin.cases ?_ fun i => ?_
  · have s := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul .univ _ _ fun i _ => key i)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    rw [Fin.cons_zero, eq_sub_of_add_eq hy]
    linarith [norm_sub_le y (∑ k : Fin j, t k.succ • x k)]
  · rw [Fin.cons_succ]; linarith [key i, norm_nonneg y, mul_nonneg j.cast_nonneg n1]

end

theorem exists_reduced (j : ℕ) : ∃ C ≥ (1 : ℝ), ∀ Q : Matrix (Fin j) (Fin j) ℝ, Q.PosDef → ∃ γ : GL (Fin j) ℤ,
    ∀ t i, ((ofInt γ.1)ᵀ * Q * ofInt γ.1) i i * t i ^ 2 ≤ C * quad ((ofInt γ.1)ᵀ * Q * ofInt γ.1) t := by
  obtain ⟨C, c, h⟩ := exists_reduced_basis (EuclideanSpace ℝ (Fin j)) j
  refine ⟨(C + 1) ^ 2, by nlinarith, fun Q hQ => ?_⟩
  obtain ⟨P, e⟩ := exists_gram hQ.posSemidef
  obtain ⟨b, hb⟩ : ∃ b : Fin j → EuclideanSpace ℝ (Fin j), ∀ t, quad Q t = ‖∑ k, t k • b k‖ ^ 2 := by
    refine ⟨fun k => WithLp.toLp 2 fun i => P i k, fun t => ?_⟩
    rw [e, quad_gram, EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, mulVec, sq, mul_comm]
  have ib : LinearIndependent ℝ b := Fintype.linearIndependent_iff.2 fun t ht i => by
    by_contra z
    simpa [hb, ht] using quad_pos hQ (t := t) (Function.ne_iff.2 ⟨i, z⟩)
  obtain ⟨a, ha, red⟩ := h b ib
  choose u hu using fun i => (mem_span_range_iff_exists_fun ℤ).1 (ha.le (subset_span (mem_range_self i)))
  choose v hv using fun i => (mem_span_range_iff_exists_fun ℤ).1 (ha.ge (subset_span (mem_range_self i)))
  have k (t : Fin j → ℝ) : ∑ k, (ofInt (of u)ᵀ *ᵥ t) k • b k = ∑ k, t k • a k := by
    simp only [← hu, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp [← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_comm]
  have inv : (of u)ᵀ * (of v)ᵀ = 1 := by
    ext i l
    have := Fintype.linearIndependent_iffₛ.1 ib (ofInt (of u)ᵀ *ᵥ pt (v l)) (pt (Pi.single l 1))
      (by rw [k, pt_single]; simp [Int.cast_smul_eq_zsmul, hv]) i
    rw [ofInt_mulVec, pt_apply, pt_apply, Int.cast_inj] at this
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply] using this
  obtain ⟨γ, hγ⟩ : ∃ γ : GL (Fin j) ℤ, γ.1 = (of u)ᵀ := ⟨⟨_, _, inv, mul_eq_one_comm.1 inv⟩, rfl⟩
  refine ⟨γ, fun t i => ?_⟩
  rw [← quad_single ((ofInt γ.1)ᵀ * Q * ofInt γ.1), hγ, quad_conj, quad_conj, hb, hb, k, k, ← mul_pow (C + 1)]
  have := pow_le_pow_left₀ (norm_nonneg _) ((red t i).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))) 2
  refine le_trans (le_of_eq ?_) this
  simp [norm_smul, mul_pow, mul_comm]

end Grand.Tube
