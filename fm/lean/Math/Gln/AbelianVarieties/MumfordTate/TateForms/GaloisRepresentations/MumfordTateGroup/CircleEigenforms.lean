import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem submodule_le_of_aut_stable_of_rat_mem {I : Type} [Fintype I] (V : Submodule ℂ (I → ℂ))
    (hV : ∀ σ : ℂ ≃+* ℂ, ∀ v ∈ V, (fun i => σ (v i)) ∈ V) {U : Submodule ℂ (I → ℂ)}
    (hU : ∀ y : I → ℚ, (fun i => (y i : ℂ)) ∈ V → (fun i => (y i : ℂ)) ∈ U) : V ≤ U := by
  classical
  have A : ∀ (k : ℕ) (v : I → ℂ), v ∈ V → v ≠ 0 → (Finset.univ.filter fun i => v i ≠ 0).card = k →
      ∃ y : I → ℚ, (fun i => (y i : ℂ)) ∈ V ∧ (∃ i, y i = 1) ∧ ∀ i, v i = 0 → y i = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv h0 hk
      obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
      have ha : v a ≠ 0 := ha
      have hu : (v a)⁻¹ • v ∈ V := V.smul_mem _ hv
      by_cases h : ∀ σ : ℂ ≃+* ℂ, (fun i => σ (((v a)⁻¹ • v) i)) - (v a)⁻¹ • v = 0
      · have : ∀ i, ∃ y : ℚ, (y : ℂ) = ((v a)⁻¹ • v) i := fun i =>
          fixed_mem (F := ℚ) fun γ => sub_eq_zero.1 (congrFun (h γ.toRingEquiv) i)
        choose y hy using this
        refine ⟨y, by rw [funext hy]; exact hu, ⟨a, ?_⟩, fun i hi => ?_⟩
        · have := hy a
          rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ha] at this
          exact_mod_cast this
        · have := hy i
          rw [Pi.smul_apply, hi, smul_zero] at this
          exact_mod_cast this
      · push Not at h
        obtain ⟨σ, hσ⟩ := h
        have z : ∀ i, v i = 0 → ((fun i => σ (((v a)⁻¹ • v) i)) - (v a)⁻¹ • v) i = 0 :=
          fun i hi => by simp [hi]
        obtain ⟨y, h1, h2, h3⟩ := ih _ (by
          rw [← hk]
          refine Finset.card_lt_card ⟨fun i hi => ?_, fun hh => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact fun e => hi (z i e)
          · have := hh (show a ∈ _ by simpa using ha)
            refine (Finset.mem_filter.1 this).2 ?_
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ha, map_one,
              sub_self]) _ (V.sub_mem (hV σ _ hu) hu) hσ rfl
        exact ⟨y, h1, h2, fun i hi => h3 i (z i hi)⟩
  have B : ∀ (k : ℕ) (v : I → ℂ), v ∈ V → (Finset.univ.filter fun i => v i ≠ 0).card = k →
      v ∈ U := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv hk
      by_cases h0 : v = 0
      · rw [h0]; exact U.zero_mem
      obtain ⟨y, h1, ⟨a, h2⟩, h3⟩ := A _ v hv h0 rfl
      have ha : v a ≠ 0 := fun e => by simpa [h2] using h3 a e
      have := ih _ (by
        rw [← hk]
        refine Finset.card_lt_card ⟨fun i hi => ?_, fun hh => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact fun e => hi (by simp [e, h3 i e])
        · have := hh (show a ∈ _ by simpa using ha)
          simp [h2] at this) (v - v a • fun i => (y i : ℂ)) (V.sub_mem hv (V.smul_mem _ h1)) rfl
      simpa using U.add_mem this (U.smul_mem (v a) (hU y h1))
  exact fun v hv => B _ v hv rfl

variable {J : Type} [Fintype J] [DecidableEq J]

theorem hasDerivAt_ev_der {M : ℝ → Mat ℝ n} {ξ : Mat ℝ n} (h0 : M 0 = 1)
    (h : ∀ a b, HasDerivAt (fun t => M t a b) (ξ a b) 0) (e : Ten ℝ J n) (I : J → Fin n) :
    HasDerivAt (fun t => ev e (M t) I) (der ξ e I) 0 := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun (i : J → Fin n) _ =>
    (HasDerivAt.fun_finset_prod (u := Finset.univ) fun (s : J) _ => h (i s) (I s)).const_mul (e i)
  refine this.congr_deriv ?_
  simp only [Finset.mul_sum, h0, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  symm
  refine Finset.sum_of_injOn (fun a => Function.update I s a)
    (fun a _ b _ k => Function.update_injective I s k) (fun _ _ => Finset.mem_univ _)
    (fun i _ hi => ?_) (fun a _ => ?_)
  · have : ∃ t, t ≠ s ∧ i t ≠ I t := by
      by_contra k
      push Not at k
      refine hi ⟨i s, by simp, funext fun t => ?_⟩
      by_cases ht : t = s
      · simp [ht]
      · simp [Function.update_of_ne ht, k t ht]
    obtain ⟨t, h1, h2⟩ := this
    rw [Finset.prod_eq_zero (i := t) (by simp [h1]) (by simp [Matrix.one_apply_ne h2])]
    simp
  · rw [Finset.prod_eq_one fun t ht => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht), Matrix.one_apply_eq]]
    simp

theorem ev_smul_tensor {S : Type} [CommRing S] (c : S) (e : Ten S J n) (T : Mat S n) :
    ev (c • e) T = c • ev e T := by
  obtain ⟨L, hL⟩ := exists_evLin (J := J) T
  rw [← hL, ← hL, map_smul]

theorem even_card_and_der_eq_zero_of_circle_eigenform {ξ : Mat ℝ n} (hξ : ξ * ξ = -1) {e : Ten ℝ J n} (he : e ≠ 0)
    (h : ∀ a b : ℝ, (a, b) ≠ 0 → ∃ c : ℝ, ev e (a • 1 + b • ξ) = c • e) :
    Even (Fintype.card J) ∧ der ξ e = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 he
  have ha : e a ≠ 0 := ha
  constructor
  · obtain ⟨c, hc⟩ := h 0 1 (by simp)
    simp only [zero_smul, one_smul, zero_add] at hc
    have := ev_mul e ξ ξ
    rw [hc, ev_smul_tensor, hc, hξ, ← neg_one_smul ℝ (1 : Mat ℝ n), ev_smul_right, ev_one,
      smul_smul] at this
    have := mul_right_cancel₀ ha (congrFun this a)
    by_contra k
    rw [(Nat.not_even_iff_odd.1 k).neg_one_pow] at this
    nlinarith [mul_self_nonneg c]
  let M : ℝ → Mat ℝ n := fun t => Real.cos t • 1 + Real.sin t • ξ
  have h0 : M 0 = 1 := by simp [M]
  have hd : ∀ i j, HasDerivAt (fun t => M t i j) (ξ i j) 0 := fun i j => by
    have := ((Real.hasDerivAt_cos 0).mul_const ((1 : Mat ℝ n) i j)).add
      ((Real.hasDerivAt_sin 0).mul_const (ξ i j))
    refine this.congr_deriv (by simp)
  have mul : ∀ s t, M s * M t = M (s + t) := fun s t => by
    simp only [M, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hξ,
      Real.cos_add, Real.sin_add]
    module
  have : ∀ t, ∃ c : ℝ, ev e (M t) = c • e := fun t => h _ _ fun k => by
    have := Real.cos_sq_add_sin_sq t
    rw [Prod.mk_eq_zero] at k
    simp [k.1, k.2] at this
  choose c hc using this
  have cpow : ∀ (t) (m : ℕ), ev e (M (m * t)) = c t ^ m • e := fun t m => by
    induction m with
    | zero => simp [h0, ev_one]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← mul, ← ev_mul, ih, ev_smul_tensor, hc, smul_smul, pow_succ]
  have bd : ∀ t, nm (M t) ≤ nm (1 : Mat ℝ n) + nm ξ := fun t =>
    (nm_add _ _).trans (add_le_add
      ((nm_smul _ _).trans (mul_le_of_le_one_left (matrixNorm_nonneg₅ _) (Real.abs_cos_le_one t)))
      ((nm_smul _ _).trans (mul_le_of_le_one_left (matrixNorm_nonneg₅ _) (Real.abs_sin_le_one t))))
  have le : ∀ t, c t ≤ 1 := fun t => by
    by_contra k
    push Not at k
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((nm (1 : Mat ℝ n) + nm ξ) ^ Fintype.card J) k
    have h1 := norm_ev_le e (M (m * t))
    rw [cpow, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm] at h1
    have h2 := le_of_mul_le_mul_left h1 (norm_pos_iff.2 he)
    exact absurd (h2.trans (pow_le_pow_left₀ (matrixNorm_nonneg₅ _) (bd _) _)) (not_le.2 hm)
  have c0 : c 0 = 1 := by
    have := congrFun (hc 0) a
    rw [h0, ev_one] at this
    exact (mul_right_cancel₀ ha ((one_mul _).trans this)).symm
  have dc : HasDerivAt c (der ξ e a / e a) 0 := by
    have := (hasDerivAt_ev_der h0 hd e a).div_const (e a)
    simpa [hc, mul_div_cancel_right₀ _ ha] using this
  have z : der ξ e a / e a = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => c0 ▸ le t) dc
  funext I
  have h1 := hasDerivAt_ev_der h0 hd e I
  simp only [hc, Pi.smul_apply, smul_eq_mul] at h1
  have := h1.unique (dc.mul_const (e I))
  rw [this, z, zero_mul]; rfl

end MumfordTateTateForms
