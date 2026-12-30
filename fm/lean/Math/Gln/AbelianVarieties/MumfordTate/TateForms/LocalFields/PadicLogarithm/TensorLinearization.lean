import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicLogarithm.ProductApproximation

namespace MumfordTateTateForms

open IsUltrametricDist

variable {n : ℕ} {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]

theorem clog_ev_one (w : (J → Fin n) → ℚ_[p]) : ev w (1 : Matrix (Fin n) (Fin n) ℚ_[p]) = w := by
  funext I
  unfold ev
  simp only [Matrix.one_apply]
  rw [Finset.sum_eq_single I]
  · simp
  · intro i _ hi
    obtain ⟨s, hs⟩ : ∃ s, i s ≠ I s := by
      by_contra h; push_neg at h; exact hi (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), mul_zero]
  · simp

theorem clog_ev_mul (w : (J → Fin n) → ℚ_[p]) (A B : Matrix (Fin n) (Fin n) ℚ_[p]) :
    ev (ev w A) B = ev w (A * B) := by
  funext I
  unfold ev
  simp only [Matrix.mul_apply]
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

theorem clog_ev_add (w w' : (J → Fin n) → ℚ_[p]) (A : Matrix (Fin n) (Fin n) ℚ_[p]) :
    ev (w + w') A = ev w A + ev w' A := by
  funext I; simp only [ev, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem clog_ev_smul (c : ℚ_[p]) (w : (J → Fin n) → ℚ_[p]) (A : Matrix (Fin n) (Fin n) ℚ_[p]) :
    ev (c • w) A = c • ev w A := by
  funext I; simp only [ev, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem clog_ev_sub (w w' : (J → Fin n) → ℚ_[p]) (A : Matrix (Fin n) (Fin n) ℚ_[p]) :
    ev (w - w') A = ev w A - ev w' A := by
  funext I; simp only [ev, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

noncomputable def clogEv (J : Type) [Fintype J] [DecidableEq J] (A : Matrix (Fin n) (Fin n) ℚ_[p]) :
    Module.End ℚ_[p] ((J → Fin n) → ℚ_[p]) where
  toFun w := ev w A
  map_add' w w' := clog_ev_add w w' A
  map_smul' c w := clog_ev_smul c w A

theorem clog_ev_pow (w : (J → Fin n) → ℚ_[p]) (A : Matrix (Fin n) (Fin n) ℚ_[p]) (m : ℕ) :
    ((clogEv J A) ^ m) w = ev w (A ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, clog_ev_one]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ]
    exact clog_ev_mul w (A ^ m) A

theorem clog_sum_update (g : (J → Fin n) → ℚ_[p]) (I : J → Fin n) (s : J) :
    ∑ i, (if (∀ t ∈ Finset.univ.erase s, i t = I t) then g i else 0)
      = ∑ a, g (Function.update I s a) := by
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun i : J → Fin n => ∀ t ∈ Finset.univ.erase s, i t = I t)
      = Finset.univ.image (Function.update I s) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase,
      ne_eq, and_true]
    constructor
    · intro h
      refine ⟨i s, funext fun t => ?_⟩
      by_cases hts : t = s
      · subst hts; simp
      · rw [Function.update_of_ne hts]; exact (h t hts).symm
    · rintro ⟨a, rfl⟩ t hts
      rw [Function.update_of_ne hts]
  rw [h, Finset.sum_image fun x _ y _ hxy => Function.update_injective I s hxy]

theorem clog_ev_approx (w : (J → Fin n) → ℚ_[p]) {E : Matrix (Fin n) (Fin n) ℚ_[p]} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hE : entriesNormLe₂ ε E) (I : J → Fin n) :
    ‖ev w (1 + E) I - w I - der E w I‖ ≤ ‖w‖ * ε ^ 2 ∧ ‖ev w (1 + E) I - w I‖ ≤ ‖w‖ * ε := by
  set a : (J → Fin n) → J → ℚ_[p] := fun i s => (1 + E) (i s) (I s) with ha_def
  set b : (J → Fin n) → J → ℚ_[p] := fun i s => (1 : Matrix (Fin n) (Fin n) ℚ_[p]) (i s) (I s)
    with hb_def
  have hb : ∀ i s, ‖b i s‖ ≤ 1 := fun i s => entriesNormLe_one _ _
  have ha : ∀ i s, ‖a i s‖ ≤ 1 := fun i s => entriesNormLe_add entriesNormLe_one (entriesNormLe_mono hε1 hE) _ _
  have hab' : ∀ i s, a i s - b i s = E (i s) (I s) := fun i s => by
    simp only [a, b, Matrix.add_apply, add_sub_cancel_left]
  have hab : ∀ i s, ‖a i s - b i s‖ ≤ ε := fun i s => by rw [hab']; exact hE _ _
  have hw1 : w I = ∑ i, w i * ∏ s, b i s := by
    have := congrFun (clog_ev_one w) I
    rw [← this]; rfl
  have hev : ev w (1 + E) I = ∑ i, w i * ∏ s, a i s := rfl
  have hprod : ∀ i s, ∏ t ∈ Finset.univ.erase s, b i t
      = if (∀ t ∈ Finset.univ.erase s, i t = I t) then 1 else 0 := by
    intro i s
    split_ifs with hC
    · exact Finset.prod_eq_one fun t ht => by simp [b, Matrix.one_apply, hC t ht]
    · push_neg at hC
      obtain ⟨t, ht, hne⟩ := hC
      exact Finset.prod_eq_zero ht (by simp [b, Matrix.one_apply, hne])
  have hder : der E w I = ∑ i, w i * ∑ s, (a i s - b i s) * ∏ t ∈ Finset.univ.erase s, b i t := by
    calc der E w I = ∑ s, ∑ a', w (Function.update I s a') * E a' (I s) := rfl
      _ = ∑ s, ∑ i, (if (∀ t ∈ Finset.univ.erase s, i t = I t)
            then w i * E (i s) (I s) else 0) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have := clog_sum_update (fun i => w i * E (i s) (I s)) I s
          simp only [Function.update_self] at this
          exact this.symm
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hab', hprod]
          split_ifs <;> ring
  constructor
  · rw [hev, hw1, hder, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [← mul_sub, ← mul_sub, norm_mul]
    exact mul_le_mul (norm_le_pi_norm w i)
      (clog_prod_approx _ (a i) (b i) hε0 (ha i) (hb i) (hab i)) (norm_nonneg _) (norm_nonneg _)
  · rw [hev, hw1, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [← mul_sub, norm_mul]
    refine mul_le_mul (norm_le_pi_norm w i) ?_ (norm_nonneg _) (norm_nonneg _)
    have h1 := clog_prod_approx Finset.univ (a i) (b i) hε0 (ha i) (hb i) (hab i)
    have h2 := clog_D_bound Finset.univ (a i) (b i) hε0 (hb i) (hab i)
    rw [← sub_add_cancel (∏ s, a i s - ∏ s, b i s)
      (∑ s, (a i s - b i s) * ∏ t ∈ Finset.univ.erase s, b i t)]
    refine (norm_add_le_max _ _).trans (max_le (h1.trans ?_) h2)
    nlinarith

end MumfordTateTateForms
