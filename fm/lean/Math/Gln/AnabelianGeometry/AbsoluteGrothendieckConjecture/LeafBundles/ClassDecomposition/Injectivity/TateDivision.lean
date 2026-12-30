import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.RestrictionToLine

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open Finsupp MvPowerSeries Filter

noncomputable section

variable {R : Type*} [NormedField R] {e : ℕ}

def noEarlierVariable (J : Fin (e + 1) →₀ ℕ) (l : Fin e) : Prop := ∀ l' : Fin e, l' < l → J l'.succ = 0

instance (J : Fin (e + 1) →₀ ℕ) (l : Fin e) : Decidable (noEarlierVariable J l) := by
  unfold noEarlierVariable; infer_instance

def quotientByFirstVariable (f : MvPowerSeries (Fin (e + 1)) R) (l : Fin e) : MvPowerSeries (Fin (e + 1)) R :=
  fun J => if noEarlierVariable J l then coeff (J + single l.succ 1) f else 0

theorem quotientByFirstVariable_coeff (f : MvPowerSeries (Fin (e + 1)) R) (l : Fin e) (J : Fin (e + 1) →₀ ℕ) :
    coeff J (quotientByFirstVariable f l) = if noEarlierVariable J l then coeff (J + single l.succ 1) f else 0 := rfl

theorem noEarlierVariable_sub (I : Fin (e + 1) →₀ ℕ) (l : Fin e) :
    noEarlierVariable (I - single l.succ 1) l ↔ noEarlierVariable I l := by
  unfold noEarlierVariable
  refine forall_congr' fun l' => imp_congr_right fun hl => ?_
  have hne : l'.succ ≠ l.succ := fun h => (ne_of_lt hl) (Fin.succ_injective _ h)
  rw [tsub_apply, single_apply, if_neg hne.symm, tsub_zero]

theorem coeff_X_mul_quo (f : MvPowerSeries (Fin (e + 1)) R) (l : Fin e) (I : Fin (e + 1) →₀ ℕ) :
    coeff I (X l.succ * quotientByFirstVariable f l) = if I l.succ ≠ 0 ∧ noEarlierVariable I l then coeff I f else 0 := by
  classical
  rw [X_def, coeff_monomial_mul]
  by_cases h1 : single l.succ 1 ≤ I
  · have hI : I l.succ ≠ 0 := by
      have := h1 l.succ
      rw [single_eq_same] at this
      omega
    rw [if_pos h1, one_mul, quotientByFirstVariable_coeff, tsub_add_cancel_of_le h1]
    simp only [noEarlierVariable_sub, hI, ne_eq, not_false_eq_true, true_and]
  · have hI : I l.succ = 0 := by
      by_contra h
      apply h1
      intro i
      rw [single_apply]
      split_ifs with hi
      · subst hi; omega
      · exact Nat.zero_le _
    rw [if_neg h1]
    simp [hI]

theorem eq_sum_X_mul_quotientByFirstVariable (f : MvPowerSeries (Fin (e + 1)) R) (h0 : coordLineRestriction (0 : Fin (e + 1)) f = 0) :
    f = ∑ l, X l.succ * quotientByFirstVariable f l := by
  classical
  ext I
  rw [map_sum]
  simp_rw [coeff_X_mul_quo]
  by_cases hex : ∃ l : Fin e, I l.succ ≠ 0
  · have hne : (Finset.univ.filter fun l : Fin e => I l.succ ≠ 0).Nonempty := by
      obtain ⟨l, hl⟩ := hex
      exact ⟨l, by simp [hl]⟩
    set l0 := (Finset.univ.filter fun l : Fin e => I l.succ ≠ 0).min' hne
    have hl0 : I l0.succ ≠ 0 := by
      have := Finset.min'_mem _ hne
      simpa using this
    have hmin : ∀ l', I l'.succ ≠ 0 → l0 ≤ l' := fun l' hl' =>
      Finset.min'_le _ _ (by simp [hl'])
    have hfirst : noEarlierVariable I l0 := by
      intro l' hl'
      by_contra h
      exact absurd (hmin l' h) (not_le.2 hl')
    rw [Finset.sum_eq_single l0]
    · rw [if_pos ⟨hl0, hfirst⟩]
    · intro l _ hl
      rw [if_neg]
      rintro ⟨hI, hf⟩
      have h1 := hmin l hI
      exact hl0 (hf l0 (lt_of_le_of_ne h1 (Ne.symm hl)))
    · intro h; exact absurd (Finset.mem_univ l0) h
  · push Not at hex
    rw [Finset.sum_eq_zero fun l _ => if_neg fun h => h.1 (hex l)]
    have hI : I = single 0 (I 0) := by
      ext i
      refine Fin.cases ?_ (fun l => ?_) i
      · simp
      · rw [hex l, single_apply, if_neg (Fin.succ_ne_zero l).symm]
    have := congrArg (PowerSeries.coeff (I 0)) h0
    rw [coordLineRestriction_coeff, ← hI] at this
    rw [this]
    exact map_zero _

theorem prod_pow_add_single (c : Fin (e + 1) → ℝ) (J : Fin (e + 1) →₀ ℕ) (i : Fin (e + 1)) :
    (J + single i 1).prod (c · ^ ·) = J.prod (c · ^ ·) * c i := by
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  simp [Finsupp.prod_single_index]

theorem finsupp_prod_pow_nonneg (c : Fin (e + 1) → ℝ) (hc : ∀ i, 0 ≤ c i) (J : Fin (e + 1) →₀ ℕ) :
    0 ≤ J.prod (c · ^ ·) :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hc i) _

theorem quotientByFirstVariable_restricted (c : Fin (e + 1) → ℝ) (hc : ∀ i, 0 < c i)
    {f : MvPowerSeries (Fin (e + 1)) R} (hf : IsRestricted c f) (l : Fin e) :
    IsRestricted c (quotientByFirstVariable f l) := by
  classical
  unfold IsRestricted at hf ⊢
  have hcl := hc l.succ
  have ht : Tendsto (fun J : Fin (e + 1) →₀ ℕ =>
      ‖coeff (J + single l.succ 1) f‖ * (J + single l.succ 1).prod (c · ^ ·) / c l.succ) cofinite (nhds 0) := by
    have h1 := hf.comp ((add_left_injective (single l.succ 1)).tendsto_cofinite)
    simpa using h1.div_const (c l.succ)
  refine squeeze_zero (fun J => mul_nonneg (norm_nonneg _)
    (finsupp_prod_pow_nonneg c (fun i => (hc i).le) J)) (fun J => ?_) ht
  rw [prod_pow_add_single, quotientByFirstVariable_coeff]
  have hp := finsupp_prod_pow_nonneg c (fun i => (hc i).le) J
  rw [mul_div_assoc, mul_div_cancel_right₀ _ hcl.ne']
  have key : ‖(if noEarlierVariable J l then coeff (J + single l.succ 1) f else 0)‖ ≤
      ‖coeff (J + single l.succ 1) f‖ := by
    split_ifs <;> simp
  exact mul_le_mul_of_nonneg_right key hp

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
