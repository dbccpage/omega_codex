import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafBundle

namespace AbsoluteGrothendieck.W71.Ti
open MvPowerSeries Filter Topology
noncomputable section

variable {R : Type*} [CommRing R] {d : ℕ}

def firstVariableQuotient (f : MvPowerSeries (Fin d) R) (i : Fin d) : MvPowerSeries (Fin d) R :=
  fun N => if ∀ j, j < i → N j = 0 then coeff (N + Finsupp.single i 1) f else 0

theorem coeff_firstVariableQuotient (f : MvPowerSeries (Fin d) R) (i : Fin d) (N : Fin d →₀ ℕ) :
    coeff N (firstVariableQuotient f i) = if ∀ j, j < i → N j = 0 then coeff (N + Finsupp.single i 1) f else 0 :=
  rfl

theorem eq_C_add_sum_X_mul_firstVariableQuotient (f : MvPowerSeries (Fin d) R) :
    f = C (constantCoeff f) + ∑ i, X i * firstVariableQuotient f i := by
  classical
  ext M
  rw [map_add, map_sum, coeff_C]
  have hX : ∀ i, coeff M (X i * firstVariableQuotient f i) =
      if (M i ≠ 0 ∧ ∀ j, j < i → M j = 0) then coeff M f else 0 := by
    intro i
    rw [X, coeff_monomial_mul, one_mul, coeff_firstVariableQuotient]
    by_cases hi : M i = 0
    · have : ¬ Finsupp.single i 1 ≤ M := by
        rw [Finsupp.single_le_iff]
        omega
      rw [if_neg this, if_neg (fun h => h.1 hi)]
    · have hle : Finsupp.single i 1 ≤ M := by
        rw [Finsupp.single_le_iff]
        omega
      rw [if_pos hle, tsub_add_cancel_of_le hle]
      have hiff : (∀ j, j < i → (M - Finsupp.single i 1 : Fin d →₀ ℕ) j = 0) ↔
          (∀ j, j < i → M j = 0) := by
        refine forall_congr' fun j => imp_congr_right fun hj => ?_
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by omega), Nat.sub_zero]
      by_cases h : ∀ j, j < i → M j = 0
      · rw [if_pos (hiff.2 h), if_pos ⟨hi, h⟩]
      · rw [if_neg (fun h' => h (hiff.1 h')), if_neg (fun h' => h h'.2)]
  simp only [hX]
  by_cases hM : M = 0
  · subst hM
    rw [if_pos rfl, ← coeff_zero_eq_constantCoeff_apply]
    simp
  · rw [if_neg hM, zero_add]
    have hne : (Finset.univ.filter fun j : Fin d => M j ≠ 0).Nonempty := by
      by_contra h
      apply hM
      ext j
      by_contra hj
      exact h ⟨j, by simpa using hj⟩
    set i0 := (Finset.univ.filter fun j : Fin d => M j ≠ 0).min' hne with hi0
    have hi0m : M i0 ≠ 0 := by
      have := Finset.min'_mem _ hne
      rw [← hi0] at this
      simpa using this
    have hbelow : ∀ j, j < i0 → M j = 0 := by
      intro j hj
      by_contra h
      have : i0 ≤ j := Finset.min'_le _ j (by simp [h])
      exact absurd hj (not_lt.2 this)
    rw [Finset.sum_eq_single i0]
    · rw [if_pos ⟨hi0m, hbelow⟩]
    · intro i _ hne'
      rw [if_neg]
      rintro ⟨hi, hb⟩
      rcases lt_trichotomy i i0 with h | h | h
      · exact hi (hbelow i h)
      · exact hne' h
      · exact hi0m (hb i0 h)
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem part_restr {K : Type*} [NormedField K] {r : ℝ} (hr : 0 < r) {f : MvPowerSeries (Fin d) K}
    (hf : IsRestricted (fun _ => r) f) (i : Fin d) : IsRestricted (fun _ => r) (firstVariableQuotient f i) := by
  unfold IsRestricted at *
  have hP : ∀ N : Fin d →₀ ℕ, 0 ≤ N.prod (fun _ k => r ^ k) :=
    fun N => Finset.prod_nonneg fun _ _ => pow_nonneg hr.le _
  have hinj : Function.Injective fun N : Fin d →₀ ℕ => N + Finsupp.single i 1 :=
    fun a b h => add_right_cancel h
  have h1 := (hf.comp hinj.tendsto_cofinite).const_mul r⁻¹
  rw [mul_zero] at h1
  refine squeeze_zero (fun N => mul_nonneg (norm_nonneg _) (hP N)) (fun N => ?_) h1
  have hp : (N + Finsupp.single i 1).prod (fun _ k => r ^ k) = N.prod (fun _ k => r ^ k) * r := by
    rw [Finsupp.prod_add_index' (fun _ => pow_zero r) (fun _ a b => pow_add r a b)]
    simp
  simp only [Function.comp_apply, coeff_firstVariableQuotient]
  rw [hp]
  split_ifs
  · apply le_of_eq
    field_simp
  · rw [norm_zero, zero_mul]
    exact mul_nonneg (inv_nonneg.2 hr.le) (mul_nonneg (norm_nonneg _) (mul_nonneg (hP N) hr.le))

theorem norm_coeff_firstVariableQuotient_le_one {K : Type*} [NormedField K] {f : MvPowerSeries (Fin d) K}
    (hf : ∀ I, ‖coeff I f‖ ≤ 1) (i : Fin d) (I : Fin d →₀ ℕ) : ‖coeff I (firstVariableQuotient f i)‖ ≤ 1 := by
  rw [coeff_firstVariableQuotient]
  split_ifs
  · exact hf _
  · simp

end
end AbsoluteGrothendieck.W71.Ti
