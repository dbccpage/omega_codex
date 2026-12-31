import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.Defs

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

private lemma not_two_mul_intCast_eq_one_or_neg_one (m : ℤ) (h : (2 * m : ℝ) = 1 ∨ (2 * m : ℝ) = -1) : False := by
  rcases h with h | h
  · have : (2 * m : ℤ) = 1 := by exact_mod_cast h
    omega
  · have : (2 * m : ℤ) = -1 := by exact_mod_cast h
    omega

private lemma ep_is_not_pole (k : Fin 3) : ¬ Pole (ep k) := by
  intro h
  fin_cases k
  · obtain ⟨m, hm⟩ := h 1
    exact not_two_mul_intCast_eq_one_or_neg_one m (by simp [ep] at hm; first | (left; linarith) | (right; linarith))
  · obtain ⟨m, hm⟩ := h 0
    exact not_two_mul_intCast_eq_one_or_neg_one m (by simp [ep] at hm; first | (left; linarith) | (right; linarith))
  · obtain ⟨m, hm⟩ := h 0
    exact not_two_mul_intCast_eq_one_or_neg_one m (by simp [ep] at hm; first | (left; linarith) | (right; linarith))

private lemma half_period_one_zero_not_congr : ¬ (Lat 2 (ep 1 - ep 0) ∨ Lat 2 (ep 1 + ep 0)) := by
  rintro (h | h) <;> obtain ⟨m, hm⟩ := h 0 <;>
    exact not_two_mul_intCast_eq_one_or_neg_one m (by simp [ep] at hm; first | (left; linarith) | (right; linarith))

private lemma exists_lat_two_sub_ep (v : V) (h1 : Lat 1 v) (hp : ¬ Pole v) : ∃ k, Lat 2 (v - ep k) := by
  obtain ⟨a, ha⟩ := h1 0
  obtain ⟨b, hb⟩ := h1 1
  push_cast at ha hb
  rw [one_mul] at ha hb
  rcases Int.even_or_odd' a with ⟨a', ha' | ha'⟩ <;>
    rcases Int.even_or_odd' b with ⟨b', hb' | hb'⟩ <;> subst ha' hb'
  · refine ⟨0, fun c => ?_⟩
    fin_cases c
    · exact ⟨a', by simp [ep, ha]⟩
    · exact ⟨b', by simp [ep, hb]⟩
  · exact absurd (fun c => by
      fin_cases c
      · exact ⟨a', by simp [ha]⟩
      · exact ⟨b', by simp [hb]⟩) hp
  · refine ⟨1, fun c => ?_⟩
    fin_cases c
    · exact ⟨a', by simp [ep, ha]⟩
    · exact ⟨b', by simp [ep, hb]⟩
  · refine ⟨2, fun c => ?_⟩
    fin_cases c
    · exact ⟨a', by simp [ep, ha]⟩
    · exact ⟨b', by simp [ep, hb]⟩

theorem rc_surj (W : ℍ → V → ℂ) (hA : PillowcaseCoordinate W) (hB : PillowcaseLambda W) (K : Type) [Finite K] :
    Function.Surjective (PillowcaseConfigurationMap W hA K) := by
  intro m
  obtain ⟨b, rfl⟩ := Quotient.exists_rep m
  have hb : ∀ i j, b.1 i = b.1 j → i = j := fun i j h => b.2 h
  have h10 : b.1 (.inl 1) - b.1 (.inl 0) ≠ 0 := sub_ne_zero.2 fun h => by
    have := hb _ _ h; simp at this
  have h20 : b.1 (.inl 2) - b.1 (.inl 0) ≠ 0 := sub_ne_zero.2 fun h => by
    have := hb _ _ h; simp at this
  have h21 : b.1 (.inl 2) ≠ b.1 (.inl 1) := fun h => by
    have := hb _ _ h; simp at this
  set c := (b.1 (.inl 2) - b.1 (.inl 0)) / (b.1 (.inl 1) - b.1 (.inl 0)) with hcdef
  have hc0 : c ≠ 0 := div_ne_zero h20 h10
  have hc1 : c ≠ 1 := fun h => h21 (by
    rw [hcdef, div_eq_one_iff_eq h10] at h
    exact sub_left_injective h)
  obtain ⟨τ, hτ⟩ := hB.lam_surj c hc0 hc1
  have he10 : W τ (ep 1) - W τ (ep 0) ≠ 0 := sub_ne_zero.2 fun h =>
    half_period_one_zero_not_congr ((hA.eq_iff τ _ _ (ep_is_not_pole 1) (ep_is_not_pole 0)).1 h)
  set s := (W τ (ep 1) - W τ (ep 0)) / (b.1 (.inl 1) - b.1 (.inl 0)) with hsdef
  have hs : s ≠ 0 := div_ne_zero he10 h10
  set d := W τ (ep 0) - s * b.1 (.inl 0) with hddef
  have hf : ∀ k, W τ (ep k) = s * b.1 (.inl k) + d := by
    have hl : (W τ (ep 2) - W τ (ep 0)) / (W τ (ep 1) - W τ (ep 0)) = c := hτ
    have f0 : W τ (ep 0) = s * b.1 (.inl 0) + d := by simp [hddef]
    have f1 : W τ (ep 1) = s * b.1 (.inl 1) + d := by
      simp only [hsdef, hddef]
      field_simp
      ring
    have f2 : W τ (ep 2) = s * b.1 (.inl 2) + d := by
      simp only [hsdef, hddef]
      rw [hcdef, div_eq_div_iff he10 h10] at hl
      field_simp
      linear_combination hl
    intro k
    fin_cases k
    exacts [f0, f1, f2]
  choose A hAnp hAv using fun i => hA.surj τ (s * b.1 (.inr i) + d)
  have hfi : ∀ i j, s * b.1 i + d = s * b.1 j + d → i = j := fun i j h =>
    hb _ _ (mul_left_cancel₀ hs (add_right_cancel h))
  have hok : IsAdmissibleTuple A := by
    refine ⟨fun i hl => ?_, fun i j hij => ⟨fun hl => ?_, fun hl => ?_⟩⟩
    · obtain ⟨k, hk⟩ := exists_lat_two_sub_ep _ hl (hAnp i)
      have h := (hA.eq_iff τ _ _ (hAnp i) (ep_is_not_pole k)).2 (Or.inl hk)
      rw [hAv, hf] at h
      exact absurd (hfi _ _ h) (by simp)
    · have h := (hA.eq_iff τ _ _ (hAnp i) (hAnp j)).2 (Or.inl hl)
      rw [hAv, hAv] at h
      exact hij (Sum.inr_injective (hfi _ _ h))
    · have h := (hA.eq_iff τ _ _ (hAnp i) (hAnp j)).2 (Or.inr hl)
      rw [hAv, hAv] at h
      exact hij (Sum.inr_injective (hfi _ _ h))
  refine ⟨⟨(τ, A), hok⟩, ?_⟩
  change Quotient.mk _ (⟨tup W ⟨(τ, A), hok⟩, tup_injective W hA _⟩ : PlaneConfiguration _) = Quotient.mk _ b
  refine Quotient.sound ((affineSetoid _).iseqv.symm ⟨s, d, hs, fun i => ?_⟩)
  rcases i with k | i
  · exact hf k
  · exact hAv i

end PadicSections.GrothendieckTeichmullerTheory.R
