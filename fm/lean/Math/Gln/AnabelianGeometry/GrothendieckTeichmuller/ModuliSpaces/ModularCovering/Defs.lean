import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.MainStatements

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

def tup (W : ℍ → V → ℂ) {K : Type} (x : X K) : Fin 3 ⊕ K → ℂ :=
  Sum.elim (fun k => W x.1.1 (ep k)) (fun i => W x.1.1 (x.1.2 i))

private lemma two_mul_int_ne_one_or_neg_one (m : ℤ) (h : (2 * m : ℝ) = 1 ∨ (2 * m : ℝ) = -1) : False := by
  rcases h with h | h
  · have : (2 * m : ℤ) = 1 := by exact_mod_cast h
    omega
  · have : (2 * m : ℤ) = -1 := by exact_mod_cast h
    omega

private lemma lat_one_of_lat_two_sub_or_add (v w : V) (hw : ∀ k, ∃ e : ℤ, w k = e)
    (h : Lat 2 (v - w) ∨ Lat 2 (v + w)) : Lat 1 v := by
  intro k
  obtain ⟨e, he⟩ := hw k
  rcases h with h | h
  · obtain ⟨m, hm⟩ := h k
    rw [Pi.sub_apply] at hm
    refine ⟨2 * m + e, ?_⟩
    push_cast at hm ⊢
    linarith
  · obtain ⟨m, hm⟩ := h k
    rw [Pi.add_apply] at hm
    refine ⟨2 * m - e, ?_⟩
    push_cast at hm ⊢
    linarith

private lemma exists_int_eq_ep (k : Fin 3) : ∀ c, ∃ e : ℤ, ep k c = e := by
  intro c
  fin_cases k <;> fin_cases c
  · exact ⟨0, by simp [ep]⟩
  · exact ⟨0, by simp [ep]⟩
  · exact ⟨1, by simp [ep]⟩
  · exact ⟨0, by simp [ep]⟩
  · exact ⟨1, by simp [ep]⟩
  · exact ⟨1, by simp [ep]⟩

private lemma pole_lat1 (v : V) (h : Pole v) : Lat 1 v := by
  refine lat_one_of_lat_two_sub_or_add v ![0, 1] ?_ (Or.inl h)
  intro c
  fin_cases c
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

private lemma not_pole_ep (k : Fin 3) : ¬ Pole (ep k) := by
  intro h
  fin_cases k
  · obtain ⟨m, hm⟩ := h 1
    exact two_mul_int_ne_one_or_neg_one m (by simp [ep] at hm; first | (left; linarith) | (right; linarith))
  · obtain ⟨m, hm⟩ := h 0
    exact two_mul_int_ne_one_or_neg_one m (by simp [ep] at hm; first | (left; linarith) | (right; linarith))
  · obtain ⟨m, hm⟩ := h 0
    exact two_mul_int_ne_one_or_neg_one m (by simp [ep] at hm; first | (left; linarith) | (right; linarith))

private lemma not_Lat_two_ep_sub_or_add (k k' : Fin 3) (hk : k ≠ k') :
    ¬ (Lat 2 (ep k - ep k') ∨ Lat 2 (ep k + ep k')) := by
  fin_cases k <;> fin_cases k' <;> simp at hk <;>
  first
  | (rintro (h | h) <;> obtain ⟨m, hm⟩ := h 0 <;>
      exact two_mul_int_ne_one_or_neg_one m (by simp [ep] at hm; first | (left; linarith) | (right; linarith)))
  | (rintro (h | h) <;> obtain ⟨m, hm⟩ := h 1 <;>
      exact two_mul_int_ne_one_or_neg_one m (by simp [ep] at hm; first | (left; linarith) | (right; linarith)))

theorem tup_injective (W : ℍ → V → ℂ) (hA : PillowcaseCoordinate W) {K : Type} (x : X K) : Function.Injective (tup W x) := by
  have hnp : ∀ i, ¬ Pole (x.1.2 i) := fun i h => x.2.1 i (pole_lat1 _ h)
  rintro (k | i) (k' | j) h
  · simp only [tup, Sum.elim_inl] at h
    by_contra hne
    have hk : k ≠ k' := fun e => hne (by rw [e])
    exact not_Lat_two_ep_sub_or_add k k' hk ((hA.eq_iff _ _ _ (not_pole_ep k) (not_pole_ep k')).1 h)
  · simp only [tup, Sum.elim_inl, Sum.elim_inr] at h
    have := (hA.eq_iff _ _ _ (hnp j) (not_pole_ep k)).1 h.symm
    exact absurd (lat_one_of_lat_two_sub_or_add _ _ (exists_int_eq_ep k) this) (x.2.1 j)
  · simp only [tup, Sum.elim_inl, Sum.elim_inr] at h
    have := (hA.eq_iff _ _ _ (hnp i) (not_pole_ep k')).1 h
    exact absurd (lat_one_of_lat_two_sub_or_add _ _ (exists_int_eq_ep k') this) (x.2.1 i)
  · simp only [tup, Sum.elim_inr] at h
    by_contra hne
    have hij : i ≠ j := fun e => hne (by rw [e])
    have := (hA.eq_iff _ _ _ (hnp i) (hnp j)).1 h
    rcases this with h1 | h1
    · exact (x.2.2 i j hij).1 h1
    · exact (x.2.2 i j hij).2 h1

theorem continuous_tup (W : ℍ → V → ℂ) (hA : PillowcaseCoordinate W) (K : Type) : Continuous (fun x : X K => tup W x) := by
  apply continuous_pi
  rintro (k | i)
  · simp only [tup, Sum.elim_inl]
    exact hA.cont.comp_continuous
      ((continuous_subtype_val.fst).prodMk continuous_const) (fun _ => not_pole_ep k)
  · simp only [tup, Sum.elim_inr]
    exact hA.cont.comp_continuous
      ((continuous_subtype_val.fst).prodMk ((continuous_apply i).comp continuous_subtype_val.snd))
      (fun x => fun h => x.2.1 i (pole_lat1 _ h))

def PillowcaseConfigurationMap (W : ℍ → V → ℂ) (hA : PillowcaseCoordinate W) (K : Type) [Finite K] : C(X K, MM K) :=
  mk.comp ⟨fun x => ⟨tup W x, tup_injective W hA x⟩, (continuous_tup W hA K).subtype_mk _⟩

end PadicSections.GrothendieckTeichmullerTheory.R
