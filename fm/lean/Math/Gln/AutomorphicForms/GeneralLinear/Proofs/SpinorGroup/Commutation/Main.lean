import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Commutation.ShortRoot

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorCommutation
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

theorem main : St_rel → St_rot → St_comm := by
  intro hrel hrot R _ n d α x a b y hP
  have hR := hrel R n
  have hT := hrot R n d
  rw [(hT.nn α x).2]
  show _ ∈ PositiveRootMonoid R n d (wall α)
  set i := α.1.1 with hi
  set j := α.1.2 with hj
  set s := sg α x with hs
  by_cases hα : i = j
  · rw [if_pos hα]
    have hd : d = true := by
      rcases α.2 with h | h
      · exact absurd hα h.ne
      · exact h.2
    set u := ro (i, true) none s with hu0
    have hu : u.val = 1 + (s • ga R (i, true)) * pM R n := rootElement_val hT (a := (i, true)) (b := none) hd s
    have hw : wt (wall α) (i, false) = 0 := by
      simp only [wt, wall, ← hj, ← hi, ← hα]
      simp
      ring
    have hfix : ∀ c : Fin n × Bool, c ≠ (i, false) → u.val * ga R c = ga R c * u.val := fun c hc => by
      rw [hu]; exact one_add_mul_comm_of_anticomm ((cliffordGenerator_anticommute hR _ _ (ne_flip hc)).sl s) (gap hR _)
    by_cases ha : a = (i, false)
    · subst ha
      cases b with
      | none =>
        exfalso
        have : 0 < wt (wall α) (i, false) + 0 := hP.2
        linarith
      | some c => exact short_e hR hT hd i s u hu _ hw c y hP
    · cases b with
      | none =>
        by_cases hai : a.1 = i
        · exfalso
          obtain ⟨k, t⟩ := a
          simp only at hai
          subst hai
          cases t
          · exact ha rfl
          · have : 0 < wt (wall α) (i, true) + 0 := hP.2
            rw [wt_t, hw] at this
            linarith
        · exact short_eps hR hT i s u hu _ hw a hai y hP
      | some c =>
        by_cases hc : c = (i, false)
        · subst hc
          rw [hT.swap a (i, false) y hP.1]
          exact short_e hR hT hd i s u hu _ hw a (-y) (Ps_swap hP)
        · exact fixed hT hP y u (hfix a ha) (hfix c hc)
  · rw [if_neg hα]
    set u := ro (i, true) (some (j, true)) s with hu0
    have hu : u.val = 1 + (s • ga R (i, true)) * ga R (j, true) :=
      rootElement_val hT (a := (i, true)) (b := some (j, true)) (Ne.symm hα) s
    have hu' : u.val = 1 + ((-s) • ga R (j, true)) * ga R (i, true) := by
      rw [hu, neg_smul, neg_mul, smul_mul_assoc, smul_mul_assoc, cliffordGenerator_anticommute hR (i, true) (j, true) (Or.inl hα), smul_neg]
    have hw : wt (wall α) (i, false) + wt (wall α) (j, false) = 0 := by
      simp only [wt, wall, ← hj, ← hi]
      simp
      ring
    have hw' : wt (wall α) (j, false) + wt (wall α) (i, false) = 0 := by rw [add_comm]; exact hw
    have hfix : ∀ c : Fin n × Bool, c ≠ (i, false) → c ≠ (j, false) → u.val * ga R c = ga R c * u.val := fun c hc hc' => by
      rw [hu]; exact one_add_mul_comm_of_anticomm ((cliffordGenerator_anticommute hR _ _ (ne_flip hc)).sl s) (cliffordGenerator_anticommute hR _ _ (ne_flip hc'))
    by_cases ha : a = (i, false)
    · subst ha
      exact long_core hR hT i j hα s u hu _ hw b y hP
    by_cases ha' : a = (j, false)
    · subst ha'
      exact long_core hR hT j i (Ne.symm hα) (-s) u hu' _ hw' b y hP
    cases b with
    | none =>
      refine fixed hT hP y u (hfix a ha ha') ?_
      rw [hu]; exact one_add_mul_comm_of_anticomm ((gap hR _).symm.sl s) (gap hR _).symm
    | some c =>
      by_cases hc : c = (i, false)
      · subst hc
        rw [hT.swap a (i, false) y hP.1]
        exact long_core hR hT i j hα s u hu _ hw _ (-y) (Ps_swap hP)
      by_cases hc' : c = (j, false)
      · subst hc'
        rw [hT.swap a (j, false) y hP.1]
        exact long_core hR hT j i (Ne.symm hα) (-s) u hu' _ hw' _ (-y) (Ps_swap hP)
      exact fixed hT hP y u (hfix a ha ha') (hfix c hc hc')

end GeneralLinearForms.Proofs₂.SpinorCommutation
