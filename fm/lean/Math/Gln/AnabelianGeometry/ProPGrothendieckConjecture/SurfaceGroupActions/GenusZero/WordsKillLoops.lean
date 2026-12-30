import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem Lg_eq_zero_of_invariant_pow {e : X.E} {f : X.F} {q} (h : ∀ n : ℕ, f (X.κ (e ^ n) q) = f q) : ActionLogarithm₂ e f q = 0 := by
  simp only [ActionLogarithm₂, h, sub_self, mul_zero]; exact tendsto_const_nhds.limUnder_eq
theorem word_apply_eq_zero_on_stable_set {S : Set X.Q} (s : ∀ e, ∀ q ∈ S, X.κ e q ∈ S) (w : FreeMagma X.E) {g : X.F} (h : ∀ q ∈ S, g q = 0) : ∀ q ∈ S, wd w g q = 0 := by
  induction w using FreeMagma.rec generalizing g with
  | of e => exact fun q a => Lg_eq_zero_of_invariant_pow fun n => by rw [h _ (s _ _ a), h _ a]
  | mul u v i j => exact fun q a => sub_eq_zero.2 ((j (i h) q a).trans (i (j h) q a).symm)
theorem geometric_action_fixes_loop (M : MarkedLineFrame X) {a} (g : a ∈ X.G) (c s) : X.κ a (M.u c s) = M.u c s := by
  simpa [show X.χ a = 1 from X.geo.2.2.1 g] using (M.lop a c).1 s.toAdd
theorem wd_eq_zero_on_loop_of_Ig (M : MarkedLineFrame X) (c) {w : FreeMagma X.E} (h : HasGeometricLetter₂ w) (f : X.F) : ∀ q ∈ Set.range (M.u c), wd w f q = 0 := by
  have s : ∀ e, ∀ q ∈ Set.range (M.u c), X.κ e q ∈ Set.range (M.u c) := by
    rintro e _ ⟨s, rfl⟩; exact ⟨_, ((M.lop e c).1 s.toAdd).symm⟩
  induction w using FreeMagma.rec generalizing f with
  | of e => rintro _ ⟨t, rfl⟩; exact Lg_eq_zero_of_invariant_pow fun n => by rw [geometric_action_fixes_loop M (pow_mem h n)]
  | mul u v i j => exact fun q a => sub_eq_zero.2 (h.elim (fun h => (word_apply_eq_zero_on_stable_set s v (i h f) q a).trans (i h _ q a).symm) fun h => (j h _ q a).trans (word_apply_eq_zero_on_stable_set s u (j h f) q a).symm)
theorem hasGeometricLetter_of_hasTwoGeometricLetters {w : FreeMagma X.E} (h : HasTwoGeometricLetters w) : HasGeometricLetter₂ w := by
  induction w using FreeMagma.rec with
  | of e => exact h.elim
  | mul u v i j => exact h.elim (.inl ·.1) (·.imp i j)
theorem eval_word_loop_eq_zero (M : MarkedLineFrame X) (w : WordCombination X) (c) (f : X.F) : ev w f (M.x c) = 0 := by
  simp only [ev, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_eq_zero fun u _ => by rw [wd_eq_zero_on_loop_of_Ig M c (hasGeometricLetter_of_hasTwoGeometricLetters u.2) f _ ⟨_, rfl⟩, smul_zero]
end ProPGrothendieck.SurfaceGroupOuterActions.K
