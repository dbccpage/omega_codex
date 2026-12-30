import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Regrading

namespace FormsAsCovers.Summit.Robustness

open Grand.Limit Transport Tests.Filtration

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h g : Deg H}

theorem exists_largest (am : IsAmple (Y.all.rich H) h) (pos : 0 < X.vol h) : ∃ f : Deg H → ℝ, (∀ D, 0 ≤ f D ∧ ∀ t : ℝ, Y.secs ↑(t • h - D) = ⊥ → t ≤ f D) ∧
    (∀ t ≥ (0 : ℝ), f (t • h) = t) ∧ ∀ a b : Deg H, ∀ s ∈ Y.all.sec ↑(b - a), s ≠ 0 → f a ≤ f b := by
  let S (D : Deg H) : Set ℝ := {t | 0 ≤ t ∧ ∃ U : P → ℝ, IsConvex U ∧ U + D.1 ≤ t • h.1}
  have some (D) : (S D).Nonempty := ((Filter.eventually_ge_atTop 0).and (am.eventually D)).exists.imp fun _ l => ⟨l.1, _, l.2.2, (sub_add_cancel ..).le⟩
  have unit {D U} {t : ℝ} (c : IsConvex U) (l : U + (D : Deg H).1 ≤ t • h.1) : ∃ s ∈ Y.all.sec ↑(t • h - D), Y.fn s ≠ 0 :=
    let ⟨_, m, u⟩ := Y.exists_central c; ⟨_, Y.sec_le (le_sub_iff_add_le.2 l) m, (u.map Y.fn).ne_zero⟩
  obtain ⟨f, -, e, mono⟩ := exists_height am pos
  refine ⟨fun D => sInf (S D), fun D => ⟨le_csInf (some D) fun _ => And.left, fun t no => le_csInf (some D) fun x ⟨_, U, c, l⟩ => le_of_not_gt fun lt => ?_⟩,
    fun t z => IsLeast.csInf_eq ⟨⟨z, 0, Divisors.unit_mem (zero_mem _), by simp⟩, fun x ⟨x0, _, c, l⟩ => let ⟨s, m, n⟩ := unit c l
      (e t z).ge.trans ((mono _ _ s m (ne_zero_of_map n)).trans_eq (e x x0))⟩, fun a b s m z => csInf_le_csInf ⟨0, fun _ => And.left⟩ (some b) ?_⟩
  · obtain ⟨s, m, n⟩ := unit (D := D) (t := t) (c.add (IsConvex.const_mul (u := h.1) am.nef (sub_nonneg.2 lt.le))) fun p => by have := l p; simp at this ⊢; linarith
    exact n (no.le ⟨s, m, rfl⟩)
  obtain ⟨V, Q, near, l, -⟩ := Or.resolve_left m z
  exact fun t ⟨z, U, u, k⟩ => ⟨z, U + V, u.add near.1, fun x => by have a := l x; have b := k x; simp at a b ⊢; linarith⟩

theorem exists_regrade_le (am : IsAmple (Y.all.rich H) h) (pos : 0 < X.vol h) (le : h.1 ≤ g.1) : ∃ ψ : Deg H → Deg H,
    (∀ D, D.1 ≤ (ψ D).1 ∧ ∀ t : ℝ, Y.secs ↑(t • h - D) = ⊥ → (D + t • (g - h)).1 ≤ (ψ D).1) ∧ (∀ t ≥ (0 : ℝ), ψ (t • h) = t • g) ∧
    ∀ ⦃a b x⦄, x ∈ Y.all.deg H (b - a) → ∃ y ∈ Y.all.deg H (ψ b - ψ a), Y.all.value y = Y.all.value x := by
  obtain ⟨f, p, e, mono⟩ := exists_largest am pos
  have eff {t : ℝ} (z : 0 ≤ t) : 0 ≤ (t • (g - h)).1 := smul_nonneg z (sub_nonneg.2 le)
  refine ⟨fun D => D + f D • (g - h), fun D => ⟨le_add_of_nonneg_right (eff (p D).1), fun t no => add_le_add le_rfl (smul_le_smul_of_nonneg_right ((p D).2 t no) (sub_nonneg.2 le))⟩,
    fun t z => by dsimp only; rw [e t z]; module, fun a b x m => ?_⟩
  obtain ⟨s, k, rfl⟩ := exists_of m
  obtain rfl | z := eq_or_ne s 0
  · exact ⟨0, zero_mem _, by rw [value_of k, map_zero]⟩
  refine ⟨_, of_mem _ s, (value_of (Y.sec_le (fun x => ?_) k)).trans (value_of k).symm⟩
  have := eff (sub_nonneg.2 (mono a b s k z)) x
  simp at this ⊢; linarith

end FormsAsCovers.Summit.Robustness
