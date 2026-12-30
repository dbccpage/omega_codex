import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.Conjugation

namespace AbsoluteGrothendieck.LevelTreeComparison.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {H : Type} (r : H → H → Prop) (R : ℕ → H → H → Prop)
structure IsAlternatingMatching : Prop where
  eqv : Equivalence r
  per : ∀ i j : ℕ, i % 2 = j % 2 → R i = R j
  sym : ∀ (k : ℕ) (a b : H), R k a b → R k b a
  fn : ∀ (k : ℕ) (a b a' b' : H), R k a b → R k a' b' → r a a' → r b b'
  irr : ∀ (k : ℕ) (a b : H), R k a b → ¬ r a b
  mv : ∀ (k : ℕ) (a b a' : H), R k a b → r a a' → ∃ b' : H, R k a' b'
def isMaximalWalk (M : ℕ) (w : ℕ → H) : Prop := (∀ k < M, R k (w k) (w (k + 1))) ∧ ∀ b : H, ¬ R M (w M) b
variable {r R}
theorem alternatingWalk_not_rel_of_lt (h : IsAlternatingMatching r R) {M : ℕ} {w : ℕ → H} (hw : ∀ k < M, R k (w k) (w (k + 1)))
    (h0 : ∀ b : H, ¬ R 1 (w 0) b) : ∀ j ≤ M, ∀ i < j, ¬ r (w i) (w j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj i hi e
  obtain ⟨j, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
  have s := h.sym _ _ _ (hw j (by omega))
  by_cases par : i % 2 = j % 2
  · by_cases q : i = j
    · subst q; exact h.irr _ _ _ (hw i (by omega)) e
    · have s' := hw i (by omega)
      rw [h.per i j par] at s'
      exact ih j (by omega) (by omega) (i + 1) (by omega) (h.fn _ _ _ _ _ s' s e)
  · cases i with
    | zero =>
      obtain ⟨b, hb⟩ := h.mv _ _ _ _ s (h.eqv.symm e)
      rw [h.per j 1 (by omega)] at hb
      exact h0 b hb
    | succ i =>
      have s' := h.sym _ _ _ (hw i (by omega))
      rw [h.per i j (by omega)] at s'
      exact ih j (by omega) (by omega) i (by omega) (h.fn _ _ _ _ _ s' s e)
theorem exists_alternatingWalk (h : IsAlternatingMatching r R) {K : ℕ} (cl : H → Fin K → Prop)
    (c1 : ∀ a b : H, R 0 a b → ∃ k : Fin K, cl a k)
    (c2 : ∀ (a b a' b' : H) (k : Fin K), R 0 a b → R 0 a' b' → cl a k → cl a' k → r a a' ∨ r b a')
    (a : H) (h0 : ∀ b : H, ¬ R 1 a b) : ∃ (M : ℕ) (w : ℕ → H), w 0 = a ∧ isMaximalWalk R M w := by
  classical
  let w : ℕ → H := fun k => Nat.rec a (fun k c => if q : ∃ b : H, R k c b then q.choose else c) k
  have st : ∀ k : ℕ, (∃ b : H, R k (w k) b) → R k (w k) (w (k + 1)) := fun k q => by
    have : w (k + 1) = q.choose := dif_pos q
    rw [this]; exact q.choose_spec
  have ex : ∃ M : ℕ, ¬ ∃ b : H, R M (w M) b := by
    by_contra q
    have al : ∀ k : ℕ, R k (w k) (w (k + 1)) := fun k => st k (by_contra fun e => q ⟨k, e⟩)
    have ev : ∀ k : ℕ, R 0 (w (2 * k)) (w (2 * k + 1)) := fun k => by
      rw [h.per 0 (2 * k) (by omega)]; exact al _
    choose c hc using fun k : ℕ => c1 _ _ (ev k)
    have nr := fun j : ℕ => alternatingWalk_not_rel_of_lt h (M := j) (w := w) (fun k _ => al k) h0 j le_rfl
    have key : ∀ i j : ℕ, i < j → c i ≠ c j := fun i j l e =>
      (c2 _ _ _ _ _ (ev i) (ev j) (hc i) (e ▸ hc j)).elim (nr (2 * j) (2 * i) (by omega))
        (nr (2 * j) (2 * i + 1) (by omega))
    obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite c
    rcases lt_or_gt_of_ne ne with l | l
    · exact key i j l e
    · exact key j i l e.symm
  exact ⟨Nat.find ex, w, rfl, fun k hk => st k (not_not.1 (Nat.find_min ex hk)),
    fun b hb => Nat.find_spec ex ⟨b, hb⟩⟩
theorem alternatingWalk_unique (h : IsAlternatingMatching r R) {M M' : ℕ} {w w' : ℕ → H} (hw : isMaximalWalk R M w) (hw' : isMaximalWalk R M' w')
    (e : r (w 0) (w' 0)) : M = M' ∧ ∀ k ≤ M, r (w k) (w' k) := by
  have key : ∀ k : ℕ, k ≤ M → k ≤ M' → r (w k) (w' k) := by
    intro k
    induction k with
    | zero => exact fun _ _ => e
    | succ k ih => exact fun a b => h.fn _ _ _ _ _ (hw.1 k a) (hw'.1 k b) (ih (by omega) (by omega))
  have : M = M' := by
    rcases lt_trichotomy M M' with l | l | l
    · obtain ⟨b, hb⟩ := h.mv _ _ _ _ (hw'.1 M l) (h.eqv.symm (key M le_rfl l.le))
      exact (hw.2 b hb).elim
    · exact l
    · obtain ⟨b, hb⟩ := h.mv _ _ _ _ (hw.1 M' l) (key M' l.le le_rfl)
      exact (hw'.2 b hb).elim
  exact ⟨this, fun k hk => key k hk (this ▸ hk)⟩
theorem alternatingWalk_closed_under_step (h : IsAlternatingMatching r R) {M : ℕ} {w : ℕ → H} (hw : isMaximalWalk R M w) (h0 : ∀ b : H, ¬ R 1 (w 0) b)
    {k j : ℕ} (hk : k ≤ M) {a b : H} (e : r (w k) a) (s : R j a b) : ∃ k' ≤ M, r (w k') b := by
  by_cases par : j % 2 = k % 2
  · rw [h.per j k par] at s
    rcases hk.lt_or_eq with l | l
    · exact ⟨k + 1, l, h.fn _ _ _ _ _ (hw.1 k l) s e⟩
    · obtain ⟨c, hc⟩ := h.mv _ _ _ _ s (h.eqv.symm e)
      exact (hw.2 c (l ▸ hc)).elim
  · cases k with
    | zero =>
      obtain ⟨c, hc⟩ := h.mv _ _ _ _ s (h.eqv.symm e)
      rw [h.per j 1 (by omega)] at hc
      exact (h0 c hc).elim
    | succ k =>
      rw [h.per j k (by omega)] at s
      exact ⟨k, by omega, h.fn _ _ _ _ _ (h.sym _ _ _ (hw.1 k hk)) s e⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.Ch
