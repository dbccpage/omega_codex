import Aleph.«1.1.0.0.89.IdentificationUndo»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LeftoverTotality.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! OWE-36. Count the assertions with both endpoints in range. A renaming can only
increase this count, even if it acts arbitrarily on out-of-range endpoints. -/
namespace WitnessedDifference.LeftoverTotality

open WitnessedDifference.PairExcessCost WitnessedDifference.IdentificationUndo

def valid (n : Nat) (a : Atom) : Bool := decide (a.x < n ∧ a.y < n)

theorem valid_count_rename (n : Nat) (f : Nat → Nat) (hf : ∀ x < n, f x < n)
    (l : List Atom) : l.countP (valid n) ≤ (l.map (Atom.mapT f)).countP (valid n) := by
  rw [List.countP_map]
  apply List.countP_mono_left
  intro a _ h
  obtain ⟨hx, hy⟩ := of_decide_eq_true h
  exact decide_eq_true (And.intro (hf a.x hx) (hf a.y hy))

theorem removal_undone_iff {G : St} {a : Atom} (ha : a ∈ G.A) :
    Undone G (G.remove a) ↔ a.x < G.n ∧ a.y < G.n := by
  constructor
  · rintro ⟨K, st, hn, f, g, hi, hp⟩
    have hlen := hp.length_eq
    rw [List.length_map] at hlen
    have hdel := length_del ha
    cases st with
    | addTerm => simp only [St.addTerm, St.remove] at hn; omega
    | identify u v hu hv huv => simp only [St.identify, St.remove, List.length_map] at hlen; omega
    | remove b hb =>
      have hlen' := length_del hb
      simp only [St.remove] at hlen' hlen
      omega
    | add b hx hy =>
      change b.x < G.n at hx
      change b.y < G.n at hy
      have hbefore := List.Perm.countP_eq (valid G.n) (perm_cons_del ha)
      have hafter := List.Perm.countP_eq (valid G.n) hp
      have hmono := valid_count_rename G.n f (fun x h => (hi x h).1) (b :: del a G.A)
      change G.A.countP _ = ((b :: del a G.A).map _).countP _ at hafter
      have hvb : valid G.n b = true := decide_eq_true ⟨hx, hy⟩
      rw [List.countP_cons_of_pos hvb] at hmono
      cases hva : valid G.n a with
      | true => exact of_decide_eq_true hva
      | false =>
        rw [List.countP_cons_of_neg (by simp [hva])] at hbefore
        omega
  · rintro ⟨hx, hy⟩
    refine ⟨_, Step.add (G.remove a) a hx hy, rfl, id, id,
      fun _ h => ⟨h, h, rfl, rfl⟩, ?_⟩
    have eqId : Atom.mapT id = id := by funext b; cases b; rfl
    rw [eqId, List.map_id]
    exact perm_cons_del ha

theorem every_step_classified {G H : St} (st : Step G H) :
    ∃ o : Leftover, o.holds G H := by
  cases st with
  | addTerm => exact ⟨_, (addition_nothing_left (.addTerm _)).1⟩
  | add a hx hy => exact ⟨_, (addition_nothing_left (.add _ a hx hy)).1⟩
  | remove a ha =>
    have len := length_del ha
    have hs : (G.remove a).size + 1 = G.size := by simp only [St.size, St.remove]; omega
    rcases Decidable.em (a.x < G.n ∧ a.y < G.n) with h | h
    · exact ⟨.clearable, hs, (removal_undone_iff ha).2 h⟩
    · exact ⟨.uncleared, hs, fun hu => h ((removal_undone_iff ha).1 hu)⟩
  | identify u v hu hv huv =>
    rcases Decidable.em (u ∉ ends G.A ∨ v ∉ ends G.A) with h | h
    · exact ⟨.clearable, (identify_clearable_iff hu hv huv).2
        (h.imp bare_iff_not_mem_ends.2 bare_iff_not_mem_ends.2)⟩
    · exact ⟨.uncleared, (identify_uncleared_iff hu hv huv).2
        (fun hb => h (hb.imp bare_iff_not_mem_ends.1 bare_iff_not_mem_ends.1))⟩

theorem unique_outcome {G H : St} {a b : Leftover} (ha : a.holds G H) (hb : b.holds G H) :
    a = b := by
  have sizes {m n : Nat} (e : m = n + 1) (f : m + 1 = n) : False := by omega
  cases a <;> cases b <;> first
    | rfl
    | exact False.elim (sizes ha hb.1)
    | exact False.elim (sizes hb ha.1)
    | exact False.elim (ha.2 hb.2)
    | exact False.elim (hb.2 ha.2)

end WitnessedDifference.LeftoverTotality
