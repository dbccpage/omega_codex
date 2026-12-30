/-!
# Retention and reconstruction

`r : X → R` is what is retained.

1. `k` auxiliary labels suffice for demand-relative reconstruction iff every fibre is covered
   by `k` answers.  For a single-valued demand this says every fibre demands at most `k`
   distinct values.  `b` bits is the case `k = 2 ^ b`.
2. Every later yes/no demand survives retention iff `r` is injective.

`Classical.choice` is used in (1) and in the value-demand forms of (2);
`retains_all_predicates_iff_injective` is choice-free.
-/

namespace Recovered.RetentionAndReconstruction

universe u v w

variable {X : Type u} {R : Type v} {Y : Type w}

/-! ## Auxiliary labels -/

/-- Set-valued demand: `k` labels suffice iff each fibre is covered by `k` answers. -/
theorem labels_iff_fibre_cover [Nonempty Y] (r : X → R) (A : X → Y → Prop) (k : Nat) :
    (∃ (s : X → Fin k) (dec : R → Fin k → Y), ∀ x, A x (dec (r x) (s x))) ↔
      ∀ o : R, ∃ ys : Fin k → Y, ∀ x, r x = o → ∃ i, A x (ys i) := by
  constructor
  · intro ⟨s, dec, h⟩ o
    exact ⟨dec o, fun x e => ⟨s x, e ▸ h x⟩⟩
  · intro h
    let dec : R → Fin k → Y := fun o => Classical.choose (h o)
    have pick : ∀ x, ∃ i, A x (dec (r x) i) := fun x => Classical.choose_spec (h (r x)) x rfl
    exact ⟨fun x => Classical.choose (pick x), dec, fun x => Classical.choose_spec (pick x)⟩

private theorem nodup_length_le {α : Type w} :
    ∀ (l m : List α), l.Nodup → (∀ a ∈ l, a ∈ m) → l.length ≤ m.length := by
  classical
  intro l
  induction l with
  | nil => intros; exact Nat.zero_le _
  | cons a l ih =>
    intro m hn hs
    have ha : a ∈ m := hs a (List.mem_cons_self ..)
    have hn' := List.nodup_cons.mp hn
    have := ih (m.erase a) hn'.2 fun b hb =>
      (List.mem_erase_of_ne (fun e : b = a => hn'.1 (e ▸ hb))).mpr (hs b (List.mem_cons_of_mem _ hb))
    rw [List.length_erase_of_mem ha] at this
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem covered_of_bounded (P : Y → Prop) (k : Nat)
    (bound : ∀ l : List Y, l.Nodup → (∀ y ∈ l, P y) → l.length ≤ k) :
    ∃ l : List Y, l.length ≤ k ∧ ∀ y, P y → y ∈ l := by
  refine Classical.byContradiction fun hn => ?_
  have long : ∀ n, n ≤ k + 1 → ∃ l : List Y, l.Nodup ∧ (∀ y ∈ l, P y) ∧ l.length = n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨[], List.nodup_nil, (fun _ h => nomatch h), rfl⟩
    | succ n ih =>
      intro hle
      obtain ⟨l, nd, hP, len⟩ := ih (by omega)
      have : ∃ y, P y ∧ y ∉ l := Classical.byContradiction fun h =>
        hn ⟨l, by omega, fun y hy => Classical.byContradiction fun ny => h ⟨y, hy, ny⟩⟩
      obtain ⟨y, hy, ny⟩ := this
      exact ⟨y :: l, List.nodup_cons.mpr ⟨ny, nd⟩, List.forall_mem_cons.mpr ⟨hy, hP⟩, by simp [len]⟩
  obtain ⟨l, nd, hP, len⟩ := long (k + 1) (Nat.le_refl _)
  have := bound l nd hP
  omega

/-- Every fibre of `r` demands at most `k` distinct values of `d`. -/
def FibreWidthLe (r : X → R) (d : X → Y) (k : Nat) : Prop :=
  ∀ (o : R) (l : List Y), l.Nodup → (∀ y ∈ l, ∃ x, r x = o ∧ d x = y) → l.length ≤ k

theorem labels_iff_fibreWidth [Nonempty Y] (r : X → R) (d : X → Y) (k : Nat) :
    (∃ (s : X → Fin k) (dec : R → Fin k → Y), ∀ x, dec (r x) (s x) = d x) ↔
      FibreWidthLe r d k := by
  refine (labels_iff_fibre_cover r (fun x y => y = d x) k).trans ⟨?_, ?_⟩
  · intro h o l nd hl
    obtain ⟨ys, hys⟩ := h o
    have := nodup_length_le l (List.ofFn ys) nd fun y hy => by
      obtain ⟨x, e, rfl⟩ := hl y hy
      obtain ⟨i, hi⟩ := hys x e
      exact List.mem_ofFn.mpr ⟨i, hi⟩
    simpa using this
  · intro h o
    obtain ⟨l, len, cov⟩ := covered_of_bounded (fun y => ∃ x, r x = o ∧ d x = y) k (h o)
    refine ⟨fun i => l.getD i.val (Classical.choice inferInstance), fun x e => ?_⟩
    obtain ⟨n, hn, en⟩ := List.getElem_of_mem (cov (d x) ⟨x, e, rfl⟩)
    refine ⟨⟨n, by omega⟩, ?_⟩
    show l.getD n _ = d x
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    exact en

/-- The least alphabet is the maximum number of distinct demanded values on a fibre:
a fibre attaining the bound `k` makes `k` both sufficient and necessary. -/
theorem least_labels [Nonempty Y] (r : X → R) (d : X → Y) (k : Nat)
    (bound : FibreWidthLe r d k) (o : R) (l : List Y) (nd : l.Nodup)
    (hl : ∀ y ∈ l, ∃ x, r x = o ∧ d x = y) (len : l.length = k) :
    (∃ (s : X → Fin k) (dec : R → Fin k → Y), ∀ x, dec (r x) (s x) = d x) ∧
      ∀ j, (∃ (s : X → Fin j) (dec : R → Fin j → Y), ∀ x, dec (r x) (s x) = d x) → k ≤ j :=
  ⟨(labels_iff_fibreWidth r d k).mpr bound,
    fun j h => len ▸ (labels_iff_fibreWidth r d j).mp h o l nd hl⟩

/-- Set-valued demands: pairwise compatible on one fibre, yet one label is not enough.
The pairwise-conflict graph is empty, so graph colouring undercounts; the condition is
colouring of the hypergraph of jointly unanswerable sets. -/
theorem pairwise_compatible_needs_two_labels :
    let A : Fin 3 → Fin 3 → Prop := fun x y => y ≠ x
    let r : Fin 3 → Unit := fun _ => ()
    (∀ x x', ∃ y, A x y ∧ A x' y) ∧
      (¬ ∃ (s : Fin 3 → Fin 1) (dec : Unit → Fin 1 → Fin 3), ∀ x, A x (dec (r x) (s x))) ∧
      ∃ (s : Fin 3 → Fin 2) (dec : Unit → Fin 2 → Fin 3), ∀ x, A x (dec (r x) (s x)) := by
  refine ⟨by decide, ?_,
    fun x => if x = 0 then 1 else 0, fun _ i => if i = 0 then 0 else 1, by decide⟩
  intro ⟨s, dec, h⟩
  have one : ∀ x, s x = 0 := fun x => Subsingleton.elim (α := Fin 1) _ _
  exact h (dec () 0) (congrArg (dec ()) (one _))

/-! ## Retention for every later demand -/

theorem retains_all_predicates_iff_injective (r : X → R) :
    (∀ d : X → Prop, ∃ g : R → Prop, ∀ x, g (r x) ↔ d x) ↔ ∀ a b, r a = r b → a = b := by
  constructor
  · intro h a b e
    obtain ⟨g, hg⟩ := h (fun x => x = a)
    exact ((hg b).mp (e ▸ (hg a).mpr rfl)).symm
  · intro inj d
    refine ⟨fun o => ∃ x, r x = o ∧ d x, fun x => ⟨?_, fun h => ⟨x, rfl, h⟩⟩⟩
    intro ⟨x', e, h⟩
    exact inj _ _ e ▸ h

theorem value_demand_of_injective [Nonempty Y] (r : X → R) (inj : ∀ a b, r a = r b → a = b)
    (d : X → Y) : ∃ g : R → Y, ∀ x, g (r x) = d x := by
  have pick : ∀ o, ∃ y, ∀ x, r x = o → y = d x := by
    intro o
    by_cases h : ∃ x, r x = o
    · obtain ⟨x, e⟩ := h
      exact ⟨d x, fun x' e' => congrArg d (inj x x' (e.trans e'.symm))⟩
    · exact ⟨Classical.choice inferInstance, fun x e => absurd ⟨x, e⟩ h⟩
  exact ⟨fun o => Classical.choose (pick o), fun x => Classical.choose_spec (pick (r x)) x rfl⟩

theorem retains_all_bool_demands_iff_injective (r : X → R) :
    (∀ d : X → Bool, ∃ g : R → Bool, ∀ x, g (r x) = d x) ↔ ∀ a b, r a = r b → a = b := by
  refine ⟨fun h a b e => ?_, fun inj d => value_demand_of_injective r inj d⟩
  classical
  obtain ⟨g, hg⟩ := h (fun x => decide (x = a))
  have : decide (b = a) = true := by
    rw [← hg b, ← e, hg a]
    exact decide_eq_true rfl
  exact (of_decide_eq_true this).symm

/-- The demands must be able to separate: every one-valued demand survives a constant map. -/
theorem trivial_demands_do_not_force_injectivity :
    (∀ d : Bool → Unit, ∃ g : Unit → Unit, ∀ x, g () = d x) ∧
      ¬ ∀ a b : Bool, (fun _ => ()) a = (fun _ => ()) b → a = b :=
  ⟨fun _ => ⟨fun _ => (), fun _ => rfl⟩, fun h => Bool.false_ne_true (h false true rfl)⟩

end Recovered.RetentionAndReconstruction

#print axioms Recovered.RetentionAndReconstruction.labels_iff_fibre_cover
#print axioms Recovered.RetentionAndReconstruction.labels_iff_fibreWidth
#print axioms Recovered.RetentionAndReconstruction.least_labels
#print axioms Recovered.RetentionAndReconstruction.pairwise_compatible_needs_two_labels
#print axioms Recovered.RetentionAndReconstruction.retains_all_predicates_iff_injective
#print axioms Recovered.RetentionAndReconstruction.value_demand_of_injective
#print axioms Recovered.RetentionAndReconstruction.retains_all_bool_demands_iff_injective
#print axioms Recovered.RetentionAndReconstruction.trivial_demands_do_not_force_injectivity
#print axioms Recovered.RetentionAndReconstruction.nodup_length_le
#print axioms Recovered.RetentionAndReconstruction.covered_of_bounded
