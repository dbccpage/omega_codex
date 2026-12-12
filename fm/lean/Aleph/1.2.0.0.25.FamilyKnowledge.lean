/-!
# Aleph.«1.2.0.0.25.FamilyKnowledge»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/FamilyKnowledge.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.25.FamilyKnowledge` is a filing address.
-/

/-!
# Family knowledge: exceeding, correspondence, aggregation, ballots

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b.
* `research/actor_institution/lean/ResearchActorInstitution/Institution.lean`
  (`Exceeds`, `exceeds_iff`, `exceeds_nil_iff`, `exceeds_two_members`, `exceeds_three_data`,
  `no_exceeding_on_two_points`, `no_exceeding_single_member`, `exceeds_three_two`,
  `exceeds_three_two_resolution`, `correspondence_matters`, `knows_rename`,
  `information_congr_mem`, `aggregates_inert`, `aggregates_inert_knows`, `essential_iff`,
  `duplicate_inert`, `aggregate_hides_exceeding`, `consensus_after_loss`);
* `research/actor_institution/lean/ResearchActorInstitution/Chain.lean`
  (`information_without_determination`);
* `research/actor_institution/lean/ResearchActorInstitution/Policy.lean`
  (`residual_answerable`);
* `research/institution_forces/lean/ResearchInstitutionForces/Ballot.lean`
  (`knows_of_known_members`, `ballots`, `ballot_compression`, `sincere`, `sincere_known`,
  `ballot_loses_exceeding`, `injective_ballot_keeps`);
* `research/two_theorems/lean/ResearchTwoTheorems/Institution.lean` (`Knows`, `information`,
  `knows_iff_determined`, `information_lt_of_not_knows`, `information_append_of_knows`,
  `knows_mono`, `knows_comp`, `known_extension_inert`), which the sources above build on.
The names above are the legacy declarations consulted, not a list of what is carried:
`exceeds_two_members` (here the stronger `exceeds_pair`), `known_extension_inert` (here the
case `M = [q]` of `aggregates_inert_knows`) and `mem_ballots` are not carried as theorems.

This module is a Lean 4.33 core-only restatement with no import; see Provenance below for how
much of the text still follows the legacy files. The legacy files import
the sealed `Derivation` package (`pQ`, `classCount`, `FactorsOn`); nothing of that is imported
here. The few notions needed are defined locally: the joint signature `sig`, the pairwise
relation `SigEq`, `FactorsOn` (a local definition, not the root-library `FactorsOn` of
`RetentionAndRefusal`), `Knows`, and `information`.

Provenance. The theorem statements, fixtures and tables follow the legacy statements, so
their text is close to the source; that is what is being carried. The proof scripts were rewritten
here from the statements and are not the legacy scripts. Short definitions (`Exceeds`,
`p1`, `p2`, `q3`, `swap01`, `parity`, `half`, `xorPH`, `sincere`, `ballots` in form) and the
`decide`-closed fixtures (`exceeds_three_two`, `exceeds_three_two_resolution`,
`correspondence_matters`, `consensus_after_loss`, `aggregate_hides_exceeding`,
`information_without_determination`, `ballot_loses_exceeding`, `injective_ballot_keeps`)
still follow the legacy text closely. The proof of `exceeds_three_data` uses a different route
(`exceeds_pair` and two excluded cases). The aggregation results are argued without induction
through `sigEq_append_of_known`; `essential_iff` goes through `knows_iff_information_eq`;
`knows_rename` and `sincere_known` are argued by `simp` with a different decomposition
(`settled_transfer`, `Settled` as a decidable Prop); `ballots` is a `zipWith`. The legacy stepping
stones `exceeds_two_members`, `known_extension_inert` and `mem_ballots` are dropped. New or
restated here, with no legacy counterpart: the whole information section (`dd`, `valueCount`,
`information_*`, `knows_iff_information_eq`, which replace the sealed `classCount` file),
`factors_of_determined`, `knows_iff_factorsOn`, `knows_iff_classRep`, `exceeds_member_count`,
`exceeds_minimum`, `same_partition_knows`, `exceeds_pair`, and every negative fixture marked below.
Roughly a quarter of the code lines still coincide with a legacy line, mostly statements and
short definitions.

Layer: formal distinction. The statements say which finite families of presentations
`Nat -> Nat` determine a question on a finite list of data, and how that changes under
adding, removing, renaming and compressing members. This is not a model of any institution,
committee, ballot procedure or notion of wisdom; those words are readings, and no theorem
statement below uses them. "Family" is a `List (Nat -> Nat)`, "seat" is a member of it,
"ballot" is a member composed with a map.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* chosen carrier: data are `Nat`s listed in `D : List Nat`; presentations are
  `Nat -> Nat`; signatures are `List Nat`. Nothing is claimed off the list `D`.
* `DecidableEq`: signature comparison, class deduplication and the finder used to build a
  factoring map use `DecidableEq (List Nat)`; no choice principle.
* chosen cost measure: `information D Q` is the number of distinct joint signatures of the
  family `Q` on `D` (the class count). It is not bits and not entropy. The only bound stated is
  `information_le_carrier`.
* chosen tables: `p1`, `p2`, `q3` on `[0, 1, 2]`; `parity`, `half`, `xorPH` on
  `[0, 1, 2, 3]`; `swap01`; the ballot maps `fun _ => 2` and `fun v => 1 - v`; the
  indicator member in `residual_answerable`. The ballot values 0/1/2 read as NAY/AYE/ABSTAIN
  are a reading only.
* shared index: that datum `x` in one member is datum `x` in every other member is
  supplied, not derived (`correspondence_matters` is its negative fixture;
  `knows_rename` is the invariance when one renaming is applied everywhere).

Restated against the legacy text (no result weakened):
* `Knows D Q q` is defined by determination on the signature (`SigEq` implies equal `q`),
  and `knows_iff_factorsOn` is the link to factoring through the joint signature; legacy
  defines it as `FactorsOn D (pQ D Q) q` and derives the determination form. The legacy
  joint presentation `pQ` sends a datum to the first datum of `D` with its signature; that
  map is defined here as `classRep`, and `knows_iff_classRep` states that `Knows` is exactly
  factoring through it, so the legacy definition is checked equal, not assumed.
* `information` counts distinct signature lists with a local deduplication `dd`; legacy
  counts the classes of the sealed `classCount`. `information_without_determination` states
  the count as an equality (`= 2`), legacy states `2 <= count`.
* `aggregate_hides_exceeding` states that the two families have the same partition on `D`
  (`SigEq` agrees pointwise), legacy states that the joint presentation `pQ` agrees; the
  general consequence is `same_partition_knows`.
* `residual_answerable` is stated for the relation `Residual` (a Prop) instead of membership
  in a legacy list of residual pairs.
* Minimal counts. Task: the family knows `q` while no single member does, with the family
  nonempty. Comparison class: families of presentations `Nat -> Nat` on `List Nat`
  carriers. Cost measures: number of members, and number of pairwise distinct data in the
  carrier. `exceeds_minimum` states that every task instance needs at least 2 members and
  at least 3 pairwise distinct data, and that `[p1, p2]` on `[0, 1, 2]` with `q3` attains
  both at once. Legacy also remarks that the witness is "two-valued so no cheaper
  resolution exists"; that is not stated here, and no minimum over value-counts or class
  counts is claimed.
* Legacy `Chain.lean` and `Policy.lean` results other than `information_without_determination`
  and `residual_answerable` (stationary chains, truth/correspondence, `respond`, `demurred`)
  are not carried.

Negative fixtures, decided or closed by explicit witnesses:
`empty_family_exceeds_constant` (the nonemptiness hypothesis of the member and data bounds is
needed), `no_exceeding_single_member`, `no_exceeding_on_two_points`,
`correspondence_matters`, `knows_rename_needs_inverse` (the left-inverse hypothesis is
needed), `unknown_member_adds` (the hypothesis of `aggregates_inert` is needed),
`consensus_after_loss`, `information_without_determination`,
`constant_member_keeps_residual` (the added member of `residual_answerable` must separate),
`ballot_loses_exceeding` (the converse of `ballot_compression` fails).

Overlap note. The sibling module `WitnessedDifference.ObserverRedundancy` is built in
parallel with overlapping vocabulary (signatures, knowledge, information counts); it is not
imported, and the names here are local to this namespace.

OPEN/OWED: no bound on `information` beyond `|D|`; no connection to the Regime4 class-count
lemmas of `MinimalSeparation`; the root `FactorsOn` is not identified with the local one.
-/

namespace WitnessedDifference.FamilyKnowledge

/-! ## Signatures, factoring, knowledge -/

/-- The joint signature of a family `Q` at a datum `x`: the list of the members' values. -/
def sig (Q : List (Nat → Nat)) (x : Nat) : List Nat := Q.map (fun p => p x)

/-- `x` and `y` are indistinguishable to every member of `Q`. -/
def SigEq (Q : List (Nat → Nat)) (x y : Nat) : Prop := ∀ p, p ∈ Q → p x = p y

instance (Q : List (Nat → Nat)) (x y : Nat) : Decidable (SigEq Q x y) := by
  unfold SigEq; infer_instance

/-- `q` factors through `p` on `D`: some map `f` recovers `q` from `p` at every datum of `D`.
Local definition; not the root-library `FactorsOn`. -/
def FactorsOn {β : Type} (D : List Nat) (p : Nat → β) (q : Nat → Nat) : Prop :=
  ∃ f : β → Nat, ∀ x, x ∈ D → f (p x) = q x

/-- The family `Q` knows `q` on `D`: any two data of `D` that no member of `Q` separates
get the same `q`-value. -/
def Knows (D : List Nat) (Q : List (Nat → Nat)) (q : Nat → Nat) : Prop :=
  ∀ x, x ∈ D → ∀ y, y ∈ D → SigEq Q x y → q x = q y

instance (D : List Nat) (Q : List (Nat → Nat)) (q : Nat → Nat) : Decidable (Knows D Q q) := by
  unfold Knows; infer_instance

/-- The family knows `q` and no single member does. -/
def Exceeds (D : List Nat) (Q : List (Nat → Nat)) (q : Nat → Nat) : Prop :=
  Knows D Q q ∧ ∀ p, p ∈ Q → ¬ Knows D [p] q

instance (D : List Nat) (Q : List (Nat → Nat)) (q : Nat → Nat) : Decidable (Exceeds D Q q) := by
  unfold Exceeds; infer_instance

theorem sigEq_iff_sig (Q : List (Nat → Nat)) (x y : Nat) :
    SigEq Q x y ↔ sig Q x = sig Q y := by
  induction Q with
  | nil => simp [SigEq, sig]
  | cons p Q ih =>
    unfold SigEq at ih ⊢
    unfold sig at ih ⊢
    simp only [List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right (fun _ => ih)

/-- A map recovering `q` from `p` exists as soon as `p` determines `q` on `D`; the map is
built by looking up the first datum of `D` with the given `p`-value, so no choice is used. -/
theorem factors_of_determined {β γ : Type} [DecidableEq β] [Inhabited γ]
    (D : List Nat) (p : Nat → β) (q : Nat → γ)
    (h : ∀ x, x ∈ D → ∀ y, y ∈ D → p x = p y → q x = q y) :
    ∃ f : β → γ, ∀ x, x ∈ D → f (p x) = q x := by
  refine ⟨fun s => match D.find? (fun x => decide (p x = s)) with
    | some x => q x
    | none => default, ?_⟩
  intro x hx
  have hs : (D.find? (fun z => decide (p z = p x))).isSome = true :=
    List.find?_isSome.mpr ⟨x, hx, decide_eq_true rfl⟩
  cases hf : D.find? (fun z => decide (p z = p x)) with
  | none => rw [hf] at hs; exact Bool.noConfusion hs
  | some z =>
    have hz' := List.find?_some hf
    have hz : p z = p x := of_decide_eq_true hz'
    show (match D.find? (fun z => decide (p z = p x)) with
      | some x => q x
      | none => default) = q x
    rw [hf]
    exact h z (List.mem_of_find?_eq_some hf) x hx hz

/-- **Knowing is factoring through the joint signature.** -/
theorem knows_iff_factorsOn (D : List Nat) (Q : List (Nat → Nat)) (q : Nat → Nat) :
    Knows D Q q ↔ FactorsOn D (sig Q) q := by
  constructor
  · intro h
    exact factors_of_determined D (sig Q) q
      (fun x hx y hy hs => h x hx y hy ((sigEq_iff_sig Q x y).mpr hs))
  · rintro ⟨f, hf⟩ x hx y hy hs
    rw [← hf x hx, ← hf y hy, (sigEq_iff_sig Q x y).mp hs]

theorem knows_member {D : List Nat} {Q : List (Nat → Nat)} {q : Nat → Nat}
    (hq : q ∈ Q) : Knows D Q q :=
  fun _ _ _ _ hs => hs q hq

/-- A larger family knows whatever a smaller one knows. -/
theorem knows_mono {D : List Nat} {Q Q' : List (Nat → Nat)} {q : Nat → Nat}
    (hsub : ∀ r, r ∈ Q → r ∈ Q') (h : Knows D Q q) : Knows D Q' q :=
  fun x hx y hy hs => h x hx y hy (fun p hp => hs p (hsub p hp))

/-- Whatever is computed from a known answer is known. -/
theorem knows_comp {D : List Nat} {Q : List (Nat → Nat)} {q : Nat → Nat}
    (g : Nat → Nat) (h : Knows D Q q) : Knows D Q (fun x => g (q x)) :=
  fun x hx y hy hs => congrArg g (h x hx y hy hs)

/-- Knowledge depends only on the partition of `D` that the family induces. -/
theorem same_partition_knows {D : List Nat} {Q Q' : List (Nat → Nat)} {q : Nat → Nat}
    (h : ∀ x, x ∈ D → ∀ y, y ∈ D → (SigEq Q x y ↔ SigEq Q' x y)) :
    Knows D Q q ↔ Knows D Q' q :=
  ⟨fun hk x hx y hy hs => hk x hx y hy ((h x hx y hy).mpr hs),
   fun hk x hx y hy hs => hk x hx y hy ((h x hx y hy).mp hs)⟩

theorem not_knows_iff_witness (D : List Nat) (Q : List (Nat → Nat)) (q : Nat → Nat) :
    ¬ Knows D Q q ↔ ∃ x, x ∈ D ∧ ∃ y, y ∈ D ∧ SigEq Q x y ∧ q x ≠ q y := by
  constructor
  · intro hn
    exact Decidable.byContradiction fun hc =>
      hn fun x hx y hy hs => Decidable.byContradiction fun hne => hc ⟨x, hx, y, hy, hs, hne⟩
  · rintro ⟨x, hx, y, hy, hs, hne⟩ hk
    exact hne (hk x hx y hy hs)

/-! ## Information as a class count -/

/-- Deduplicate a list of signatures (keeps the last occurrence of each). -/
def dd : List (List Nat) → List (List Nat)
  | [] => []
  | a :: l => if a ∈ l then dd l else a :: dd l

theorem mem_dd (l : List (List Nat)) (a : List Nat) : a ∈ dd l ↔ a ∈ l := by
  induction l with
  | nil => simp [dd]
  | cons b l ih =>
    unfold dd
    by_cases hb : b ∈ l
    · rw [if_pos hb, ih]
      constructor
      · exact List.mem_cons_of_mem _
      · intro h
        rcases List.mem_cons.mp h with h | h
        · rw [h]; exact hb
        · exact h
    · rw [if_neg hb, List.mem_cons, List.mem_cons, ih]

theorem nodup_dd (l : List (List Nat)) : (dd l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons b l ih =>
    unfold dd
    by_cases hb : b ∈ l
    · rw [if_pos hb]; exact ih
    · rw [if_neg hb]
      exact List.nodup_cons.mpr ⟨fun h => hb ((mem_dd l b).mp h), ih⟩

/-- Remove the first occurrence of `a` (a local replacement for `List.erase`, whose library
lemmas use a choice principle). -/
def del (a : List Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | b :: t => if b = a then t else b :: del a t

theorem mem_del_of_ne {a x : List Nat} (hxa : x ≠ a) :
    ∀ {l : List (List Nat)}, x ∈ l → x ∈ del a l
  | [], h => by cases h
  | b :: t, h => by
    unfold del
    by_cases hb : b = a
    · rw [if_pos hb]
      rcases List.mem_cons.mp h with h | h
      · exact absurd (h.trans hb) hxa
      · exact h
    · rw [if_neg hb]
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_del_of_ne hxa h)

theorem length_del_of_mem {a : List Nat} :
    ∀ {l : List (List Nat)}, a ∈ l → (del a l).length + 1 = l.length
  | [], h => by cases h
  | b :: t, h => by
    unfold del
    by_cases hb : b = a
    · rw [if_pos hb]; rfl
    · rw [if_neg hb]
      have ht : a ∈ t := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hb
        · exact h
      have := length_del_of_mem ht
      simp only [List.length_cons]
      omega

/-- A duplicate-free list inside another list is no longer than it (constructive; the library
version of this lemma uses a choice principle). -/
theorem nodup_length_le {l₁ l₂ : List (List Nat)} (hn : l₁.Nodup) (hs : l₁ ⊆ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    have hmem : a ∈ l₂ := hs List.mem_cons_self
    have hsub : t ⊆ del a l₂ := by
      intro x hx
      have hxa : x ≠ a := fun e => ha (e ▸ hx)
      exact mem_del_of_ne hxa (hs (List.mem_cons_of_mem _ hx))
    have h1 := ih ht hsub
    have h2 := length_del_of_mem hmem
    rw [List.length_cons]
    omega

/-- The number of distinct values of a signature map `F` on `D`. -/
def valueCount (F : Nat → List Nat) (D : List Nat) : Nat := (dd (D.map F)).length

/-- **Information** of the family `Q` on `D`: the number of distinct joint signatures on `D`
(the class count; not bits). -/
def information (D : List Nat) (Q : List (Nat → Nat)) : Nat := valueCount (sig Q) D

theorem valueCount_le (D : List Nat) (F G : Nat → List Nat)
    (h : ∀ x, x ∈ D → ∀ y, y ∈ D → G x = G y → F x = F y) :
    valueCount F D ≤ valueCount G D := by
  obtain ⟨g, hg⟩ := factors_of_determined D G F h
  have hsub : dd (D.map F) ⊆ (dd (D.map G)).map g := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((mem_dd _ b).mp hb)
    exact List.mem_map.mpr ⟨G x, (mem_dd _ _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩), hg x hx⟩
  have := nodup_length_le (nodup_dd (D.map F)) hsub
  rw [List.length_map] at this
  exact this

theorem valueCount_lt (D : List Nat) (F G : Nat → List Nat)
    (h : ∀ x, x ∈ D → ∀ y, y ∈ D → G x = G y → F x = F y)
    {x0 y0 : Nat} (hx0 : x0 ∈ D) (hy0 : y0 ∈ D) (hF : F x0 = F y0) (hG : G x0 ≠ G y0) :
    valueCount F D < valueCount G D := by
  obtain ⟨g, hg⟩ := factors_of_determined D G F h
  have hmem0 : G y0 ∈ dd (D.map G) :=
    (mem_dd _ _).mpr (List.mem_map.mpr ⟨y0, hy0, rfl⟩)
  have hsub : dd (D.map F) ⊆ (del (G y0) (dd (D.map G))).map g := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((mem_dd _ b).mp hb)
    by_cases hxy : G x = G y0
    · have h1 : F x = F y0 := h x hx y0 hy0 hxy
      refine List.mem_map.mpr ⟨G x0, ?_, ?_⟩
      · exact mem_del_of_ne hG
          ((mem_dd _ _).mpr (List.mem_map.mpr ⟨x0, hx0, rfl⟩))
      · rw [hg x0 hx0, hF, ← h1]
    · refine List.mem_map.mpr ⟨G x, ?_, hg x hx⟩
      exact mem_del_of_ne hxy
        ((mem_dd _ _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have h1 := nodup_length_le (nodup_dd (D.map F)) hsub
  rw [List.length_map] at h1
  have h2 := length_del_of_mem hmem0
  unfold valueCount
  omega

/-- A family never separates more than the carrier has data. -/
theorem information_le_carrier (D : List Nat) (Q : List (Nat → Nat)) :
    information D Q ≤ D.length := by
  have := nodup_length_le (nodup_dd (D.map (sig Q)))
    (fun b hb => (mem_dd _ b).mp hb)
  rw [List.length_map] at this
  exact this

theorem information_le_of_sigEq {D : List Nat} {Q Q' : List (Nat → Nat)}
    (h : ∀ x, x ∈ D → ∀ y, y ∈ D → SigEq Q' x y → SigEq Q x y) :
    information D Q ≤ information D Q' :=
  valueCount_le D (sig Q) (sig Q') fun x hx y hy hs =>
    (sigEq_iff_sig Q x y).mp (h x hx y hy ((sigEq_iff_sig Q' x y).mpr hs))

theorem information_mono {D : List Nat} {Q Q' : List (Nat → Nat)}
    (hsub : ∀ r, r ∈ Q → r ∈ Q') : information D Q ≤ information D Q' :=
  information_le_of_sigEq fun _ _ _ _ hs p hp => hs p (hsub p hp)

/-- Information depends on the members as a set. -/
theorem information_congr_mem {D : List Nat} {Q Q' : List (Nat → Nat)}
    (h : ∀ r, r ∈ Q ↔ r ∈ Q') : information D Q = information D Q' :=
  Nat.le_antisymm (information_mono (fun r hr => (h r).mp hr))
    (information_mono (fun r hr => (h r).mpr hr))

theorem sig_append (Q : List (Nat → Nat)) (q : Nat → Nat) (x : Nat) :
    sig (Q ++ [q]) x = sig Q x ++ [q x] := by
  simp [sig]

/-- A known question adds no information. -/
theorem information_append_of_knows {D : List Nat} {Q : List (Nat → Nat)} {q : Nat → Nat}
    (h : Knows D Q q) : information D (Q ++ [q]) = information D Q := by
  apply Nat.le_antisymm
  · apply valueCount_le D (sig (Q ++ [q])) (sig Q)
    intro x hx y hy hs
    rw [sig_append, sig_append, hs, h x hx y hy ((sigEq_iff_sig Q x y).mpr hs)]
  · exact information_mono (fun r hr => List.mem_append_left _ hr)

/-- An unknown question strictly increases information. -/
theorem information_lt_of_not_knows {D : List Nat} {Q : List (Nat → Nat)} {q : Nat → Nat}
    (h : ¬ Knows D Q q) : information D Q < information D (Q ++ [q]) := by
  obtain ⟨x, hx, y, hy, hs, hne⟩ := (not_knows_iff_witness D Q q).mp h
  have hsx := (sigEq_iff_sig Q x y).mp hs
  apply valueCount_lt D (sig Q) (sig (Q ++ [q])) _ hx hy hsx
  · rw [sig_append, sig_append, hsx]
    intro e
    have e' := List.append_cancel_left e
    exact hne (List.singleton_inj.mp e')
  · intro a ha b hb hab
    rw [sig_append, sig_append] at hab
    exact (List.append_inj hab (by simp [sig])).1

/-- **Knowledge is information stationarity.** -/
theorem knows_iff_information_eq (D : List Nat) (Q : List (Nat → Nat)) (q : Nat → Nat) :
    Knows D Q q ↔ information D (Q ++ [q]) = information D Q := by
  constructor
  · exact information_append_of_knows
  · intro h
    exact Decidable.byContradiction fun hn =>
      absurd h (Nat.ne_of_gt (information_lt_of_not_knows hn))

/-! ## Exceeding: the family knows what no member knows -/

theorem sigEq_single (p : Nat → Nat) (x y : Nat) : SigEq [p] x y ↔ p x = p y :=
  ⟨fun h => h p (by simp), fun h r hr => by
    have : r = p := by simpa using hr
    subst this; exact h⟩

theorem exists_separator_of_not_sigEq {Q : List (Nat → Nat)} {x y : Nat} (h : ¬ SigEq Q x y) :
    ∃ p, p ∈ Q ∧ p x ≠ p y :=
  Decidable.byContradiction fun hn =>
    h fun p hp => Decidable.byContradiction fun hne => hn ⟨p, hp, hne⟩

/-- A single member fails to know `q` exactly when it merges some pair that `q` separates. -/
theorem not_knows_single_iff (D : List Nat) (p q : Nat → Nat) :
    ¬ Knows D [p] q ↔ ∃ x, x ∈ D ∧ ∃ y, y ∈ D ∧ p x = p y ∧ q x ≠ q y := by
  rw [not_knows_iff_witness]
  simp only [sigEq_single]

/-- **Exact condition.** The family knows `q` and no member does iff every pair of data that
`q` separates is separated by some member, and every member merges some pair that `q`
separates. -/
theorem exceeds_iff (D : List Nat) (Q : List (Nat → Nat)) (q : Nat → Nat) :
    Exceeds D Q q ↔
      (∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → ∃ p, p ∈ Q ∧ p x ≠ p y) ∧
      (∀ p, p ∈ Q → ∃ x, x ∈ D ∧ ∃ y, y ∈ D ∧ p x = p y ∧ q x ≠ q y) :=
  ⟨fun ⟨hk, hm⟩ =>
    ⟨fun x hx y hy hne => exists_separator_of_not_sigEq (fun hs => hne (hk x hx y hy hs)),
     fun p hp => (not_knows_single_iff D p q).mp (hm p hp)⟩,
   fun ⟨hsep, hm⟩ =>
    ⟨fun x hx y hy hs => Decidable.byContradiction fun hne =>
        match hsep x hx y hy hne with
        | ⟨p, hp, hpne⟩ => hpne (hs p hp),
     fun p hp => (not_knows_single_iff D p q).mpr (hm p hp)⟩⟩

/-- The empty family "exceeds" exactly on the questions constant on `D`. -/
theorem exceeds_nil_iff (D : List Nat) (q : Nat → Nat) :
    Exceeds D [] q ↔ ∀ x, x ∈ D → ∀ y, y ∈ D → q x = q y :=
  ⟨fun ⟨h, _⟩ x hx y hy => h x hx y hy (by simp [SigEq]),
   fun h => ⟨fun x hx y hy _ => h x hx y hy, by simp⟩⟩

/-- Negative fixture: the nonemptiness hypothesis of the member and data bounds is needed; the
empty family exceeds on a constant question over two data. -/
theorem empty_family_exceeds_constant : Exceeds [0, 1] [] (fun _ => 0) := by
  decide

/-- In a nonempty exceeding family some member `p` merges a pair `q` separates, and some member
`p'` separates that same pair. -/
theorem exceeds_pair {D : List Nat} {Q : List (Nat → Nat)} {q : Nat → Nat}
    (h : Exceeds D Q q) (hne : Q ≠ []) :
    ∃ p, p ∈ Q ∧ ∃ p', p' ∈ Q ∧ ∃ x, x ∈ D ∧ ∃ y, y ∈ D ∧
      p x = p y ∧ q x ≠ q y ∧ p' x ≠ p' y := by
  have hmem : ∃ p, p ∈ Q := by
    cases Q with
    | nil => exact absurd rfl hne
    | cons a _ => exact ⟨a, by simp⟩
  obtain ⟨p, hp⟩ := hmem
  obtain ⟨hsep, hm⟩ := (exceeds_iff D Q q).mp h
  obtain ⟨x, hx, y, hy, hpq, hqq⟩ := hm p hp
  obtain ⟨p', hp', hsp⟩ := hsep x hx y hy hqq
  exact ⟨p, hp, p', hp', x, hx, y, hy, hpq, hqq, hsp⟩

/-- **At least two members.** A nonempty exceeding family has at least two members. -/
theorem exceeds_member_count {D : List Nat} {Q : List (Nat → Nat)} {q : Nat → Nat}
    (h : Exceeds D Q q) (hne : Q ≠ []) : 2 ≤ Q.length := by
  obtain ⟨p, hp, p', hp', x, _, y, _, hpq, _, hsp⟩ := exceeds_pair h hne
  have hpp : p ≠ p' := fun e => hsp (e ▸ hpq)
  match Q, hp, hp' with
  | [a], hp, hp' =>
    simp at hp hp'
    exact absurd (hp.trans hp'.symm) hpp
  | _ :: _ :: _, _, _ => simp
  | [], hp, _ => simp at hp

/-- **At least three distinct data.** The pair `x, y` and the pair `u, v` found by applying the
exact condition to the separating member cannot coincide, so one of `u`, `v` is a third datum. -/
theorem exceeds_three_data {D : List Nat} {Q : List (Nat → Nat)} {q : Nat → Nat}
    (h : Exceeds D Q q) (hne : Q ≠ []) :
    ∃ x, x ∈ D ∧ ∃ y, y ∈ D ∧ ∃ z, z ∈ D ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  obtain ⟨_, hp, p', hp', x, hx, y, hy, _, hqxy, hsp⟩ := exceeds_pair h hne
  obtain ⟨u, hu, v, hv, hmerge, hquv⟩ := ((exceeds_iff D Q q).mp h).2 p' hp'
  have hxy : x ≠ y := fun e => hqxy (e ▸ rfl)
  have huv : u ≠ v := fun e => hquv (e ▸ rfl)
  have h1 : ¬ (u = x ∧ v = y) := fun ⟨e1, e2⟩ => hsp (e1 ▸ e2 ▸ hmerge)
  have h2 : ¬ (u = y ∧ v = x) := fun ⟨e1, e2⟩ => hsp (e1 ▸ e2 ▸ hmerge.symm)
  match Nat.decEq u x, Nat.decEq u y with
  | isFalse a, isFalse b =>
    exact ⟨x, hx, y, hy, u, hu, hxy, fun e => b e.symm, fun e => a e.symm⟩
  | isTrue a, _ =>
    exact ⟨x, hx, y, hy, v, hv, hxy, fun e => h1 ⟨a, e.symm⟩, fun e => huv (a.trans e)⟩
  | _, isTrue b =>
    exact ⟨x, hx, y, hy, v, hv, hxy, fun e => huv (b.trans e), fun e => h2 ⟨b, e.symm⟩⟩

/-- On two data no nonempty family exceeds. -/
theorem no_exceeding_on_two_points (Q : List (Nat → Nat)) (q : Nat → Nat) (hne : Q ≠ []) :
    ¬ Exceeds [0, 1] Q q := by
  intro h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz⟩ := exceeds_three_data h hne
  simp at hx hy hz
  omega

/-- A single member never exceeds itself. -/
theorem no_exceeding_single_member (D : List Nat) (p q : Nat → Nat) :
    ¬ Exceeds D [p] q :=
  fun h => h.2 p (by simp) h.1

/-- Merges `0` and `2`. -/
def p1 : Nat → Nat := fun x => if x = 1 then 1 else 0
/-- Merges `1` and `2`. -/
def p2 : Nat → Nat := fun x => if x = 0 then 0 else 1
/-- Separates `2` from `0` and `1`. -/
def q3 : Nat → Nat := fun x => if x = 2 then 1 else 0

/-- Witness: three data, two members, a two-valued question. -/
theorem exceeds_three_two : Exceeds [0, 1, 2] [p1, p2] q3 := by
  decide

/-- Class counts of the witness: each member has 2 classes, the question has 2, the family 3. -/
theorem exceeds_three_two_resolution :
    information [0, 1, 2] [p1] = 2 ∧ information [0, 1, 2] [p2] = 2 ∧
    information [0, 1, 2] [q3] = 2 ∧ information [0, 1, 2] [p1, p2] = 3 := by
  decide

/-- **Minimum counts.** Task: a nonempty family knows `q` on `D` while no single member does.
Comparison class: families of presentations `Nat -> Nat` on `List Nat` carriers. Cost
measures: number of members, and number of pairwise distinct data. Every instance of the task
has at least 2 members and 3 pairwise distinct data, and the pair `[p1, p2]` on `[0, 1, 2]`
with `q3` is an instance with exactly 2 members and exactly 3 distinct data. -/
theorem exceeds_minimum :
    (∀ (D : List Nat) (Q : List (Nat → Nat)) (q : Nat → Nat),
      Exceeds D Q q → Q ≠ [] →
        2 ≤ Q.length ∧
        ∃ x, x ∈ D ∧ ∃ y, y ∈ D ∧ ∃ z, z ∈ D ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z) ∧
    Exceeds [0, 1, 2] [p1, p2] q3 ∧ [p1, p2].length = 2 ∧
    (∃ x, x ∈ [0, 1, 2] ∧ ∃ y, y ∈ [0, 1, 2] ∧ ∃ z, z ∈ [0, 1, 2] ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z) ∧
    [0, 1, 2].Nodup ∧ [0, 1, 2].length = 3 :=
  ⟨fun _ _ _ h hne => ⟨exceeds_member_count h hne, exceeds_three_data h hne⟩,
    exceeds_three_two, rfl, ⟨0, by decide, 1, by decide, 2, by decide, by decide, by decide,
      by decide⟩, by decide, rfl⟩

/-! ## The shared index is an admission -/

/-- Swap the data `0` and `1`. -/
def swap01 : Nat → Nat := fun x => if x = 0 then 1 else if x = 1 then 0 else x

/-- **Correspondence matters.** `[p1, p2]` knows `q3`; re-indexing the second member through
`swap01` destroys that. -/
theorem correspondence_matters :
    Knows [0, 1, 2] [p1, p2] q3 ∧ ¬ Knows [0, 1, 2] [p1, fun x => p2 (swap01 x)] q3 := by
  decide

/-- **Renaming invariance.** One renaming `τ` of the data with left inverse `σ`, applied to
the carrier, every member and the question, leaves knowledge unchanged. -/
theorem knows_rename {σ τ : Nat → Nat} (hστ : ∀ x, σ (τ x) = x)
    (D : List Nat) (Q : List (Nat → Nat)) (q : Nat → Nat) :
    Knows (D.map τ) (Q.map (fun p => fun x => p (σ x))) (fun x => q (σ x)) ↔
      Knows D Q q := by
  constructor
  · intro h x hx y hy hs
    have key := h (τ x) (List.mem_map_of_mem hx) (τ y) (List.mem_map_of_mem hy)
      (fun r hr => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        simpa [hστ] using hs p hp)
    simpa [hστ] using key
  · intro h x' hx' y' hy' hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    have key := h x hx y hy (fun p hp => by
      simpa [hστ] using hs _ (List.mem_map_of_mem hp))
    simpa [hστ] using key

/-- Negative fixture: the left-inverse hypothesis of `knows_rename` is needed. With `σ` the
constant `0` and `τ` the identity, `σ (τ 1) = 0 ≠ 1`, and the renamed empty family knows the
constant question on `[0, 1]` while the original empty family does not know the identity. -/
theorem knows_rename_needs_inverse :
    ∃ σ τ : Nat → Nat, ¬ (∀ x, σ (τ x) = x) ∧
      Knows (([0, 1] : List Nat).map τ) (([] : List (Nat → Nat)).map (fun p => fun x => p (σ x)))
        (fun x => (fun z : Nat => z) (σ x)) ∧
      ¬ Knows [0, 1] ([] : List (Nat → Nat)) (fun z => z) := by
  refine ⟨fun _ => 0, fun z => z, ?_, by decide, by decide⟩
  intro h
  exact absurd (h 1) (by decide)

/-! ## Aggregation and loss -/

/-- Parity of a datum. -/
def parity (x : Nat) : Nat := x % 2
/-- Half of a datum, rounded down. -/
def half (x : Nat) : Nat := x / 2

/-- Members that the family already knows do not change which data it separates. -/
theorem sigEq_append_of_known {D : List Nat} {Q M : List (Nat → Nat)}
    (hM : ∀ m, m ∈ M → Knows D Q m) {x y : Nat} (hx : x ∈ D) (hy : y ∈ D)
    (hs : SigEq Q x y) : SigEq (Q ++ M) x y := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hs r h
  · exact hM r h x hx y hy hs

/-- **Aggregates add no knowledge.** Appending members the family already knows leaves what it
knows unchanged. -/
theorem aggregates_inert_knows (D : List Nat) (q : Nat → Nat) (M Q : List (Nat → Nat))
    (hM : ∀ m, m ∈ M → Knows D Q m) : Knows D (Q ++ M) q ↔ Knows D Q q :=
  ⟨fun h x hx y hy hs => h x hx y hy (sigEq_append_of_known hM hx hy hs),
   knows_mono (fun _ hr => List.mem_append_left _ hr)⟩

/-- **Aggregates add no information.** The same appended members leave the number of joint
signature classes unchanged. -/
theorem aggregates_inert (D : List Nat) (M Q : List (Nat → Nat))
    (hM : ∀ m, m ∈ M → Knows D Q m) : information D (Q ++ M) = information D Q :=
  Nat.le_antisymm
    (information_le_of_sigEq fun _ hx _ hy hs => sigEq_append_of_known hM hx hy hs)
    (information_mono fun _ hr => List.mem_append_left _ hr)

/-- Negative fixture: the hypothesis of `aggregates_inert` is needed. On `[0, 1, 2, 3]` the
member `half` is not known by `[parity]`, and appending it moves the information from 2 to 4. -/
theorem unknown_member_adds :
    ¬ Knows [0, 1, 2, 3] [parity] half ∧
    information [0, 1, 2, 3] [parity] = 2 ∧ information [0, 1, 2, 3] ([parity] ++ [half]) = 4 := by
  decide

/-- A member is essential exactly when the others do not know it: removing it lowers the
information iff its values are not determined by the rest. -/
theorem essential_iff (D : List Nat) (Q1 Q2 : List (Nat → Nat)) (p : Nat → Nat) :
    information D (Q1 ++ Q2) < information D (Q1 ++ p :: Q2) ↔
      ¬ Knows D (Q1 ++ Q2) p := by
  have hperm : ∀ r, r ∈ Q1 ++ p :: Q2 ↔ r ∈ (Q1 ++ Q2) ++ [p] := by
    intro r
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  have hle : information D (Q1 ++ Q2) ≤ information D ((Q1 ++ Q2) ++ [p]) :=
    information_mono fun _ hr => List.mem_append_left _ hr
  rw [information_congr_mem hperm, knows_iff_information_eq]
  exact ⟨fun hlt heq => Nat.lt_irrefl _ (heq ▸ hlt), fun hne => Nat.lt_of_le_of_ne hle (Ne.symm hne)⟩

/-- A duplicated member is redundant. -/
theorem duplicate_inert (D : List Nat) (Q : List (Nat → Nat)) (p : Nat → Nat) :
    information D (p :: p :: Q) = information D (p :: Q) :=
  information_congr_mem fun r => by simp

/-- **The aggregate hides exceeding.** On `[0, 1, 2, 3]` the family `[parity, half]` and the
single member `[id]` induce the same partition; the family exceeds `id` while the single member
cannot (and cannot for any question: `no_exceeding_single_member`). -/
theorem aggregate_hides_exceeding :
    (∀ x, x ∈ [0, 1, 2, 3] → ∀ y, y ∈ [0, 1, 2, 3] →
      (SigEq [parity, half] x y ↔ SigEq [fun z => z] x y)) ∧
    Exceeds [0, 1, 2, 3] [parity, half] (fun x => x) ∧
    ¬ Exceeds [0, 1, 2, 3] [fun x => x] (fun x => x) := by
  decide

/-- **Consensus after loss.** The pair `(0, 2)` is separated by `p2` alone. Dropping `p2`,
every remaining member merges the pair, and `q3` is no longer known. -/
theorem consensus_after_loss :
    ¬ SigEq [p1, p2] 0 2 ∧ SigEq [p1] 0 2 ∧
    Knows [0, 1, 2] [p1, p2] q3 ∧ ¬ Knows [0, 1, 2] [p1] q3 := by
  decide

/-- Information is not knowledge of a particular question: `[parity]` cuts `[0, 1, 2, 3]`
into 2 classes and does not know `half`. -/
theorem information_without_determination :
    information [0, 1, 2, 3] [parity] = 2 ∧ ¬ Knows [0, 1, 2, 3] [parity] half := by
  decide

/-! ## Residual pairs -/

/-- A residual pair of `Q` for the claim `s`: data of `D` that `Q` cannot separate but `s`
does. -/
def Residual (D : List Nat) (Q : List (Nat → Nat)) (s : Nat → Nat) (x y : Nat) : Prop :=
  x ∈ D ∧ y ∈ D ∧ SigEq Q x y ∧ s x ≠ s y

/-- **Every residual is answerable.** Adjoining the indicator of `x` removes the residual
`(x, y)`. -/
theorem residual_answerable {D : List Nat} {Q : List (Nat → Nat)} {s : Nat → Nat} {x y : Nat}
    (h : Residual D Q s x y) :
    ¬ Residual D (Q ++ [fun z => if z = x then 1 else 0]) s x y := by
  intro ⟨_, _, hs, _⟩
  have hyx : y ≠ x := fun e => h.2.2.2 (e ▸ rfl)
  have h1 := hs (fun z => if z = x then 1 else 0) (by simp)
  simp [hyx] at h1

/-- Negative fixture: the added member must separate the pair; a constant member leaves the
residual `(0, 1)` of the empty family in place. -/
theorem constant_member_keeps_residual :
    Residual [0, 1] [] (fun z => z) 0 1 ∧
    Residual [0, 1] ([] ++ [fun _ => 0]) (fun z => z) 0 1 :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩⟩

/-! ## Ballots -/

/-- If `Q` knows every member of `B`, it knows whatever `B` knows. -/
theorem knows_of_known_members {D : List Nat} {Q B : List (Nat → Nat)} {q : Nat → Nat}
    (hB : ∀ b, b ∈ B → Knows D Q b) (h : Knows D B q) : Knows D Q q :=
  fun x hx y hy hs => h x hx y hy fun b hb => hB b hb x hx y hy hs

/-- Per-seat ballots: seat `m` with map `f` casts `f ∘ m`; pairing stops at the shorter list. -/
def ballots (fs Q : List (Nat → Nat)) : List (Nat → Nat) :=
  List.zipWith (fun f m x => f (m x)) fs Q

theorem ballot_known (D : List Nat) :
    ∀ (fs Q : List (Nat → Nat)) (b : Nat → Nat), b ∈ ballots fs Q → Knows D Q b
  | [], _, _, hb => by simp [ballots] at hb
  | _ :: _, [], _, hb => by simp [ballots] at hb
  | f :: fs, m :: Q, b, hb => by
    simp only [ballots, List.zipWith_cons_cons, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact knows_comp f (knows_member (List.mem_cons_self))
    · exact knows_mono (fun r hr => List.mem_cons_of_mem _ hr) (ballot_known D fs Q b hb)

/-- **Ballot compression.** What the ballots know, the seats know. -/
theorem ballot_compression (D : List Nat) (Q fs : List (Nat → Nat)) (q : Nat → Nat)
    (h : Knows D (ballots fs Q) q) : Knows D Q q :=
  knows_of_known_members (fun b hb => ballot_known D fs Q b hb) h

/-- `q` is constant on the class of `x` under the single seat `m`, within `D`. -/
def Settled (D : List Nat) (q m : Nat → Nat) (x : Nat) : Prop :=
  ∀ y, y ∈ D → m y = m x → q y = q x

instance (D : List Nat) (q m : Nat → Nat) (x : Nat) : Decidable (Settled D q m x) := by
  unfold Settled; infer_instance

/-- The sincere ballot of seat `m` on `q`: `0` or `1` (by whether `q` is `0`) where `q` is
settled on the seat's class, `2` elsewhere. -/
def sincere (D : List Nat) (q m : Nat → Nat) (x : Nat) : Nat :=
  if Settled D q m x then (if q x = 0 then 0 else 1) else 2

/-- Settledness is a property of the seat's class: it transfers between data with equal seat
values. -/
theorem settled_transfer {D : List Nat} {q m : Nat → Nat} {x y : Nat} (hy : y ∈ D)
    (hm : m x = m y) (h : Settled D q m x) : Settled D q m y ∧ q x = q y :=
  have hqxy : q y = q x := h y hy hm.symm
  ⟨fun z hz hzy => (h z hz (hzy.trans hm.symm)).trans hqxy.symm, hqxy.symm⟩

/-- The sincere ballot is a ballot of its seat: on `D` it is a function of the seat's value. -/
theorem sincere_known (D : List Nat) (q m : Nat → Nat) : Knows D [m] (sincere D q m) := by
  intro x hx y hy hs
  have hm : m x = m y := hs m (by simp)
  by_cases hsx : Settled D q m x
  · obtain ⟨hsy, hq⟩ := settled_transfer hy hm hsx
    simp [sincere, hsx, hsy, hq]
  · have hsy : ¬ Settled D q m y := fun hsy =>
      hsx (settled_transfer hx hm.symm hsy).1
    simp [sincere, hsx, hsy]

/-- Parity of `parity + half` on four points. -/
def xorPH (x : Nat) : Nat := (parity x + half x) % 2

/-- **The converse of ballot compression fails.** `[parity, half]` exceeds on `xorPH`; both
sincere ballots are the constant `2` on the carrier, and the ballots of the constant map `2`
do not know `xorPH`. -/
theorem ballot_loses_exceeding :
    Exceeds [0, 1, 2, 3] [parity, half] xorPH ∧
    (∀ x, x ∈ [0, 1, 2, 3] →
      sincere [0, 1, 2, 3] xorPH parity x = 2 ∧ sincere [0, 1, 2, 3] xorPH half x = 2) ∧
    ¬ Knows [0, 1, 2, 3] (ballots [fun _ => 2, fun _ => 2] [parity, half]) xorPH := by
  decide

/-- A ballot map injective on the seats' two values loses nothing on this family. -/
theorem injective_ballot_keeps :
    Knows [0, 1, 2, 3] (ballots [fun v => 1 - v, fun v => 1 - v] [parity, half]) xorPH := by
  decide

/-! ## The legacy form of knowing -/

/-- The first datum of `D` with the same joint signature as `x` (default `0` off `D`): the
representative that the legacy joint presentation of the family assigns to `x`. -/
def classRep (D : List Nat) (Q : List (Nat → Nat)) (x : Nat) : Nat :=
  ((D.find? fun z => decide (sig Q z = sig Q x)).getD 0)

theorem classRep_sig (D : List Nat) (Q : List (Nat → Nat)) {x : Nat} (hx : x ∈ D) :
    sig Q (classRep D Q x) = sig Q x := by
  have hsome : (D.find? fun z => decide (sig Q z = sig Q x)).isSome = true :=
    List.find?_isSome.mpr ⟨x, hx, by simp⟩
  unfold classRep
  cases hf : D.find? fun z => decide (sig Q z = sig Q x) with
  | none => simp [hf] at hsome
  | some z =>
    have := List.find?_some hf
    simpa using this

/-- **Equivalence with the legacy form.** `Knows` agrees with factoring `q` through the
representative map `classRep`, which is how the legacy source defines knowing (there through
its joint presentation `pQ`). -/
theorem knows_iff_classRep (D : List Nat) (Q : List (Nat → Nat)) (q : Nat → Nat) :
    Knows D Q q ↔ FactorsOn D (classRep D Q) q := by
  constructor
  · intro h
    refine factors_of_determined D (classRep D Q) q fun x hx y hy he => h x hx y hy ?_
    rw [sigEq_iff_sig, ← classRep_sig D Q hx, ← classRep_sig D Q hy, he]
  · rintro ⟨g, hg⟩ x hx y hy hs
    have hrep : classRep D Q x = classRep D Q y := by
      simp only [classRep, (sigEq_iff_sig Q x y).mp hs]
    rw [← hg x hx, ← hg y hy, hrep]

end WitnessedDifference.FamilyKnowledge
