/-!
# Marked partition bridge (MUSE-IR-004 CP3), absorbed at 0.8.1.0.9

Core-only Lean 4 (no Mathlib, no imports). AuthorityEffect: None.

Absorption (Track 2 Slice B1, 2026-12-24): declaration-level census found
no existing Aleph owner for the probe-subset marked report or its
`~_P` characterization (see `fm/lean/Aleph/B1_B3_HYGIENE_CENSUS.md`).
Address: next leaf after `0.8.1.0.8.PartitionAppendObstruction` in the
0.8.1.0 finite-report sequence (FiniteReportIR .. PartitionAppendObstruction).
Source of record at census time:
`omega_engine_one_aleph_ir/distinctions/cp3/MarkedPartition.lean`
(blob `a2a443a989a15c54252c6921ea5d1a953b1b5d54` at `e1e9f819`).
Post-#1623 (main `3d93b2fa`) that path is gone (renamed) and the
source copy lives at `fm/lean/AlephIR/MarkedPartition.lean`
(blob `a7adaca7595a61e01c9c49c62fc18a44b8f8d4a6`, CRLF line endings;
content identical to the cp3 source modulo line endings, verified by
normalized diff). It is a root of the `AlephIR` lakefile library, so
until Jeremy retires it the two copies are duplicate owners of the
same root-namespace `MarkedPartition` declarations and must not be
co-imported into one environment (duplicate-owner fence and deletion
ledger in the census doc; no shim). Namespace `MarkedPartition`
and all declaration statements/proofs are preserved verbatim from the
source; only this header and the `#print axioms` census (expanded from
7 to all 20 theorems, exactly once each) differ.

Setting: words over `Nat` literals, probe set `P : List Nat` (membership
only; duplicates/order in `P` are irrelevant). `KEq u v` is equality of
the position equality relation K, length retained. `marked P w` is the
marked partition report: probed classes marked by their literal,
unlabelled classes named by first-occurrence index. (The Python model in
marked.py names unlabelled classes by rank among unlabelled classes;
that is a different canonical encoding of the same report. This file
proves the characterization for the encoding defined here; equivalence
of the two encodings' fibres is checked finitely in Python, not proved
here.)

Existing owner checked: `Aleph.«0.8.1.0.8.PartitionAppendObstruction»`
(namespace `Aleph.FiniteReport.IR`; the source header's
"Discovery/PartitionAppendObstruction.lean" address is stale) proves
recovery from the last-literal partition word plus append observations
for ALL literals (`append_observations_eq_iff`,
`adequate_partition_refinement_injective`) and the unmarked append
obstruction. It has no probe-subset P, no marked report, and no `~_P`
characterization; nothing below duplicates it. Declaration names are
disjoint from that module's.
-/

namespace MarkedPartition

/-- Index of first occurrence of `x` in `w` (0 if absent; only used for
    literals that occur). -/
def firstIdx : List Nat → Nat → Nat
  | [], _ => 0
  | a :: w, x => if a = x then 0 else firstIdx w x + 1

theorem getElem?_firstIdx_of_mem {w : List Nat} {a : Nat} (h : a ∈ w) :
    w[firstIdx w a]? = some a := by
  induction w with
  | nil => cases h
  | cons b w ih =>
    by_cases hb : b = a
    · subst hb; simp [firstIdx]
    · have hmem : a ∈ w := by
        cases h with
        | head => exact absurd rfl hb
        | tail _ h => exact h
      simp [firstIdx, hb, ih hmem]

theorem firstIdx_le_of_getElem? {w : List Nat} {a i : Nat}
    (h : w[i]? = some a) : firstIdx w a ≤ i := by
  induction w generalizing i with
  | nil => simp at h
  | cons b w ih =>
    by_cases hb : b = a
    · subst hb; simp [firstIdx]
    · cases i with
      | zero => simp at h; exact absurd h hb
      | succ i =>
        simp only [List.getElem?_cons_succ] at h
        simp [firstIdx, hb]
        exact ih h

theorem length_pos_of_getElem?_eq_some {w : List Nat} {a i : Nat}
    (h : w[i]? = some a) : i < w.length := by
  by_cases hlt : i < w.length
  · exact hlt
  · exfalso
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
    cases h

/-- Marked entry for literal `a` occurring in `w`. -/
def entry (P w : List Nat) (a : Nat) : Option Nat × Nat :=
  if a ∈ P then (some a, 0) else (none, firstIdx w a)

/-- The marked partition report. -/
def marked (P w : List Nat) : List (Option Nat × Nat) :=
  w.map (entry P w)

/-- Equality of K: same length, same position equality relation. -/
def KEq (u v : List Nat) : Prop :=
  u.length = v.length ∧
    ∀ i j, i < u.length → j < u.length → (u[i]? = u[j]? ↔ v[i]? = v[j]?)

/-- First-occurrence label presentation of K. -/
def firstLabels (w : List Nat) : List Nat := w.map (firstIdx w)

theorem marked_length (P w : List Nat) : (marked P w).length = w.length :=
  List.length_map _

theorem entry_fst_some_iff {P w : List Nat} {a p : Nat} :
    (entry P w a).1 = some p ↔ a = p ∧ p ∈ P := by
  by_cases ha : a ∈ P
  · have he : entry P w a = (some a, 0) := by simp [entry, ha]
    rw [he]
    constructor
    · intro h; have : a = p := Option.some.inj h; exact ⟨this, this ▸ ha⟩
    · intro h; rw [h.1]
  · have he : entry P w a = (none, firstIdx w a) := by simp [entry, ha]
    rw [he]
    constructor
    · intro h; cases h
    · intro h; exact absurd (h.1 ▸ h.2) ha

theorem firstIdx_eq_iff_of_mem {w : List Nat} {a b : Nat}
    (ha : a ∈ w) (hb : b ∈ w) :
    firstIdx w a = firstIdx w b ↔ a = b := by
  constructor
  · intro h
    have h1 := getElem?_firstIdx_of_mem ha
    have h2 := getElem?_firstIdx_of_mem hb
    rw [h] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  · intro h; rw [h]

theorem entry_eq_iff_of_mem {P w : List Nat} {a b : Nat}
    (ha : a ∈ w) (hb : b ∈ w) :
    entry P w a = entry P w b ↔ a = b := by
  by_cases haP : a ∈ P <;> by_cases hbP : b ∈ P
  · have ea : entry P w a = (some a, 0) := by simp [entry, haP]
    have eb : entry P w b = (some b, 0) := by simp [entry, hbP]
    rw [ea, eb]
    constructor
    · intro h; exact Option.some.inj (congrArg Prod.fst h)
    · intro h; rw [h]
  · have ea : entry P w a = (some a, 0) := by simp [entry, haP]
    have eb : entry P w b = (none, firstIdx w b) := by simp [entry, hbP]
    rw [ea, eb]
    constructor
    · intro h; cases congrArg Prod.fst h
    · intro h; rw [h] at haP; exact absurd haP hbP
  · have ea : entry P w a = (none, firstIdx w a) := by simp [entry, haP]
    have eb : entry P w b = (some b, 0) := by simp [entry, hbP]
    rw [ea, eb]
    constructor
    · intro h; cases congrArg Prod.fst h
    · intro h; exact absurd (h.symm ▸ hbP) haP
  · have ea : entry P w a = (none, firstIdx w a) := by simp [entry, haP]
    have eb : entry P w b = (none, firstIdx w b) := by simp [entry, hbP]
    rw [ea, eb]
    exact ⟨fun h => (firstIdx_eq_iff_of_mem ha hb).mp (congrArg Prod.snd h),
      fun h => by rw [h]⟩

/-- Cross-word first-occurrence indices agree under KEq at a shared
    position. This is the old-old pair step. -/
theorem firstIdx_cross_eq {u v : List Nat} {a b i : Nat}
    (hK : KEq u v) (hu : u[i]? = some a) (hv : v[i]? = some b) :
    firstIdx u a = firstIdx v b := by
  have hi : i < u.length := length_pos_of_getElem?_eq_some hu
  have hmem_u : a ∈ u := List.mem_iff_getElem?.mpr ⟨i, hu⟩
  have hmem_v : b ∈ v := List.mem_iff_getElem?.mpr ⟨i, hv⟩
  have hfu := getElem?_firstIdx_of_mem hmem_u
  have hfv := getElem?_firstIdx_of_mem hmem_v
  have hfu_lt : firstIdx u a < u.length := length_pos_of_getElem?_eq_some hfu
  have hfv_lt : firstIdx v b < u.length := by
    rw [hK.1]; exact length_pos_of_getElem?_eq_some hfv
  apply Nat.le_antisymm
  · -- firstIdx u a ≤ firstIdx v b: v[firstIdx v b] = b, so by KEq
    -- u[firstIdx v b] = a, and firstIdx u a is minimal such.
    apply firstIdx_le_of_getElem?
    have h := (hK.2 (firstIdx v b) i hfv_lt hi).mpr (by rw [hfv, hv])
    rw [hu] at h; exact h
  · apply firstIdx_le_of_getElem?
    have h := (hK.2 (firstIdx u a) i hfu_lt hi).mp (by rw [hfu, hu])
    rw [hv] at h; exact h

/-- Conditions equivalent to marked equality: KEq plus probed marks. -/
def MarkedConditions (P u v : List Nat) : Prop :=
  KEq u v ∧ ∀ (i p : Nat), p ∈ P → (u[i]? = some p ↔ v[i]? = some p)

theorem marked_eq_iff_conditions {P u v : List Nat} :
    marked P u = marked P v ↔ MarkedConditions P u v := by
  constructor
  · intro h
    have hlen : u.length = v.length := by
      have := congrArg List.length h
      rwa [marked_length, marked_length] at this
    -- pointwise entry equality
    have hpoint : ∀ (i a b : Nat), u[i]? = some a → v[i]? = some b →
        entry P u a = entry P v b := by
      intro i a b hu hv
      have := congrArg (fun l => l[i]?) h
      simp only [marked, List.getElem?_map, hu, hv, Option.map_some] at this
      exact Option.some.inj this
    constructor
    · refine ⟨hlen, fun i j hi hj => ?_⟩
      obtain ⟨a, ha⟩ : ∃ a, u[i]? = some a :=
        ⟨u[i], List.getElem?_eq_getElem hi⟩
      obtain ⟨b, hb⟩ : ∃ b, u[j]? = some b :=
        ⟨u[j], List.getElem?_eq_getElem hj⟩
      obtain ⟨a', ha'⟩ : ∃ a', v[i]? = some a' :=
        ⟨v[i]'(by rw [← hlen]; exact hi),
          List.getElem?_eq_getElem _⟩
      obtain ⟨b', hb'⟩ : ∃ b', v[j]? = some b' :=
        ⟨v[j]'(by rw [← hlen]; exact hj),
          List.getElem?_eq_getElem _⟩
      have hmem : ∀ {w : List Nat} {x : Nat} {k : Nat},
          w[k]? = some x → x ∈ w :=
        fun hk => List.mem_iff_getElem?.mpr ⟨_, hk⟩
      constructor
      · intro hEq
        rw [ha, hb] at hEq
        have hab : a = b := Option.some.inj hEq
        have e1 := hpoint i a a' ha ha'
        have e2 := hpoint j b b' hb hb'
        rw [hab] at e1
        -- entry P v a' = entry P v b' via entry P u b
        have : entry P v a' = entry P v b' := e1.symm.trans e2
        have : a' = b' :=
          (entry_eq_iff_of_mem (hmem ha') (hmem hb')).mp this
        rw [ha', hb', this]
      · intro hEq
        rw [ha', hb'] at hEq
        have hab : a' = b' := Option.some.inj hEq
        have e1 := hpoint i a a' ha ha'
        have e2 := hpoint j b b' hb hb'
        rw [hab] at e1
        have : entry P u a = entry P u b := e1.trans e2.symm
        have : a = b :=
          (entry_eq_iff_of_mem (hmem ha) (hmem hb)).mp this
        rw [ha, hb, this]
    · intro i p hp
      constructor
      · intro hu
        by_cases hi : i < v.length
        · obtain ⟨b, hb⟩ : ∃ b, v[i]? = some b :=
            ⟨v[i], List.getElem?_eq_getElem hi⟩
          have e := hpoint i p b hu hb
          have : (entry P v b).1 = some p := by
            rw [← e]; simp [entry, hp]
          have hb_eq : b = p := (entry_fst_some_iff.mp this).1
          rw [hb, hb_eq]
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
          -- u[i] = p but i ≥ v.length = u.length: contradiction
          have : i < u.length := length_pos_of_getElem?_eq_some hu
          omega
      · intro hv
        by_cases hi : i < u.length
        · obtain ⟨a, ha⟩ : ∃ a, u[i]? = some a :=
            ⟨u[i], List.getElem?_eq_getElem hi⟩
          have e := hpoint i a p ha hv
          have : (entry P u a).1 = some p := by
            rw [e]; simp [entry, hp]
          have ha_eq : a = p := (entry_fst_some_iff.mp this).1
          rw [ha, ha_eq]
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
          have : i < v.length := length_pos_of_getElem?_eq_some hv
          omega
  · rintro ⟨hK, hmarks⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i < u.length
    · obtain ⟨a, ha⟩ : ∃ a, u[i]? = some a :=
        ⟨u[i], List.getElem?_eq_getElem hi⟩
      obtain ⟨b, hb⟩ : ∃ b, v[i]? = some b :=
        ⟨v[i]'(by rw [← hK.1]; exact hi), List.getElem?_eq_getElem _⟩
      simp only [marked, List.getElem?_map, ha, hb, Option.map_some]
      congr 1
      by_cases haP : a ∈ P
      · have hb_eq : b = a := by
          have := (hmarks i a haP).mp ha
          rw [hb] at this; exact Option.some.inj this
        simp [entry, haP, hb_eq]
      · have hbP : b ∉ P := by
          intro hbP
          have := (hmarks i b hbP).mpr hb
          rw [ha] at this
          exact haP (Option.some.inj this ▸ hbP)
        simp [entry, haP, hbP, firstIdx_cross_eq hK ha hb]
    · have hi' : v.length ≤ i := by rw [← hK.1]; exact Nat.le_of_not_lt hi
      simp [marked, List.getElem?_eq_none (Nat.le_of_not_lt hi),
        List.getElem?_eq_none hi']

/-- Conditions imply all probed futures agree: old-old / old-new /
    new-new pair classification. -/
theorem conditions_all_futures {P u v : List Nat}
    (h : MarkedConditions P u v) :
    ∀ z : List Nat, (∀ a ∈ z, a ∈ P) → KEq (u ++ z) (v ++ z) := by
  obtain ⟨hK, hmarks⟩ := h
  intro z hz
  refine ⟨by simp [hK.1], fun i j hi hj => ?_⟩
  simp only [List.length_append] at hi hj
  -- literal at a position of u++z / v++z, classified old vs new
  by_cases hi_old : i < u.length <;> by_cases hj_old : j < u.length
  · -- old-old
    rw [List.getElem?_append_left hi_old, List.getElem?_append_left hj_old,
      List.getElem?_append_left (by rw [← hK.1]; exact hi_old),
      List.getElem?_append_left (by rw [← hK.1]; exact hj_old)]
    exact hK.2 i j hi_old hj_old
  · -- old-new: new literal c ∈ z ⊆ P; equality iff old literal is c
    obtain ⟨a, ha⟩ : ∃ a, u[i]? = some a :=
      ⟨u[i], List.getElem?_eq_getElem hi_old⟩
    obtain ⟨b, hb⟩ : ∃ b, v[i]? = some b :=
      ⟨v[i]'(by rw [← hK.1]; exact hi_old), List.getElem?_eq_getElem _⟩
    have hj_new : j - u.length < z.length := by omega
    obtain ⟨c, hc⟩ : ∃ c, z[j - u.length]? = some c :=
      ⟨z[j - u.length], List.getElem?_eq_getElem hj_new⟩
    have hcP : c ∈ P := hz c (List.mem_iff_getElem?.mpr ⟨_, hc⟩)
    have e_u : (u ++ z)[j]? = some c := by
      rw [List.getElem?_append_right (Nat.le_of_not_lt hj_old)]; exact hc
    have e_v : (v ++ z)[j]? = some c := by
      rw [List.getElem?_append_right (hK.1 ▸ Nat.le_of_not_lt hj_old)]
      have : j - v.length = j - u.length := by rw [hK.1]
      rw [this]; exact hc
    have e_ui : (u ++ z)[i]? = u[i]? := List.getElem?_append_left hi_old
    have e_vi : (v ++ z)[i]? = v[i]? :=
      List.getElem?_append_left (hK.1 ▸ hi_old)
    rw [e_ui, e_vi, e_u, e_v, ha, hb]
    constructor
    · intro hEq
      have : a = c := Option.some.inj hEq
      have := (hmarks i c hcP).mp (by rw [ha, this])
      rw [hb] at this; rw [Option.some.inj this]
    · intro hEq
      have : b = c := Option.some.inj hEq
      have := (hmarks i c hcP).mpr (by rw [hb, this])
      rw [ha] at this; rw [Option.some.inj this]
  · -- new-old: symmetric to old-new
    obtain ⟨a, ha⟩ : ∃ a, u[j]? = some a :=
      ⟨u[j], List.getElem?_eq_getElem hj_old⟩
    obtain ⟨b, hb⟩ : ∃ b, v[j]? = some b :=
      ⟨v[j]'(by rw [← hK.1]; exact hj_old), List.getElem?_eq_getElem _⟩
    have hi_new : i - u.length < z.length := by omega
    obtain ⟨c, hc⟩ : ∃ c, z[i - u.length]? = some c :=
      ⟨z[i - u.length], List.getElem?_eq_getElem hi_new⟩
    have hcP : c ∈ P := hz c (List.mem_iff_getElem?.mpr ⟨_, hc⟩)
    have e_u : (u ++ z)[i]? = some c := by
      rw [List.getElem?_append_right (Nat.le_of_not_lt hi_old)]; exact hc
    have e_v : (v ++ z)[i]? = some c := by
      rw [List.getElem?_append_right (hK.1 ▸ Nat.le_of_not_lt hi_old)]
      have : i - v.length = i - u.length := by rw [hK.1]
      rw [this]; exact hc
    have e_uj : (u ++ z)[j]? = u[j]? := List.getElem?_append_left hj_old
    have e_vj : (v ++ z)[j]? = v[j]? :=
      List.getElem?_append_left (hK.1 ▸ hj_old)
    rw [e_uj, e_vj, e_u, e_v, ha, hb]
    constructor
    · intro hEq
      have : c = a := Option.some.inj hEq
      have := (hmarks j c hcP).mp (by rw [ha, ← this])
      rw [hb] at this; rw [Option.some.inj this]
    · intro hEq
      have : c = b := Option.some.inj hEq
      have := (hmarks j c hcP).mpr (by rw [hb, ← this])
      rw [ha] at this; rw [Option.some.inj this]
  · -- new-new: same suffix z on both sides
    rw [List.getElem?_append_right (Nat.le_of_not_lt hi_old),
      List.getElem?_append_right (Nat.le_of_not_lt hj_old),
      List.getElem?_append_right (hK.1 ▸ Nat.le_of_not_lt hi_old),
      List.getElem?_append_right (hK.1 ▸ Nat.le_of_not_lt hj_old),
      show i - v.length = i - u.length by rw [hK.1],
      show j - v.length = j - u.length by rw [hK.1]]

/-- Singleton profile (empty suffix plus one probed append each)
    implies the conditions. The mark at position i is read off the
    old-new pair (i, length) in K(x ++ [p]). -/
theorem conditions_of_singleton {P u v : List Nat}
    (hbase : KEq u v)
    (happ : ∀ p ∈ P, KEq (u ++ [p]) (v ++ [p])) :
    MarkedConditions P u v := by
  refine ⟨hbase, fun i p hp => ?_⟩
  have h := happ p hp
  by_cases hi : i < u.length
  · have hlen : (u ++ [p]).length = u.length + 1 := by simp
    have key := h.2 i u.length (by omega) (by omega)
    have e_u_new : (u ++ [p])[u.length]? = some p := by
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
    have e_v_new : (v ++ [p])[u.length]? = some p := by
      rw [List.getElem?_append_right (Nat.le_of_eq hbase.1.symm)]
      have : u.length - v.length = 0 := by rw [hbase.1]; simp
      rw [this]; simp
    have e_ui : (u ++ [p])[i]? = u[i]? := List.getElem?_append_left hi
    have e_vi : (v ++ [p])[i]? = v[i]? :=
      List.getElem?_append_left (hbase.1 ▸ hi)
    rw [e_ui, e_vi, e_u_new, e_v_new] at key
    exact key
  · have hu_none : u[i]? = none :=
      List.getElem?_eq_none (Nat.le_of_not_lt hi)
    have hv_none : v[i]? = none :=
      List.getElem?_eq_none (by rw [← hbase.1]; exact Nat.le_of_not_lt hi)
    simp [hu_none, hv_none]

/-- Characterization, all-futures form: marked equality iff ~_P. -/
theorem marked_eq_iff_all_futures {P u v : List Nat} :
    marked P u = marked P v ↔
      ∀ z : List Nat, (∀ a ∈ z, a ∈ P) → KEq (u ++ z) (v ++ z) := by
  constructor
  · intro h
    exact conditions_all_futures (marked_eq_iff_conditions.mp h)
  · intro h
    apply marked_eq_iff_conditions.mpr
    apply conditions_of_singleton
    · have := h [] (by simp)
      simpa using this
    · intro p hp
      exact h [p] (by simp [hp])

/-- Characterization, singleton form. -/
theorem marked_eq_iff_singleton {P u v : List Nat} :
    marked P u = marked P v ↔
      KEq u v ∧ ∀ p ∈ P, KEq (u ++ [p]) (v ++ [p]) := by
  constructor
  · intro h
    have hc := marked_eq_iff_conditions.mp h
    refine ⟨hc.1, fun p hp => ?_⟩
    exact conditions_all_futures hc [p] (by simp [hp])
  · rintro ⟨hbase, happ⟩
    exact marked_eq_iff_conditions.mpr (conditions_of_singleton hbase happ)

/-- Marked report determines K(x ++ [p]) for probed p. -/
theorem marked_determines_append_probe {P u v : List Nat} {p : Nat}
    (h : marked P u = marked P v) (hp : p ∈ P) :
    KEq (u ++ [p]) (v ++ [p]) :=
  (marked_eq_iff_singleton.mp h).2 p hp

/-- Marked refines K. -/
theorem marked_refines_k {P u v : List Nat}
    (h : marked P u = marked P v) : KEq u v :=
  (marked_eq_iff_singleton.mp h).1

/-- K alone does not determine K(x ++ [p]): smallest counterexample. -/
theorem k_alone_not_determine :
    KEq [7] [8] ∧ ¬ KEq ([7] ++ [7]) ([8] ++ [7]) := by
  constructor
  · refine ⟨rfl, fun i j hi hj => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0; subst hj0; simp
  · intro h
    have key := h.2 0 1 (by simp) (by simp)
    exact absurd (key.mp rfl) (by decide)

/-- Universal property: any report refining K and stable under probed
    appends identifies at least as much as the marked report (marked is
    coarsest such). Induced operations on the realized image and decoder
    extension beyond the image are NOT asserted here; see PROOF.md. -/
theorem universal_coarsest {P : List Nat} {R : Type} (report : List Nat → R)
    (refines : ∀ u v, report u = report v → KEq u v)
    (stable : ∀ p ∈ P, ∀ u v, report u = report v →
      report (u ++ [p]) = report (v ++ [p]))
    {u v : List Nat} (h : report u = report v) :
    marked P u = marked P v := by
  apply marked_eq_iff_singleton.mpr
  exact ⟨refines u v h, fun p hp => refines _ _ (stable p hp u v h)⟩

/-- Probe threshold, sufficiency: at most one unprobed literal (every
    literal is probed or equals c) makes marked injective. -/
theorem injective_of_at_most_one_unprobed {P : List Nat} {c : Nat}
    (hP : ∀ a, a ∈ P ∨ a = c) {u v : List Nat}
    (h : marked P u = marked P v) : u = v := by
  obtain ⟨hK, hmarks⟩ := marked_eq_iff_conditions.mp h
  apply List.ext_getElem?
  intro i
  by_cases hi : i < u.length
  · obtain ⟨a, ha⟩ : ∃ a, u[i]? = some a :=
      ⟨u[i], List.getElem?_eq_getElem hi⟩
    obtain ⟨b, hb⟩ : ∃ b, v[i]? = some b :=
      ⟨v[i]'(by rw [← hK.1]; exact hi), List.getElem?_eq_getElem _⟩
    rw [ha, hb]
    congr 1
    cases hP a with
    | inl haP =>
      have := (hmarks i a haP).mp ha
      rw [hb] at this; exact (Option.some.inj this).symm
    | inr hac =>
      cases hP b with
      | inl hbP =>
        have := (hmarks i b hbP).mpr hb
        rw [ha] at this
        exact Option.some.inj this
      | inr hbc => rw [hac, hbc]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi),
      List.getElem?_eq_none (by rw [← hK.1]; exact Nat.le_of_not_lt hi)]

/-- Probe threshold, necessity / fresh unprobed failure: two distinct
    unprobed literals have the same marked report. Smallest case. -/
theorem fresh_unprobed_failure {P : List Nat} {c d : Nat}
    (hc : c ∉ P) (hd : d ∉ P) (hcd : c ≠ d) :
    marked P [c] = marked P [d] ∧ [c] ≠ [d] := by
  constructor
  · simp [marked, entry, hc, hd, firstIdx]
  · simp [hcd]

/-- First-occurrence labels present K exactly. -/
theorem firstLabels_eq_iff {u v : List Nat} :
    firstLabels u = firstLabels v ↔ KEq u v := by
  constructor
  · intro h
    have hlen : u.length = v.length := by
      have := congrArg List.length h
      simpa [firstLabels] using this
    have hpoint : ∀ (i a b : Nat), u[i]? = some a → v[i]? = some b →
        firstIdx u a = firstIdx v b := by
      intro i a b hu hv
      have := congrArg (fun l => l[i]?) h
      simp only [firstLabels, List.getElem?_map, hu, hv, Option.map_some] at this
      exact Option.some.inj this
    refine ⟨hlen, fun i j hi hj => ?_⟩
    obtain ⟨a, ha⟩ : ∃ a, u[i]? = some a :=
      ⟨u[i], List.getElem?_eq_getElem hi⟩
    obtain ⟨b, hb⟩ : ∃ b, u[j]? = some b :=
      ⟨u[j], List.getElem?_eq_getElem hj⟩
    obtain ⟨a', ha'⟩ : ∃ a', v[i]? = some a' :=
      ⟨v[i]'(by rw [← hlen]; exact hi), List.getElem?_eq_getElem _⟩
    obtain ⟨b', hb'⟩ : ∃ b', v[j]? = some b' :=
      ⟨v[j]'(by rw [← hlen]; exact hj), List.getElem?_eq_getElem _⟩
    have hmem : ∀ {w : List Nat} {x : Nat} {k : Nat},
        w[k]? = some x → x ∈ w :=
      fun hk => List.mem_iff_getElem?.mpr ⟨_, hk⟩
    constructor
    · intro hEq
      rw [ha, hb] at hEq
      have hab : a = b := Option.some.inj hEq
      have e1 := hpoint i a a' ha ha'
      have e2 := hpoint j b b' hb hb'
      rw [hab] at e1
      have : firstIdx v a' = firstIdx v b' := e1.symm.trans e2
      have : a' = b' :=
        (firstIdx_eq_iff_of_mem (hmem ha') (hmem hb')).mp this
      rw [ha', hb', this]
    · intro hEq
      rw [ha', hb'] at hEq
      have hab : a' = b' := Option.some.inj hEq
      have e1 := hpoint i a a' ha ha'
      have e2 := hpoint j b b' hb hb'
      rw [hab] at e1
      have : firstIdx u a = firstIdx u b := e1.trans e2.symm
      have : a = b :=
        (firstIdx_eq_iff_of_mem (hmem ha) (hmem hb)).mp this
      rw [ha, hb, this]
  · intro hK
    apply List.ext_getElem?
    intro i
    by_cases hi : i < u.length
    · obtain ⟨a, ha⟩ : ∃ a, u[i]? = some a :=
        ⟨u[i], List.getElem?_eq_getElem hi⟩
      obtain ⟨b, hb⟩ : ∃ b, v[i]? = some b :=
        ⟨v[i]'(by rw [← hK.1]; exact hi), List.getElem?_eq_getElem _⟩
      simp only [firstLabels, List.getElem?_map, ha, hb, Option.map_some]
      congr 1
      exact firstIdx_cross_eq hK ha hb
    · have hu : u[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
      have hv : v[i]? = none :=
        List.getElem?_eq_none (by rw [← hK.1]; exact Nat.le_of_not_lt hi)
      simp [firstLabels, hu, hv]

#print axioms getElem?_firstIdx_of_mem
#print axioms firstIdx_le_of_getElem?
#print axioms length_pos_of_getElem?_eq_some
#print axioms marked_length
#print axioms entry_fst_some_iff
#print axioms firstIdx_eq_iff_of_mem
#print axioms entry_eq_iff_of_mem
#print axioms firstIdx_cross_eq
#print axioms marked_eq_iff_conditions
#print axioms conditions_all_futures
#print axioms conditions_of_singleton
#print axioms marked_eq_iff_all_futures
#print axioms marked_eq_iff_singleton
#print axioms marked_determines_append_probe
#print axioms marked_refines_k
#print axioms k_alone_not_determine
#print axioms universal_coarsest
#print axioms injective_of_at_most_one_unprobed
#print axioms fresh_unprobed_failure
#print axioms firstLabels_eq_iff

end MarkedPartition
