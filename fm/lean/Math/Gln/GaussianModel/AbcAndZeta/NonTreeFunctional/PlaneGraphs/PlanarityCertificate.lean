import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.PlaneGraphs.Discs
import Gln.ForMathlib.Combinatorics.SurfaceMap.PlanarityTest

open Finset Classical

namespace PlaneNet

variable {A V G : Type} [Group G] {N e : ℕ}

abbrev EdgeCertificate (N : ℕ) := Bool → insertNone (range N ×ˢ range N)

theorem card_edgeCertificate : Fintype.card (EdgeCertificate N) = (N * N + 1) ^ 2 := by
  simp [-mem_insertNone]

instance : Nonempty (EdgeCertificate N) := ⟨fun _ => ⟨none, none_mem_insertNone⟩⟩

variable (c : A → EdgeCertificate N) (T : ℕ)

def certifiedState : Dart (Fin (e + 1) ⊕ A) → Option (ℕ × ℕ)
  | (.inl i, true) => some (e - i, e - i)
  | (.inl i, false) => if i = 0 then some (e + T + 1, 0) else none
  | (.inr a, b) => c a b

@[mk_iff] structure IsConsistentAt (x : List (Dart (Fin (e + 1) ⊕ A)))
    (d : Dart (Fin (e + 1) ⊕ A)) : Prop where
  other : ∀ a ∈ x, (∀ i, a ≠ (.inl i, true)) ∧ ¬(markOf (certifiedState c T) a).IsEntry
  encloses : (markOf (certifiedState c T) d).Encloses (x.map (markOf (certifiedState c T)))

def PassesPlanarityTest (l : List (Dart (Fin (e + 1) ⊕ EdgeCertificate N))) : Prop :=
  ∃ x d, l = x ++ [d] ∧ ∃ T, IsConsistentAt id T x d

variable {c T} {M rest : V → List (Dart (Fin (e + 1) ⊕ A))} {ent : V → Dart (Fin (e + 1) ⊕ A)}
  {w : List (Dart (Fin (e + 1) ⊕ A))} {d : Dart (Fin (e + 1) ⊕ A)}

theorem isEntry_leg {i : Fin (e + 1)} {b} :
    (markOf (certifiedState c T) (.inl i, b)).IsEntry ↔ i = 0 ∧ b = false := by
  cases b <;> grind [markOf, certifiedState, Dart.flip, TourMark.IsEntry]

theorem passes_map :
    PassesPlanarityTest ((w ++ [d]).map (renameEdges c)) ↔ ∃ T, IsConsistentAt c T w d := by
  have marks (T) : ∀ y : Dart (Fin (e + 1) ⊕ A),
      markOf (certifiedState id T) (renameEdges c y) = markOf (certifiedState c T) y := by
    rintro ⟨_ | _, _ | _⟩ <;> rfl
  have outer (y : Dart (Fin (e + 1) ⊕ A)) (i) :
      renameEdges c y = (.inl i, true) ↔ y = (.inl i, true) := by
    obtain ⟨_ | _, _⟩ := y <;> simp
  calc PassesPlanarityTest ((w ++ [d]).map (renameEdges c))
    _ ↔ ∃ T, IsConsistentAt id T (w.map (renameEdges c)) (renameEdges c d) := by
      simp [PassesPlanarityTest, and_assoc, -Prod.exists]
    _ ↔ ∃ T, IsConsistentAt c T w d := by
      simp only [isConsistentAt_iff, List.forall_mem_map, List.map_map, Function.comp_def, ne_eq,
        marks, outer]

variable (A e) in
abbrev outerEnds : List (Dart (Fin (e + 1) ⊕ A)) := ((legDarts A (e + 1)).map Dart.flip).reverse

theorem isRun_outerEnds {ν} (chords : ∀ i ≠ 0, ν (.inl i, false) = none) :
    IsRun True (0, 0) ((outerEnds A e).map (markOf ν)) (e + T + 2, 0) ↔
      ν (.inl 0, false) = some (e + T + 1, 0) ∧ ∀ i, ν (.inl i, true) = some (e - i, e - i) := by
  have marks : (outerEnds A e).map (markOf ν) =
      (List.ofFn fun i : Fin e => (ν (.inl i.succ, true), none)).reverse ++
        [(ν (.inl 0, true), ν (.inl 0, false))] := by
    simp [legDarts, markOf, Dart.flip, chords, Function.comp_def]
  have last (p o) : IsRun True (e, e) [(p, o)] (e + T + 2, 0) ↔
      o = some (e + T + 1, 0) ∧ p = some (e, e) := by
    simp only [IsRun, exists_eq_right]
    grind [cases IsStep, intro IsStep]
  simp [marks, isRun_append, isRun_opens, last, Fin.forall_fin_succ, and_assoc, and_comm,
    and_left_comm, -IsRun, -Prod.exists]

variable [Fintype V]

variable (M rest ent w) in
structure IsCompleteTour : Prop where
  forest : IsEntryForest M rest ent
  closes : ClosesInside M
  outer (v i) : (.inl i, true) ∉ M v
  leg (v i b) : ent v = (.inl i, b) → i = 0 ∧ b = false
  tour : IsTour rest ent univ (outerEnds A e) w

theorem IsEntryForest.exists_isCompleteTour (forest : IsEntryForest M rest ent)
    (closes : ClosesInside M) (outer : ∀ v i, (.inl i, true) ∉ M v)
    (leg : ∀ v i, (ent v).1 = .inl i → i = 0) : ∃ w, IsCompleteTour M rest ent w := by
  have root (v i b) (eq : ent v = (.inl i, b)) : i = 0 ∧ b = false := by
    grind [forest.mem_iff, outer v i]
  let rim := Multiset.ofList (outerEnds A e)
  have balance (v) :
      rim.count (ent v).flip + (dartsOf M).count (ent v).flip = (dartsOf M).count (ent v) := by
    rcases eq : ent v with ⟨i | a, b⟩
    ·
      obtain ⟨rfl, rfl⟩ := root v i b eq
      have once : rim.count (.inl 0, true) = 1 := by
        simp [rim, legDarts, Dart.flip, List.count_eq_zero_of_not_mem]
      show rim.count (.inl 0, true) + (dartsOf M).count (.inl 0, true) = _
      rw [once, closes.count_inl, add_comm]
    ·
      have absent : rim.count (.inr a, !b) = 0 := by simp [rim, legDarts, Dart.flip]
      show rim.count (.inr a, !b) + (dartsOf M).count (.inr a, !b) = _
      rw [absent, closes.count_inr, zero_add]
  obtain ⟨w, tour⟩ : ∃ w, IsTour rest ent univ (outerEnds A e) w := forest.exists_isTour fun v => by
    simpa only [rim, Multiset.count_sum', Multiset.coe_count, List.count_eq_countP,
      Bool.beq_eq_decide_eq] using balance v
  exact ⟨w, forest, closes, outer, root, tour⟩

namespace IsCompleteTour
variable (h : IsCompleteTour M rest ent w)
include h

theorem coe_eq : Multiset.ofList w = dartsOf M + .map Dart.flip (legDarts A (e + 1)) := by
  simp [h.tour.coe_eq h.forest, add_comm]

theorem mem_iff : d ∈ w ↔ (∃ v, d ∈ M v) ∨ ∃ i, d = (.inl i, true) := by
  simpa [legDarts, Dart.flip, eq_comm, -List.ofFn_succ] using congr(d ∈ $h.coe_eq)

theorem flip_mem {v} (mem : d ∈ M v) : d.flip ∈ w := by
  obtain ⟨i | a, b⟩ := d
  · cases b <;> simp_all [h.mem_iff, h.outer, Dart.flip]
  · have occurs : (.inr a, b) ∈ dartsOf M := by simpa using ⟨v, mem⟩
    rw [← Multiset.count_pos, ← h.closes.count_inr, Multiset.count_pos] at occurs
    simpa [h.mem_iff, Dart.flip] using occurs

theorem excess_eq (planar : IsPlanar M (legDarts A (e + 1))) :
    excess Dart.flip (.ofList w) = 0 := by
  rw [h.coe_eq, map_add, excess_map_self Dart.flip_flip, planar.excess_eq, add_neg_cancel]

theorem conjClass_le {θ ψ : _ → G} (kill : ∀ v, ψ (ent v).1 = 1)
    (same : ∀ a, (∀ v, a ≠ (ent v).1) → θ a = ψ a) :
    conjClass (wordValue θ (legDarts A (e + 1)) * wordValue ψ w) ≤
      ∏ v, conjClass (wordValue θ (M v)) := by
  have kept : ∀ d ∈ outerEnds A e, d ∉ Set.range ent := by
    simpa [legDarts, Dart.flip, -List.ofFn_succ] using by grind [h.leg]
  grw [h.tour.conjClass_le h.forest kill same, List.filter_eq_self.2 (by simpa using kept),
    wordValue_reverse_map_flip, mul_inv_cancel, conjClass_one, one_mul]

section
variable (consistent : ∀ v, ∃ T, IsConsistentAt c T (rest v) (ent v))
include consistent

theorem exists_common_time :
    ∃ r T, ent r = (.inl 0, false) ∧ ∀ v, IsConsistentAt c T (rest v) (ent v) := by
  have once : ∑ v, (Multiset.ofList (M v)).count (.inl 0, false) = 1 := by
    simp [← Multiset.count_sum', h.closes.count_inl, h.outer, -Multiset.coe_count]
  obtain ⟨r, mem⟩ : ∃ r, (.inl 0, false) ∈ M r := by
    simpa [-Multiset.coe_count] using exists_ne_zero_of_sum_ne_zero (once.trans_ne one_ne_zero)
  have only (v) : (.inl 0, false) ∈ M v → v = r := by
    have both := sum_le_one_iff.1 once.le v r (mem_univ v) (mem_univ r)
    exact fun mem' => (both (Multiset.count_ne_zero.2 mem') (Multiset.count_ne_zero.2 mem)).1
  obtain ⟨T, root⟩ := consistent r
  have last : (.inl 0, false) ∉ rest r := fun inside =>
    (root.other _ inside).2 (isEntry_leg.2 ⟨rfl, rfl⟩)
  refine ⟨r, T, ((h.forest.mem_iff.1 mem).resolve_left last).symm, fun v => ?_⟩
  obtain rfl | ne := eq_or_ne v r
  · exact root
  obtain ⟨T', other⟩ := consistent v
  have same : ∀ d ∈ M v, markOf (certifiedState c T) d = markOf (certifiedState c T') d := by
    rintro ⟨i | _, b⟩ mem
    · have off : i ≠ 0 := by cases b <;> grind only [only v, h.outer v 0]
      cases b <;> simp [markOf, certifiedState, Dart.flip, off]
    · rfl
  have inside (d) (hd : d ∈ rest v) := same d (h.forest.mem_iff.2 (.inl hd))
  refine ⟨fun d hd => inside d hd ▸ other.other d hd, ?_⟩
  rw [same _ (h.forest.mem_iff.2 (.inr rfl)), List.map_congr_left inside]
  exact other.encloses

theorem exists_hasFaces_certifiedState : ∃ T F, HasFaces (certifiedState c T) w F ∧ F w.length = 0 ∧
    ∀ d, d ∈ w ∨ d.flip ∈ w → ((markOf (certifiedState c T) d).IsEntry ↔ d ∈ Set.range ent) := by
  obtain ⟨r, T, root, all⟩ := h.exists_common_time consistent
  let μ := markOf (certifiedState (e := e) c T)
  have marked (d) (hd : d ∈ w ∨ d.flip ∈ w) : (μ d).IsEntry ↔ d ∈ Set.range ent := by
    refine ⟨fun entry => ?_, fun ⟨v, eq⟩ => eq ▸ (all v).encloses.isEntry⟩
    obtain ⟨i | a, b⟩ := d
    · grind [isEntry_leg]
    obtain ⟨v, mem⟩ : ∃ v, (.inr a, b) ∈ M v := by
      grind [h.mem_iff, h.flip_mem (d := (.inr a, !b)), Dart.flip]
    grind [(all v).other, h.forest.mem_iff]
  have first : IsRun True (0, 0) ((outerEnds A e).map μ) (e + T + 2, 0) :=
    (isRun_outerEnds fun _ ne => if_neg ne).2 ⟨rfl, fun _ => rfl⟩
  obtain ⟨F, faces, last⟩ := isRun_iff_hasFaces.1 <|
    (h.tour.isRun_iff (by grind [Dart.flip_flip])).2 ⟨first, fun v _ => (all v).encloses⟩
  exact ⟨T, F, faces, congr($last.2).symm, marked⟩

theorem isDisc : IsDisc M (legDarts A (e + 1)) := by
  obtain ⟨T, F, faces, last, marked⟩ := h.exists_hasFaces_certifiedState consistent
  have planar : IsPlanar M (legDarts A (e + 1)) := fun G _ θ => by
    let ψ (a) : G := if ∃ v, a = (ent v).1 then 1 else θ a
    have pair (d) (hd : d ∈ w) : certifiedState c T d = none → d.flip ∈ w := by
      grind [h.mem_iff, h.flip_mem, certifiedState]
    have kill (v) : ψ (ent v).1 = 1 := if_pos ⟨v, rfl⟩
    have one : wordValue ψ w = 1 := by
      simpa [last] using faces.wordValue_take pair le_rfl fun d hd entry =>
        ((marked d hd).1 entry).elim fun v eq => eq ▸ kill v
    simpa [one] using h.conjClass_le (θ := θ) kill (by grind)
  have once := faces.nodup_of_excess_eq_zero (h.excess_eq planar)
  exact planar.isDisc (Multiset.nodup_of_le (le_self_add.trans h.coe_eq.ge) once)

end

variable (disc : IsDisc M (legDarts A (e + 1)))
include disc

theorem paired : ∀ d ∈ w, d.flip ∈ w :=
  fun _ => apply_mem_of_excess_eq_zero (h.excess_eq disc.planar)

theorem wordValue_eq_one (ψ : _ → G) (kill : ∀ d ∈ Set.range ent, ψ d.1 = 1) :
    wordValue ψ w = 1 := by
  obtain ⟨θ, same, one⟩ := h.forest.exists_wordValue_eq_one (K := univ) disc.nodup_darts ψ
  have trivial : ∏ v, conjClass (wordValue θ (M v)) = 1 := by simp [one]
  have out : wordValue θ (legDarts A (e + 1)) = 1 :=
    (disc.planar θ).trans trivial.le (IsConj.refl _)
  have both : wordValue θ (legDarts A (e + 1)) * wordValue ψ w = 1 :=
    (h.conjClass_le (by simpa using kill) same).trans trivial.le (IsConj.refl _)
  rwa [out, one_mul] at both

theorem leg_eq_none {ν F} (faces : HasFaces ν w F)
    (marked : ∀ d, (markOf ν d).IsEntry ↔ d ∈ Set.range ent) (i) (ne : i ≠ 0) :
    ν (.inl i, false) = none := by
  have offTree {k} (ne : k ≠ 0) (b) : (.inl k, b) ∉ Set.range ent :=
    fun ⟨v, eq⟩ => ne (h.leg v k b eq).1
  obtain ⟨Y, rfl⟩ : outerEnds A e <+: w := by
    let chords : List (Dart (Fin (e + 1) ⊕ A)) :=
      (List.ofFn fun k : Fin e => (.inl k.succ, true)).reverse
    have split : outerEnds A e = chords ++ [(.inl 0, true)] := by
      simp [chords, legDarts, Dart.flip, Function.comp_def]
    have passed : ∀ a ∈ chords, a.flip ∉ Set.range ent := by
      simp only [chords, List.mem_reverse, List.forall_mem_ofFn_iff]
      exact fun k => offTree k.succ_ne_zero false
    have tour := h.tour
    rw [split] at tour ⊢
    exact tour.prefix passed
  have ⟨near, far⟩ : (.inl i, true) ∈ outerEnds A e ∧ (.inl i, false) ∉ outerEnds A e := by
    simp [legDarts, Dart.flip, -List.ofFn_succ]
  obtain ⟨j, hj⟩ := List.getElem?_of_mem near
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (outerEnds A e ++ Y)[k]? = some (.inl i, false) :=
    List.getElem?_of_mem (h.paired disc _ (List.mem_append_left Y near))
  have early : j < (outerEnds A e).length := (List.getElem?_eq_some_iff.1 hj).1
  have late : (outerEnds A e).length ≤ k := not_lt.1 fun lt =>
    far (List.mem_of_getElem? ((List.getElem?_append_left lt).symm.trans hk))
  exact (faces.eq_none_iff hk ((List.getElem?_append_left early).trans hj)).2
    ⟨early.trans_le late, (marked _).not.2 (offTree ne false), (marked _).not.2 (offTree ne true)⟩

theorem exists_isConsistentAt (short : ∑ v, (M v).length + e + 1 < N) :
    ∃ c : A → EdgeCertificate N, ∀ v, ∃ T, IsConsistentAt c T (rest v) (ent v) := by
  have length : w.length = ∑ v, (M v).length + e + 1 := by
    simpa [legDarts] using! congr(($h.coe_eq).card)
  have once : w.Nodup := h.coe_eq.symm.subst disc.nodup_dartsOf_add_map_flip
  have later : ∀ d ∈ Set.range ent, [d.flip, d].Sublist w :=
    Set.forall_mem_range.2 fun v => h.tour.subset_and_sublist.2 v (mem_univ v)
  obtain ⟨ν, F, faces, last, marked, small⟩ :=
    exists_hasFaces once (h.paired disc) later (h.wordValue_eq_one disc) (length.trans_lt short)
  have nonempty : (dartsOf M).count (.inl 0, true) + 1 ≤ ∑ v, (M v).length :=
    h.closes.count_inl.ge.trans ((Multiset.count_le_card ..).trans_eq (by simp))
  obtain ⟨T, total⟩ : ∃ T, w.length = e + T + 2 := ⟨∑ v, (M v).length - 1, by lia⟩
  have run : IsRun False (0, 0) (w.map (markOf ν)) (e + T + 2, 0) :=
    isRun_iff_hasFaces.2 ⟨F, faces, by rw [last, total]⟩
  obtain ⟨outside, inside⟩ : IsRun True (0, 0) ((outerEnds A e).map (markOf ν)) (e + T + 2, 0) ∧
      ∀ v ∈ univ, (markOf ν (ent v)).Encloses ((rest v).map (markOf ν)) :=
    (h.tour.isRun_iff fun _ _ => marked _).1 run
  have chords : ∀ i ≠ 0, ν (.inl i, false) = none := h.leg_eq_none disc faces marked
  obtain ⟨inner, outer⟩ :
      ν (.inl 0, false) = some (e + T + 1, 0) ∧ ∀ i, ν (.inl i, true) = some (e - i, e - i) :=
    (isRun_outerEnds chords).1 outside
  let c (a) : EdgeCertificate N := fun b => ⟨ν (.inr a, b), small _⟩
  have same : certifiedState c T = ν := by
    ext1 ⟨i | a, _ | _⟩ <;> grind [certifiedState]
  refine ⟨c, fun v => ⟨T, { other a ha := ?_, encloses := same ▸ inside v (mem_univ v) }⟩⟩
  have notOuter (i) : a ≠ (.inl i, true) := fun eq =>
    h.outer v i (eq ▸ h.forest.mem_iff.2 (.inl ha))
  have notEntry : a ∉ Set.range ent := fun ⟨u, eq⟩ => h.forest.notMem v u (eq ▸ ha)
  exact ⟨notOuter, by rwa [same, marked]⟩

theorem eq_of_isConsistentAt {c'} (hc : ∀ v, ∃ T, IsConsistentAt c T (rest v) (ent v))
    (hc' : ∀ v, ∃ T, IsConsistentAt c' T (rest v) (ent v)) {v a b} (mem : (.inr a, b) ∈ M v) :
    c' a = c a := by
  obtain ⟨T, F, faces, -, marked⟩ := h.exists_hasFaces_certifiedState hc
  obtain ⟨T', F', faces', -, marked'⟩ := h.exists_hasFaces_certifiedState hc'
  have same := faces'.unique faces (h.paired disc) fun d hd => by
    rw [marked d (.inl hd), marked' d (.inl hd)]
  refine funext fun b' => Subtype.ext (same (.inr a, b') ?_)
  obtain rfl | rfl := b'.eq_or_eq_not b
  · exact h.mem_iff.2 (.inl ⟨v, mem⟩)
  · exact h.flip_mem mem

end IsCompleteTour

omit [Fintype V] in
theorem formsDiscs_of_passes {M : V → List (Dart (Fin (e + 1) ⊕ EdgeCertificate N))} {k : V → ℕ}
    (passes : ∀ v, PassesPlanarityTest ((M v).rotate (k v))) : FormsDiscs M := by
  choose rest ent rotated T consistent using passes
  have mem {v d} : d ∈ M v ↔ d ∈ rest v ∨ d = ent v := by simpa using congr(d ∈ $(rotated v))
  choose s g p entry run using fun v => (consistent v).encloses
  have root (v i b) (eq : ent v = (.inl i, b)) : i = 0 ∧ b = false :=
    isEntry_leg.1 (eq ▸ (consistent v).encloses.isEntry)
  have leg (v i) (eq : (ent v).1 = .inl i) : i = 0 := (root v i _ (Prod.ext eq rfl)).1
  have outer (v i) : (.inl i, true) ∉ M v := mem.not.2 <| by
    rintro (inside | eq)
    · exact ((consistent v).other _ inside).1 i rfl
    · cases (root v i true eq.symm).2
  have marked (v T') :
      ∃ q, markOf (certifiedState id T') (ent v) = (some q, some (s v, g v)) ∧ s v < q.1 := by
    have own : markOf (certifiedState id (T v)) (ent v) = (some (p v), some (s v, g v)) := entry v
    rcases eq : ent v with ⟨i | a, b⟩
    ·
      obtain ⟨rfl, rfl⟩ := root v i b eq
      rw [eq] at own
      have down : some (e, e) = some (s v, g v) := congrArg Prod.snd own
      exact ⟨(e + T' + 1, 0), Prod.ext rfl down, by grind only⟩
    ·
      exact ⟨p v, (eq ▸ own :), (run v).le.1⟩
  have notMem (u v) : ent v ∉ rest u := fun inside =>
    have ⟨q, mark, lt⟩ := marked v (T u)
    ((consistent u).other _ inside).2 ⟨q, _, mark, lt.le⟩
  have lower (u v) (partner : (ent v).flip ∈ M u) : s u < s v := by
    obtain ⟨q, up, lt⟩ := marked v (T u)
    have down : markOf (certifiedState id (T u)) (ent v).flip = (some (s v, g v), some q) := by
      simpa [markOf, Dart.flip_flip, and_comm] using up
    have ne : (ent v).flip ≠ ent u := by grind only [entry u, (run u).le.1]
    have inside : (ent v).flip ∈ rest u := (mem.1 partner).resolve_right ne
    exact (run u).le.2 _ _ (List.mem_map.2 ⟨_, inside, down⟩)
  have rooted : IsRooted M := fun S ne => by
    obtain ⟨v, hv, first⟩ : ∃ v ∈ S, ∀ u ∈ S, ¬s u < s v :=
      (InvImage.wf s wellFounded_lt).has_min S ne
    have unpaired (u) (hu : u ∈ S) : (ent v).flip ∉ M u := mt (lower u v) (first u hu)
    exact ⟨v, hv, ent v, mem.2 (.inr rfl), leg v, unpaired⟩
  refine ⟨rooted, fun V' _ u closes => ?_⟩
  have forest : IsEntryForest (M ∘ u) (rest ∘ u) (ent ∘ u) :=
    { isRotated v := ⟨k (u v), rotated (u v)⟩
      exists_rank := ⟨s ∘ u, fun v v' => lower (u v) (u v')⟩
      notMem v v' := notMem (u v) (u v') }
  obtain ⟨w, tour⟩ := forest.exists_isCompleteTour closes (outer <| u ·) (leg <| u ·)
  exact tour.isDisc fun v => ⟨T (u v), consistent (u v)⟩

variable (M c) in
@[mk_iff] structure IsUniqueCertificate : Prop where
  passes (v) : PassesPlanarityTest ((M v).map (renameEdges c))
  unique (c') : (∀ v, PassesPlanarityTest ((M v).map (renameEdges c'))) →
    ∀ v a b, (.inr a, b) ∈ M v → c' a = c a

variable (N) in
theorem FormsDiscs.exists_rotation_isUniqueCertificate (h : FormsDiscs M) :
    ∃ k : List (Dart (Fin (e + 1) ⊕ A)) → ℕ, ∀ (V' : Type) [Fintype V'] (u : V' → V),
      ClosesInside (M ∘ u) → ∑ v, (M (u v)).length + e + 1 < N → ∃ c : A → EdgeCertificate N,
        IsUniqueCertificate c fun v => (M (u v)).rotate (k (M (u v))) := by
  obtain ⟨rank, turn⟩ := exists_rank_rotate h.rooted
  choose! k rest ent rotated leg lower using turn
  simp only [Set.forall_mem_range] at rotated leg lower
  refine ⟨k, fun V' _ u closes short => ?_⟩
  have disc := h.disc V' u closes
  have forest : IsEntryForest (M ∘ u) (rest ∘ M ∘ u) (ent ∘ M ∘ u) :=
    .of_nodup disc.nodup_darts (fun _ => ⟨_, rotated _⟩) (rank ∘ M ∘ u) fun _ _ => lower _ _
  have outer (v i) : (.inl i, true) ∉ M (u v) :=
    not_exists.1 ((disc.mem_out _).1 (List.mem_ofFn.2 ⟨i, rfl⟩)).2 v
  obtain ⟨w, tour⟩ := forest.exists_isCompleteTour closes outer fun _ => leg _
  obtain ⟨c, consistent⟩ := tour.exists_isConsistentAt disc short
  simp only [isUniqueCertificate_iff, List.mem_rotate]
  simp only [rotated, passes_map]
  exact ⟨c, consistent, fun c' consistent' v a b =>
    tour.eq_of_isConsistentAt disc consistent consistent'⟩

end PlaneNet
