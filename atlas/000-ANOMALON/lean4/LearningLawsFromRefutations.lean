import Init

set_option autoImplicit false

namespace LearningLaws

abbrev Word (X : Type) := List (Option X)
abbrev Learner (X : Type) := Word X → Nat
abbrev Target (X : Type) := X → Prop
abbrev Laws (X : Type) := Nat → X → Bool
abbrev Menu := Nat → Prop

variable {X Y Θ : Type}

def Sound (p : Laws X) (T : Target X) (i : Nat) := ∀ x, p i x = true → T x
def Implies (p : Laws X) (i j : Nat) := ∀ x, p i x = true → p j x = true
def Weakest (p : Laws X) (M : Menu) (T : Target X) (i : Nat) :=
  M i ∧ Sound p T i ∧ ∀ j, M j → Sound p T j → Implies p j i
def allLaws : Menu := fun _ => True
def failures (T : Target X) : Target X := fun x => ¬ T x

/-- Content ignores order, repetitions and pauses. -/
def Fits (u : Word X) (A : Target X) := ∀ x, some x ∈ u → A x
def Seen (u v : Word X) := Fits u (fun x => some x ∈ v)

theorem fits_append {u v : Word X} {A : Target X} :
    Fits (u ++ v) A ↔ Fits u A ∧ Fits v A := by
  simp only [Fits, List.mem_append]
  exact ⟨fun h => ⟨fun x e => h x (.inl e), fun x e => h x (.inr e)⟩,
    fun h x e => e.elim (h.1 x) (h.2 x)⟩

theorem fits_mono {u v : Word X} {A : Target X} (h : Fits v A) (s : u <+: v) :
    Fits u A := fun x e => h x (s.subset e)

/-- The stage n history has exactly n entries. Consecutive histories differ by one entry. -/
structure Text (A : Target X) where
  atN : Nat → Word X
  len : ∀ n, (atN n).length = n
  mono : ∀ {i j}, i ≤ j → atN i <+: atN j
  legal : ∀ n, Fits (atN n) A
  full : ∀ x, A x → ∃ n, some x ∈ atN n

def Learns (C : Θ → Prop) (obs : Θ → Target X) (good : Θ → Nat → Prop)
    (L : Learner X) :=
  ∀ θ, C θ → ∀ s : Text (obs θ), ∃ i, good θ i ∧
    ∃ N, ∀ n, N ≤ n → L (s.atN n) = i

def Solves (p : Laws X) (M : Menu) (C : Target X → Prop) :=
  Learns C failures (Weakest p M)

theorem finite_time (P : Y → Nat → Prop) (l : List Y)
    (h : ∀ x ∈ l, ∃ n, ∀ m, n ≤ m → P x m) :
    ∃ n, ∀ m, n ≤ m → ∀ x ∈ l, P x m := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := h a (by simp)
    obtain ⟨k, hk⟩ := ih (fun x e => h x (by simp [e]))
    refine ⟨max n k, fun m hm x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hn m (by omega)
    · exact hk m (by omega) x hx

theorem Text.eventually_seen {A : Target X} (s : Text A) {u : Word X} (h : Fits u A) :
    ∃ N, ∀ n, N ≤ n → Seen u (s.atN n) := by
  let P (a : Option X) (m : Nat) := ∀ x, a = some x → some x ∈ s.atN m
  have hp : ∀ a ∈ u, ∃ n, ∀ m, n ≤ m → P a m := by
    rintro (_|x) hx
    · exact ⟨0, fun _ _ _ e => by cases e⟩
    obtain ⟨n, hn⟩ := s.full x (h _ hx)
    exact ⟨n, fun m hm y e => by cases e; exact (s.mono hm).subset hn⟩
  obtain ⟨n, hn⟩ := finite_time P u hp
  exact ⟨n, fun m hm x hx => hn m hm _ hx x rfl⟩

/-- Flatten a nested sequence of finite blocks, preserving every block endpoint. -/
theorem flatten {A : Target X} (w : Nat → Word X)
    (step : ∀ n, w n <+: w (n+1)) (len : ∀ n, n ≤ (w n).length)
    (legal : ∀ n, Fits (w n) A) (full : ∀ x, A x → ∃ n, some x ∈ w n) :
    ∃ s : Text A, ∀ n, s.atN (w n).length = w n := by
  have chain : ∀ i j, i ≤ j → w i <+: w j := by
    intro i j h
    induction h with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (step _)
  let v := fun n => (w n).take n
  have atLen (n) : v (w n).length = w n := by
    obtain ⟨t, ht⟩ := chain _ _ (len n)
    unfold v
    rw [← ht, List.take_left]
  have mono : ∀ {i j}, i ≤ j → v i <+: v j := by
    intro i j h
    obtain ⟨t, ht⟩ := chain i j h
    have e : (v j).take i = v i := by
      unfold v
      rw [List.take_take, Nat.min_eq_left h, ← ht, List.take_append_of_le_length (len i)]
    exact e ▸ List.take_prefix i (v j)
  refine ⟨⟨v, fun n => by simp [v, Nat.min_eq_left (len n)], mono,
    fun n => fits_mono (legal n) (List.take_prefix ..), ?_⟩, atLen⟩
  intro x hx
  obtain ⟨n, hn⟩ := full x hx
  exact ⟨_, by rw [atLen n]; exact hn⟩

theorem extend_text {A : Target X} (s : Text A) {u : Word X} (h : Fits u A) :
    ∃ t : Text A, t.atN u.length = u := by
  obtain ⟨t, ht⟩ := flatten (A := A) (fun n => u ++ s.atN n)
    (fun n => by
      obtain ⟨v,hv⟩ := s.mono (Nat.le_succ n)
      exact ⟨v, by simp [List.append_assoc, hv]⟩)
    (fun n => by simp [s.len]) (fun n => fits_append.mpr ⟨h,s.legal n⟩)
    (fun x hx => by obtain ⟨n,hn⟩ := s.full x hx; exact ⟨n, by simp [hn]⟩)
  have e : s.atN 0 = [] := List.eq_nil_of_length_eq_zero (s.len 0)
  exact ⟨t, by simpa [e] using ht 0⟩

structure Listing (X : Type) where
  read : Nat → Option X
  onto : ∀ x, ∃ n, read n = some x

def blocks (f : Nat → Option X) : Nat → Word X
  | 0 => []
  | n+1 => blocks f n ++ [f n]

theorem blocks_len (f : Nat → Option X) (n : Nat) : (blocks f n).length = n := by
  induction n <;> simp_all [blocks]

theorem blocks_mem (f : Nat → Option X) {n : Nat} {a : Option X} :
    a ∈ blocks f n ↔ ∃ j, j < n ∧ f j = a := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    simp only [blocks, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨j,hj,e⟩|e)
      · exact ⟨j, by omega, e⟩
      · exact ⟨n, by omega, e.symm⟩
    · rintro ⟨j,hj,e⟩
      by_cases eq : j = n
      · subst j; exact .inr e.symm
      · exact .inl ⟨j, by omega, e⟩

def fromStream (f : Nat → Option X) {A : Target X}
    (spec : ∀ x, A x ↔ ∃ j, f j = some x) : Text A where
  atN := blocks f
  len := blocks_len f
  mono := by
    intro i j h
    induction h with
    | refl => exact List.prefix_rfl
    | step _ ih => exact List.prefix_append_of_prefix ih
  legal := fun _ x hx => by
    obtain ⟨j,_,e⟩ := (blocks_mem f).mp hx
    exact (spec x).mpr ⟨j,e⟩
  full := fun x hx => by
    obtain ⟨j,e⟩ := (spec x).mp hx
    exact ⟨j+1,(blocks_mem f).mpr ⟨j, by omega,e⟩⟩

noncomputable def Listing.text (e : Listing X) (A : Target X) : Text A := by
  classical
  let f := fun n => (e.read n).bind fun x => if A x then some x else none
  refine fromStream f (fun x => ⟨fun hx => ?_, ?_⟩)
  · obtain ⟨n,hn⟩ := e.onto x
    exact ⟨n, by simp [f,hn,hx]⟩
  · rintro ⟨n,hn⟩
    unfold f at hn
    cases he : e.read n with
    | none => simp [he] at hn
    | some y =>
      simp only [he, Option.bind_some] at hn
      split at hn
      · cases hn; assumption
      · cases hn

theorem necessary (e : Listing X) {C : Θ → Prop} {obs : Θ → Target X}
    {good : Θ → Nat → Prop} {L : Learner X} (h : Learns C obs good L)
    {θ : Θ} (hc : C θ) : ∃ i, good θ i := by
  obtain ⟨i,hi,_⟩ := h θ hc (e.text (obs θ))
  exact ⟨i,hi⟩

def Locks (L : Learner X) (A : Target X) (u : Word X) :=
  Fits u A ∧ ∀ v, Fits v A → L (u ++ v) = L u

theorem locking {L : Learner X} {A : Target X} (s : Text A)
    (h : ∀ t : Text A, ∃ i N, ∀ n, N ≤ n → L (t.atN n) = i) :
    ∃ u, Locks L A u := by
  classical
  apply Classical.byContradiction
  intro bad
  let D := {u : Word X // Fits u A}
  have grow (n : Nat) (u : D) : ∃ v : D,
      u.val ++ s.atN (n+1) <+: v.val ∧ L v.val ≠ L u.val := by
    let z := u.val ++ s.atN (n+1)
    have hz : Fits z A := fits_append.mpr ⟨u.property,s.legal _⟩
    by_cases same : L z = L u.val
    · apply Classical.byContradiction
      intro no
      apply bad
      refine ⟨z,hz,fun v hv => Classical.byContradiction fun ne => ?_⟩
      exact no ⟨⟨z ++ v, fits_append.mpr ⟨hz,hv⟩⟩, List.prefix_append _ _,
        fun eq => ne (eq.trans same.symm)⟩
    · exact ⟨⟨z,hz⟩,List.prefix_rfl,same⟩
  let a : Nat → D := Nat.rec ⟨[],by simp [Fits]⟩ (fun n u => (grow n u).choose)
  let w := fun n => (a n).val
  have step n : w n ++ s.atN (n+1) <+: w (n+1) ∧ L (w (n+1)) ≠ L (w n) :=
    (grow n (a n)).choose_spec
  have len : ∀ n, n ≤ (w n).length := by
    rintro (_|n)
    · exact Nat.zero_le _
    · have hh := (step n).1.length_le
      rw [List.length_append,s.len] at hh
      omega
  have full : ∀ x, A x → ∃ n, some x ∈ w n := by
    intro x hx
    obtain ⟨n,hn⟩ := s.full x hx
    exact ⟨n+1, (step n).1.subset (List.mem_append.mpr (.inr ((s.mono (Nat.le_succ n)).subset hn)))⟩
  obtain ⟨t,ht⟩ := flatten w (fun n => (List.prefix_append _ _).trans (step n).1)
    len (fun n => (a n).property) full
  obtain ⟨i,N,hi⟩ := h t
  have eq (n) (hn : N ≤ n) : L (w n) = i := by
    rw [← ht n]
    exact hi _ (Nat.le_trans hn (len n))
  exact (step N).2 ((eq _ (Nat.le_succ _)).trans (eq _ (Nat.le_refl _)).symm)

theorem locking_good {C : Θ → Prop} {obs : Θ → Target X} {good : Θ → Nat → Prop}
    {L : Learner X} {θ : Θ} (learn : Learns C obs good L) (hc : C θ)
    (s : Text (obs θ)) {u : Word X} (lock : Locks L (obs θ) u) : good θ (L u) := by
  obtain ⟨t,ht⟩ := extend_text s lock.1
  obtain ⟨i,hi,N,hN⟩ := learn θ hc t
  let n := max N u.length
  have pre : u <+: t.atN n := ht ▸ t.mono (Nat.le_max_right N u.length)
  obtain ⟨v,hv⟩ := pre
  have le := t.legal n
  rw [← hv] at le
  have eq := lock.2 v (fits_append.mp le).2
  rw [hv,hN n (Nat.le_max_left ..)] at eq
  exact eq ▸ hi

theorem has_lock {C : Θ → Prop} {obs : Θ → Target X} {good : Θ → Nat → Prop}
    {L : Learner X} {θ : Θ} (learn : Learns C obs good L) (hc : C θ)
    (s : Text (obs θ)) : ∃ u, Locks L (obs θ) u :=
  locking s (fun t => by
    obtain ⟨i,_,h⟩ := learn θ hc t
    exact ⟨i,h⟩)

/-- A finite positive telltale in the space of observable facts. -/
theorem local_necessity (e : Listing X) {C : Θ → Prop} {obs : Θ → Target X}
    {good : Θ → Nat → Prop} {L : Learner X} (learn : Learns C obs good L)
    {θ : Θ} (hc : C θ) :
    ∃ u i, Fits u (obs θ) ∧ ∀ η, C η → Fits u (obs η) →
      (∀ x, obs η x → obs θ x) → good η i := by
  obtain ⟨u,hu,hlock⟩ := has_lock learn hc (e.text _)
  refine ⟨u,L u,hu,fun η hη hy sub => locking_good learn hη (e.text _) ⟨hy,?_⟩⟩
  exact fun v hv => hlock v (fun x hx => sub x (hv x hx))

/- Enumeration of finite words, including over the empty alphabet. -/
namespace Listing

def table (e : Listing X) : Nat → List (Word X)
  | 0 => [[]]
  | n+1 =>
    let t := table e n
    t ++ ([] :: ((none :: blocks e.read (n+1)).flatMap fun x => t.map (x :: ·)))

theorem table_mono (e : Listing X) {n m : Nat} (h : n ≤ m) : e.table n <+: e.table m := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [table]; exact List.prefix_append_of_prefix ih

theorem table_len (e : Listing X) (n : Nat) : n < (e.table n).length := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [table,List.length_append,List.length_cons]
    omega

theorem table_full (e : Listing X) (u : Word X) : ∃ n, u ∈ e.table n := by
  induction u with
  | nil => exact ⟨0,by simp [table]⟩
  | cons a u ih =>
    obtain ⟨n,hn⟩ := ih
    have ex : ∃ m, n ≤ m ∧ a ∈ none :: blocks e.read (m+1) := by
      cases a with
      | none => exact ⟨n,Nat.le_refl _,by simp⟩
      | some x =>
        obtain ⟨j,hj⟩ := e.onto x
        exact ⟨max n j,Nat.le_max_left ..,List.mem_cons.mpr (.inr
          ((blocks_mem _).mpr ⟨j,by omega,hj⟩))⟩
    obtain ⟨m,hm,ha⟩ := ex
    refine ⟨m+1,?_⟩
    rw [table]
    exact List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
      ⟨a,ha,List.mem_map.mpr ⟨u,(e.table_mono hm).subset hn,rfl⟩⟩))))

def word (e : Listing X) (n : Nat) := (e.table n)[n]'(e.table_len n)

theorem word_onto (e : Listing X) (u : Word X) : ∃ n, e.word n = u := by
  obtain ⟨m,hm⟩ := e.table_full u
  obtain ⟨⟨i,hi⟩,eq⟩ := List.mem_iff_get.mp hm
  change (e.table m)[i] = u at eq
  refine ⟨i,?_⟩
  unfold word
  rcases Nat.le_total i m with h | h
  · exact ((e.table_mono h).getElem (e.table_len i)).trans eq
  · exact ((e.table_mono h).getElem hi).symm.trans eq

end Listing

/-- Region i requires the finite content of word i and forbids each
finite content j marked by the veto table. -/
def Region (e : Listing X) (veto : Nat → Nat → Bool) (A : Target X) (i : Nat) :=
  Fits (e.word i) A ∧ ∀ j, Fits (e.word j) A → veto i j = false

def Covers (e : Listing X) (C : Θ → Prop) (obs : Θ → Target X) (good : Θ → Nat → Prop)
    (label : Nat → Nat) (veto : Nat → Nat → Bool) :=
  (∀ θ, C θ → ∃ i, Region e veto (obs θ) i) ∧
  (∀ θ, C θ → ∀ i, Region e veto (obs θ) i → good θ (label i))

def lockLabel (e : Listing X) (L : Learner X) (i : Nat) := L (e.word i)
def lockVeto (e : Listing X) (L : Learner X) (i j : Nat) :=
  decide (L (e.word i ++ e.word j) ≠ L (e.word i))

theorem locks_cover (e : Listing X) {C : Θ → Prop} {obs : Θ → Target X}
    {good : Θ → Nat → Prop} {L : Learner X} (learn : Learns C obs good L) :
    Covers e C obs good (lockLabel e L) (lockVeto e L) := by
  constructor
  · intro θ hc
    obtain ⟨u,hu,stable⟩ := has_lock learn hc (e.text _)
    obtain ⟨i,rfl⟩ := e.word_onto u
    exact ⟨i,hu,fun j hj => by simp [lockVeto,stable _ hj]⟩
  · rintro θ hc i ⟨hi,h⟩
    refine locking_good learn hc (e.text _) ⟨hi,fun v hv => ?_⟩
    obtain ⟨j,rfl⟩ := e.word_onto v
    simpa [lockVeto] using h j hv

def subtest [DecidableEq X] (u v : Word X) :=
  u.all fun a => match a with | none => true | some x => v.contains (some x)

theorem subtest_iff [DecidableEq X] {u v : Word X} : subtest u v = true ↔ Seen u v := by
  rw [subtest,List.all_eq_true]
  constructor
  · exact fun h x hx => List.contains_iff_mem.mp (h (some x) hx)
  · rintro h (_|x) hx
    · rfl
    · exact List.contains_iff_mem.mpr (h x hx)

def everyBelow (n : Nat) (p : Nat → Bool) := (List.range n).all p
def firstBelow (n : Nat) (p : Nat → Bool) := ((List.range n).find? p).getD 0

theorem firstBelow_eq {n i : Nat} {p : Nat → Bool} (lt : i < n)
    (yes : p i = true) (no : ∀ j, j < i → p j ≠ true) : firstBelow n p = i := by
  have h : (List.range i).find? p = none :=
    List.find?_eq_none.mpr fun j hj => no j (List.mem_range.mp hj)
  have g : (List.range n).find? p = some i := by
    induction (show i+1 ≤ n from lt) with
    | refl => simp [List.range_succ,List.find?_append,h,yes]
    | step hle ih => rw [List.range_succ,List.find?_append,ih hle]; rfl
  simp [firstBelow,g]

theorem least_of_exists {P : Nat → Prop} (h : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, j < i → ¬ P j := by
  classical
  obtain ⟨i,hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases smaller : ∃ j, j < i ∧ P j
    · obtain ⟨j,hj,hp⟩ := smaller
      exact ih j hj hp
    · exact ⟨i,hi,fun j hj hp => smaller ⟨j,hj,hp⟩⟩

def active [DecidableEq X] (e : Listing X) (veto : Nat → Nat → Bool) (u : Word X) (i : Nat) :=
  subtest (e.word i) u && everyBelow u.length (fun j => !(veto i j && subtest (e.word j) u))

def select [DecidableEq X] (e : Listing X) (label : Nat → Nat) (veto : Nat → Nat → Bool)
    (u : Word X) := label (firstBelow u.length (active e veto u))

theorem active_spec [DecidableEq X] (e : Listing X) (veto : Nat → Nat → Bool)
    (u : Word X) (i : Nat) :
    active e veto u i = true ↔ Seen (e.word i) u ∧
      ∀ j, j < u.length → Seen (e.word j) u → veto i j = false := by
  simp only [active, Bool.and_eq_true, subtest_iff, everyBelow, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', Bool.and_eq_false_imp]
  simp [← subtest_iff]
  <;> grind

theorem active_limit [DecidableEq X] (e : Listing X) (veto : Nat → Nat → Bool)
    {A : Target X} (s : Text A) (i : Nat) :
    ∃ N, ∀ n, N ≤ n → (active e veto (s.atN n) i = true ↔ Region e veto A i) := by
  classical
  have lift (j n) (h : Seen (e.word j) (s.atN n)) : Fits (e.word j) A :=
    fun x hx => s.legal n x (h x hx)
  by_cases need : Fits (e.word i) A
  · obtain ⟨k,hk⟩ := s.eventually_seen need
    by_cases safe : ∀ j, Fits (e.word j) A → veto i j = false
    · exact ⟨k,fun n hn => ⟨fun _ => ⟨need,safe⟩,fun _ => (active_spec ..).mpr
        ⟨hk n hn,fun j _ hj => safe j (lift j n hj)⟩⟩⟩
    · have ex : ∃ j, Fits (e.word j) A ∧ veto i j ≠ false := by
        exact Classical.byContradiction fun h => safe fun j hj =>
          Classical.byContradiction fun ne => h ⟨j,hj,ne⟩
      obtain ⟨j,hj,ne⟩ := ex
      obtain ⟨m,hm⟩ := s.eventually_seen hj
      refine ⟨max m (j+1),fun n hn => ⟨fun ha => ?_,fun hr => absurd hr.2 safe⟩⟩
      exact absurd (((active_spec ..).mp ha).2 j (by rw [s.len]; omega) (hm n (by omega))) ne
  · exact ⟨0,fun n _ => ⟨fun ha => absurd (lift _ _ ((active_spec ..).mp ha).1) need,
      fun hr => absurd hr.1 need⟩⟩

theorem select_learns [DecidableEq X] {e : Listing X} {C : Θ → Prop} {obs : Θ → Target X}
    {good : Θ → Nat → Prop} {label : Nat → Nat} {veto : Nat → Nat → Bool}
    (h : Covers e C obs good label veto) : Learns C obs good (select e label veto) := by
  intro θ hc s
  obtain ⟨i,hi,minimal⟩ := least_of_exists (h.1 θ hc)
  obtain ⟨N,hN⟩ := finite_time
    (fun j n => active e veto (s.atN n) j = true ↔ Region e veto (obs θ) j)
    (List.range (i+1)) (fun j _ => active_limit e veto s j)
  refine ⟨label i,h.2 θ hc i hi,max N (i+1),fun n hn => congrArg label ?_⟩
  have ok := hN n (by omega)
  exact firstBelow_eq (by rw [s.len]; omega) ((ok i (by simp)).mpr hi)
    (fun j hj a => minimal j hj ((ok j (List.mem_range.mpr (by omega))).mp a))

theorem learnable_iff (e : Listing X) (C : Θ → Prop) (obs : Θ → Target X)
    (good : Θ → Nat → Prop) :
    (∃ L, Learns C obs good L) ↔ ∃ label veto, Covers e C obs good label veto := by
  classical
  exact ⟨fun ⟨_,h⟩ => ⟨_,_,locks_cover e h⟩,fun ⟨_,_,h⟩ => ⟨_,select_learns h⟩⟩

theorem weakest_iff (e : Listing X) (p : Laws X) (M : Menu) (C : Target X → Prop) :
    (∃ L, Solves p M C L) ↔ ∃ label veto, Covers e C failures (Weakest p M) label veto :=
  learnable_iff ..


/- With countably many targets, a single finite telltale per target suffices. -/
def Telltales (C : Θ → Prop) (obs : Θ → Target X) (good : Θ → Nat → Prop) :=
  ∀ θ, C θ → ∃ u i, Fits u (obs θ) ∧ ∀ η, C η → Fits u (obs η) →
    (∀ x, obs η x → obs θ x) → good η i

private def tag (n : Nat) (u : Word X) : Word X :=
  List.replicate n none ++ u.filter Option.isSome

private theorem tag_number (n : Nat) (u : Word X) :
    (tag n u).countP Option.isNone = n := by
  have zero : (u.filter Option.isSome).countP Option.isNone = 0 := by
    rw [List.countP_eq_zero]
    rintro (_|x) hx <;> simp_all
  simp [tag,List.countP_replicate,zero]

private theorem tag_content (n : Nat) (u : Word X) (A : Target X) :
    Fits (tag n u) A ↔ Fits u A := by
  simp [Fits,tag,List.mem_replicate]

theorem countable_class_iff (e : Listing X) (C : Θ → Prop)
    (obs : Θ → Target X) (good : Θ → Nat → Prop)
    (f : Nat → Θ) (onto : ∀ θ, C θ → ∃ n, f n = θ) :
    (∃ L, Learns C obs good L) ↔ Telltales C obs good := by
  classical
  constructor
  · rintro ⟨L,h⟩ θ hc
    exact local_necessity e h hc
  intro h
  let sample (n : Nat) := if a : C (f n) then (h _ a).choose else []
  let answer (n : Nat) := if a : C (f n) then (h _ a).choose_spec.choose else 0
  have spec (n) (a : C (f n)) :
      Fits (sample n) (obs (f n)) ∧
      ∀ η, C η → Fits (sample n) (obs η) → (∀ x, obs η x → obs (f n) x) →
        good η (answer n) := by
    simp only [sample,answer,dite_eq_left a]
    exact (h _ a).choose_spec.choose_spec
  let key := fun i => (e.word i).countP Option.isNone
  let test := fun i j => C (f (key i)) ∧ Seen (sample (key i)) (e.word i) ∧
    Fits (e.word j) (obs (f (key i)))
  let veto := fun i j => decide (¬ test i j)
  apply (learnable_iff e C obs good).mpr
  refine ⟨fun i => answer (key i),veto,?_,?_⟩
  · intro θ hc
    obtain ⟨n,rfl⟩ := onto θ hc
    obtain ⟨i,hi⟩ := e.word_onto (tag n (sample n))
    have k : key i = n := by simp [key,hi,tag_number]
    refine ⟨i,by rw [hi,tag_content]; exact (spec n hc).1,fun j hj => ?_⟩
    have yes : test i j := by
      unfold test
      rw [k,hi]
      exact ⟨hc,fun x hx => by simp [tag,hx],hj⟩
    simp [veto,yes]
  · rintro θ hc i ⟨hi,hv⟩
    have ok (j) (hj : Fits (e.word j) (obs θ)) : test i j := by
      simpa [veto] using hv j hj
    obtain ⟨a,b,_⟩ := ok i hi
    apply (spec (key i) a).2 θ hc (fun x hx => hi x (b x hx))
    intro x hx
    obtain ⟨j,hj⟩ := e.word_onto [some x]
    have fit : Fits (e.word j) (obs θ) := by rw [hj]; simpa [Fits] using hx
    exact (ok j fit).2.2 x (by simp [hj])

/- Total recursive programs relative to a presentation with effective enumeration
and equality. Products, finite-word operations and bounded searches are primitives.
Unbounded minimization is allowed when it terminates on every input. -/
inductive Recursive (e : Listing X) [DecidableEq X] : {A B : Type} → (A → B) → Prop where
  | ident {A} : Recursive e (fun a : A => a)
  | fst {A B} : Recursive e (@Prod.fst A B)
  | snd {A B} : Recursive e (@Prod.snd A B)
  | pair {A B D} {f : A → B} {g : A → D} :
      Recursive e f → Recursive e g → Recursive e (fun a => (f a,g a))
  | comp {A B D} {g : B → D} {f : A → B} :
      Recursive e g → Recursive e f → Recursive e (fun a => g (f a))
  | constant {A} (n : Nat) : Recursive e (fun _ : A => n)
  | succ : Recursive e Nat.succ
  | neq : Recursive e (fun t : Nat × Nat => decide (t.1 ≠ t.2))
  | branch {A B} {b : A → Bool} {f g : A → B} :
      Recursive e b → Recursive e f → Recursive e g →
      Recursive e (fun a => if b a then f a else g a)
  | neg : Recursive e (fun b : Bool => !b)
  | conj : Recursive e (fun b : Bool × Bool => b.1 && b.2)
  | recNat {A B} {z : A → B} {step : A × Nat × B → B} :
      Recursive e z → Recursive e step →
      Recursive e (fun t : A × Nat => Nat.rec (motive := fun _ => B) (z t.1) (fun n y => step (t.1,n,y)) t.2)
  | mu {A} {p : A × Nat → Bool} {f : A → Nat} :
      Recursive e p → (∀ a, p (a,f a) = true) →
      (∀ a n, n < f a → p (a,n) = false) → Recursive e f
  | words : Recursive e e.word
  | equalWords : Recursive e (fun t : Word X × Word X => decide (t.1 = t.2))
  | length : Recursive e (@List.length (Option X))
  | append : Recursive e (fun t : Word X × Word X => t.1 ++ t.2)
  | support : Recursive e (fun t : Word X × Word X => subtest t.1 t.2)
  | every {A} {n : A → Nat} {p : A × Nat → Bool} :
      Recursive e n → Recursive e p →
      Recursive e (fun a => everyBelow (n a) (fun j => p (a,j)))
  | first {A} {n : A → Nat} {p : A × Nat → Bool} :
      Recursive e n → Recursive e p →
      Recursive e (fun a => firstBelow (n a) (fun j => p (a,j)))

theorem recursive_select [DecidableEq X] {e : Listing X}
    {label : Nat → Nat} {veto : Nat → Nat → Bool}
    (hl : Recursive e label) (hv : Recursive e (fun b : Nat × Nat => veto b.1 b.2)) :
    Recursive e (select e label veto) := by
  let B := Word X × Nat
  let test := fun t : B × Nat => !(veto t.1.2 t.2 && subtest (e.word t.2) t.1.1)
  have tc : Recursive e test :=
    .comp .neg (.comp .conj (.pair (.comp hv (.pair (.comp .snd .fst) .snd))
      (.comp .support (.pair (.comp .words .snd) (.comp .fst .fst)))))
  have ac : Recursive e (fun t : B => active e veto t.1 t.2) :=
    .comp .conj (.pair (.comp .support (.pair (.comp .words .snd) .fst))
      (.every (.comp .length .fst) tc))
  have result := Recursive.comp hl (Recursive.first .length ac)
  exact result

theorem computable_iff [DecidableEq X] (e : Listing X) (C : Θ → Prop)
    (obs : Θ → Target X) (good : Θ → Nat → Prop) :
    (∃ L, Recursive e L ∧ Learns C obs good L) ↔
    ∃ label veto, Recursive e label ∧ Recursive e (fun b : Nat × Nat => veto b.1 b.2) ∧
      Covers e C obs good label veto := by
  constructor
  · rintro ⟨L,hL,h⟩
    refine ⟨_,_,.comp hL .words,?_,locks_cover e h⟩
    have proof := Recursive.comp (Recursive.neq (e := e)) (Recursive.pair (Recursive.comp hL (.comp .append
      (.pair (.comp .words .fst) (.comp .words .snd)))) (.comp hL (.comp .words .fst)))
    exact proof
  · rintro ⟨_,_,hl,hv,h⟩
    exact ⟨_,recursive_select hl hv,select_learns h⟩

theorem computable_weakest_iff [DecidableEq X] (e : Listing X)
    (p : Laws X) (M : Menu) (C : Target X → Prop) :
    (∃ L, Recursive e L ∧ Solves p M C L) ↔
    ∃ label veto, Recursive e label ∧ Recursive e (fun b : Nat × Nat => veto b.1 b.2) ∧
      Covers e C failures (Weakest p M) label veto :=
  computable_iff ..

/- Membership questions. Each reported answer uses a finite adaptive tree. -/
inductive Questions (X : Type) where
  | result (i : Nat)
  | ask (x : X) (yes no : Questions X)

noncomputable def Questions.eval (T : Target X) : Questions X → Nat := by
  classical
  exact Questions.rec (fun i => i) (fun x _ _ y n => if T x then y else n)

def WithQuestions (C : Target X → Prop) (good : Target X → Nat → Prop)
    (Q : Word X → Questions X) :=
  ∀ T, C T → ∀ s : Text (failures T), ∃ i, good T i ∧
    ∃ N, ∀ n, N ≤ n → Questions.eval T (Q (s.atN n)) = i

theorem without_to_with {C : Target X → Prop} {good : Target X → Nat → Prop}
    {L : Learner X} (h : Learns C failures good L) :
    WithQuestions C good (fun u => .result (L u)) := h

def simulate (e : Listing X) (Q : Word X → Questions X) : Nat → Questions X
  | 0 => Q []
  | n+1 =>
    match e.read n with
    | none => simulate e (fun u => Q (u ++ [none])) n
    | some x => .ask x (simulate e (fun u => Q (u ++ [none])) n)
                       (simulate e (fun u => Q (u ++ [some x])) n)

theorem simulate_correct (e : Listing X) (Q : Word X → Questions X) (T : Target X) (n : Nat) :
    Questions.eval T (simulate e Q n) =
    Questions.eval T (Q ((e.text (failures T)).atN n)) := by
  classical
  let f := fun m => (e.read m).bind fun x => if failures T x then some x else none
  change _ = Questions.eval T (Q (blocks f n))
  induction n generalizing Q with
  | zero => rfl
  | succ n ih =>
    rw [simulate,blocks]
    cases he : e.read n with
    | none => rw [ih]; simp [f,he]
    | some x =>
      change (if T x then Questions.eval T _ else Questions.eval T _) = _
      by_cases hx : T x
      · rw [ite_eq_left hx,ih]; simp [f,he,failures,hx]
      · rw [ite_eq_right hx,ih]; simp [f,he,failures,hx]

/-- Exactly pointwise limits of sequences of finite membership tests.
The negative stream can be dispensed with in this model. -/
theorem questions_iff (e : Listing X) (C : Target X → Prop) (good : Target X → Nat → Prop) :
    (∃ Q, WithQuestions C good Q) ↔
    ∃ q : Nat → Questions X, ∀ T, C T → ∃ i, good T i ∧
      ∃ N, ∀ n, N ≤ n → Questions.eval T (q n) = i := by
  constructor
  · rintro ⟨Q,hQ⟩
    refine ⟨simulate e Q,fun T hc => ?_⟩
    obtain ⟨i,hi,N,hN⟩ := hQ T hc (e.text _)
    exact ⟨i,hi,N,fun n hn => (simulate_correct ..).trans (hN n hn)⟩
  · rintro ⟨q,hq⟩
    refine ⟨fun u => q u.length,fun T hc s => ?_⟩
    obtain ⟨i,hi,N,hN⟩ := hq T hc
    exact ⟨i,hi,N,fun n hn => by simpa only [s.len] using hN n hn⟩

namespace Atoms

def listing : Listing Nat := ⟨some, fun x => ⟨x,rfl⟩⟩
def law : Laws Nat
  | 0 => fun _ => false
  | i+1 => fun x => decide (i = x)
def small (T : Target Nat) := ∀ x y, T x → T y → x = y

theorem empty_good {T : Target Nat} (h : ∀ x, ¬ T x) : Weakest law allLaws T 0 := by
  refine ⟨trivial,(fun x hx => by cases hx),fun j _ hj x hx => ?_⟩
  exact absurd (hj x hx) (h x)

theorem present_good {T : Target Nat} (h : small T) {x : Nat} (hx : T x) :
    Weakest law allLaws T (x+1) := by
  refine ⟨trivial,fun y hy => ?_,fun j _ hj y hy => ?_⟩
  · have e : x = y := of_decide_eq_true hy
    exact e ▸ hx
  · exact decide_eq_true (h _ _ hx (hj _ hy))

theorem each_has_weakest (T : Target Nat) (h : small T) :
    ∃ i, Weakest law allLaws T i := by
  by_cases ex : ∃ x, T x
  · obtain ⟨x,hx⟩ := ex
    exact ⟨_,present_good h hx⟩
  · exact ⟨_,empty_good fun x hx => ex ⟨x,hx⟩⟩

theorem fresh (u : Word Nat) : ∃ n, ∀ m, n ≤ m → some m ∉ u := by
  induction u with
  | nil => exact ⟨0,by simp⟩
  | cons a u ih =>
    obtain ⟨n,hn⟩ := ih
    cases a with
    | none => exact ⟨n,fun m hm => by simp [hn m hm]⟩
    | some k =>
      exact ⟨max n (k+1),fun m hm => by simp [hn m (by omega),show m ≠ k by omega]⟩

theorem impossible : ¬ ∃ L, Solves law allLaws small L := by
  rintro ⟨L,hL⟩
  let T : Target Nat := fun _ => False
  have hc : small T := fun _ _ h => h.elim
  obtain ⟨u,i,hu,h⟩ := local_necessity listing hL hc
  obtain ⟨k,hk⟩ := fresh u
  let U : Target Nat := fun x => x = k
  have hU : small U := fun _ _ a b => a.trans b.symm
  have valid : Fits u (failures U) := fun _ hx e => hk k (Nat.le_refl _) (e ▸ hx)
  have best := h U hU valid (fun _ _ ht => ht)
  have y := best.2.2 (k+1) trivial (present_good hU (x := k) rfl).2.1 k
    (by simp [law])
  exact (h T hc hu (fun _ h => h)).2.1 k y

def search : Nat → Questions Nat
  | 0 => .result 0
  | n+1 => .ask n (.result (n+1)) (search n)

theorem search_empty {T : Target Nat} (h : ∀ x, ¬ T x) (n) :
    Questions.eval T (search n) = 0 := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if T n then n+1 else Questions.eval T (search n)) = 0
    rw [ite_eq_right (h _),ih]

theorem search_found {T : Target Nat} (h : small T) {x : Nat} (hx : T x)
    (n) (hn : x < n) : Questions.eval T (search n) = x+1 := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    change (if T n then n+1 else Questions.eval T (search n)) = x+1
    split
    · rename_i ht; rw [h _ _ ht hx]
    · rename_i nt; exact ih (by have : n ≠ x := fun e => nt (e ▸ hx); omega)

theorem learnable_with_questions : ∃ Q, WithQuestions small (Weakest law allLaws) Q := by
  apply (questions_iff listing ..).mpr
  refine ⟨search,fun T hc => ?_⟩
  by_cases ex : ∃ x, T x
  · obtain ⟨x,hx⟩ := ex
    exact ⟨_,present_good hc hx,x+1,fun n hn => search_found hc hx n hn⟩
  · have h : ∀ x, ¬ T x := fun x hx => ex ⟨x,hx⟩
    exact ⟨0,empty_good h,0,fun n _ => search_empty h n⟩

end Atoms

/- Prefix operations and conservatism. -/
def clean (p : Laws X) (u : Word X) (i : Nat) :=
  u.all fun a => match a with | none => true | some x => !(p i x)

theorem clean_iff {p : Laws X} {u : Word X} {i} :
    clean p u i = true ↔ ∀ x, some x ∈ u → p i x ≠ true := by
  rw [clean,List.all_eq_true]
  constructor
  · intro h x hx
    have e := h (some x) hx
    simpa using e
  · rintro h (_|x) hx
    · rfl
    · simpa using h x hx

theorem sound_clean {p : Laws X} {u : Word X} {i} {T : Target X}
    (hs : Sound p T i) (hu : Fits u (failures T)) : clean p u i = true :=
  clean_iff.mpr (fun x hx eq => hu x hx (hs x eq))

theorem clean_prefix {p : Laws X} {u v : Word X} {i} (pre : u <+: v)
    (h : clean p v i = true) : clean p u i = true :=
  clean_iff.mpr (fun x hx => clean_iff.mp h x (pre.subset hx))

theorem clean_down {p : Laws X} {u : Word X} {i j} (le : Implies p i j)
    (h : clean p u j = true) : clean p u i = true :=
  clean_iff.mpr (fun x hx e => clean_iff.mp h x hx (le x e))

theorem clean_limit (p : Laws X) {T : Target X} (s : Text (failures T)) (i : Nat) :
    ∃ N, ∀ n, N ≤ n → (clean p (s.atN n) i = true ↔ Sound p T i) := by
  classical
  by_cases hs : Sound p T i
  · exact ⟨0,fun n _ => ⟨fun _ => hs,fun h => sound_clean h (s.legal n)⟩⟩
  have ex : ∃ x, p i x = true ∧ ¬ T x := by
    exact Classical.byContradiction fun no => hs (fun x hx =>
      Classical.byContradiction fun nt => no ⟨x,hx,nt⟩)
  obtain ⟨x,hx,nt⟩ := ex
  obtain ⟨N,hN⟩ := s.full x nt
  exact ⟨N,fun n hn => ⟨fun h => absurd hx (clean_iff.mp h x ((s.mono hn).subset hN)),
    fun h => sound_clean h (s.legal n)⟩⟩

def Conservative (p : Laws X) (L : Learner X) :=
  ∀ u v, 0 < u.length → u <+: v → clean p v (L u) = true → L v = L u

theorem forced_after {p : Laws X} {M : Menu} {C : Target X → Prop}
    {L : Learner X} (learn : Solves p M C L) (keep : Conservative p L)
    {T : Target X} (hT : C T) (s : Text (failures T))
    {u : Word X} (pos : 0 < u.length) (hu : Fits u (failures T))
    (sound : Sound p T (L u)) : Weakest p M T (L u) := by
  obtain ⟨t,ht⟩ := extend_text s hu
  obtain ⟨i,hi,N,hN⟩ := learn T hT t
  let n := max N u.length
  have pre : u <+: t.atN n := ht ▸ t.mono (Nat.le_max_right N u.length)
  have eq := keep u _ pos pre (sound_clean sound (t.legal n))
  rw [hN _ (Nat.le_max_left ..)] at eq
  exact eq ▸ hi

def denotes (p : Laws X) (i : Nat) : Target X := fun x => p i x = true

/-- For a class containing the denotations, a current hypothesis cannot
be strictly below a still possible law. -/
theorem conservative_maximal (e : Listing X) {p : Laws X} {M : Menu}
    {C : Target X → Prop} {L : Learner X}
    (learn : Solves p M C L) (keep : Conservative p L)
    (rich : ∀ j, M j → C (denotes p j))
    {u : Word X} (pos : 0 < u.length) {j} (mj : M j) (live : clean p u j = true)
    (le : Implies p (L u) j) : Implies p j (L u) :=
  (forced_after learn keep (rich j mj) (e.text _) pos (clean_iff.mp live) le).2.2
    j mj (fun _ h => h)

def Unseen (u : Word X) : Target X := fun x => some x ∉ u

theorem clean_sound_iff {p : Laws X} {u : Word X} {i} :
    clean p u i = true ↔ Sound p (Unseen u) i :=
  clean_iff.trans ⟨fun h x e hx => h x hx e,fun h x hx e => h x e hx⟩

/-- Finite evidence already bounds every survivor by a genuinely sound law. -/
def Isolated (p : Laws X) (M : Menu) (T : Target X) :=
  ∃ u i, Fits u (failures T) ∧ M i ∧ Sound p T i ∧
    ∀ j, M j → clean p u j = true → Implies p j i

theorem conservative_isolation (e : Listing X) {p : Laws X} {M : Menu}
    {C : Target X → Prop} {L : Learner X} (learn : Solves p M C L)
    (keep : Conservative p L) (rich : ∀ u, C (Unseen u))
    {T : Target X} (hc : C T) : Isolated p M T := by
  let s := e.text (failures T)
  obtain ⟨i,hi,N,hN⟩ := learn T hc s
  let u := s.atN (N+1)
  have pos : 0 < u.length := by simp [u,s.len]
  have hs : Sound p T (L u) := by unfold u; rw [hN _ (by omega)]; exact hi.2.1
  have a := forced_after learn keep (rich u) (e.text _) pos
    (fun _ hx h => h hx) (clean_sound_iff.mp (sound_clean hs (s.legal _)))
  exact ⟨u,L u,s.legal _,a.1,hs,fun j mj hj => a.2.2 j mj (clean_sound_iff.mp hj)⟩

theorem clean_seen {u v : Word X} {i} {p : Laws X} (h : Seen u v)
    (g : clean p v i = true) : clean p u i = true :=
  clean_iff.mpr (fun x hx => clean_iff.mp g x (h x hx))

theorem isolation_suffices (e : Listing X) (p : Laws X) (M : Menu) (C : Target X → Prop)
    (iso : ∀ T, C T → Isolated p M T) : ∃ L, Solves p M C L := by
  classical
  let best := fun u => Weakest p M (Unseen u)
  let f (u : Word X) := if h : ∃ i, best u i then h.choose else 0
  have chosen (u) (h : ∃ i, best u i) : best u (f u) := by
    simp only [f,dite_eq_left h]
    exact h.choose_spec
  let b := fun i j => decide (¬ best (e.word i) (f (e.word i)) ∨
    clean p (e.word j) (f (e.word i)) ≠ true)
  apply (weakest_iff e p M C).mpr
  refine ⟨fun i => f (e.word i),b,?_,?_⟩
  · intro T hc
    obtain ⟨u,i,hu,mi,hs,dom⟩ := iso T hc
    obtain ⟨k,rfl⟩ := e.word_onto u
    have g := chosen (e.word k) ⟨i,mi,clean_sound_iff.mp (sound_clean hs hu),
      fun j mj hj => dom j mj (clean_sound_iff.mpr hj)⟩
    have le := dom _ g.1 (clean_sound_iff.mpr g.2.1)
    have ok : Sound p T (f (e.word k)) := fun x hx => hs x (le x hx)
    exact ⟨k,hu,fun j hj => by simp [b,g,sound_clean ok hj]⟩
  · rintro T hc i ⟨hu,h⟩
    have info (j) (hj : Fits (e.word j) (failures T)) :
        best (e.word i) (f (e.word i)) ∧ clean p (e.word j) (f (e.word i)) = true := by
      simpa [b] using h j hj
    have g := (info i hu).1
    refine ⟨g.1,fun x hx => ?_,fun j mj hj => g.2.2 j mj (clean_sound_iff.mp (sound_clean hj hu))⟩
    apply Classical.byContradiction
    intro nt
    obtain ⟨j,hj⟩ := e.word_onto [some x]
    have fit : Fits (e.word j) (failures T) := by
      rw [hj]; intro y hy; simp at hy; exact hy ▸ nt
    exact clean_iff.mp (info j fit).2 x (by simp [hj]) hx

/-- Finiteness up to mutual implication after one finite sample per target suffices. -/
def FiniteSurvivors (p : Laws X) (M : Menu) (u : Word X) :=
  ∃ r : List Nat, ∀ i, M i → clean p u i = true →
    ∃ j ∈ r, Implies p i j ∧ Implies p j i

theorem finite_isolation (p : Laws X) (M : Menu) {T : Target X}
    (s : Text (failures T)) (best : ∃ i, Weakest p M T i)
    (fin : ∃ u, Fits u (failures T) ∧ FiniteSurvivors p M u) : Isolated p M T := by
  obtain ⟨i,mi,si,dom⟩ := best
  obtain ⟨u,hu,r,hr⟩ := fin
  obtain ⟨N,hN⟩ := finite_time (fun j n => clean p (s.atN n) j = true ↔ Sound p T j)
    r (fun j _ => clean_limit p s j)
  refine ⟨u ++ s.atN N,i,fits_append.mpr ⟨hu,s.legal _⟩,mi,si,?_⟩
  intro j mj hj
  obtain ⟨k,hk,jk,kj⟩ := hr j mj (clean_prefix (List.prefix_append ..) hj)
  have live : clean p (s.atN N) k = true :=
    clean_seen (fun _ hx => List.mem_append.mpr (.inr hx)) (clean_down kj hj)
  have sound := (hN N (Nat.le_refl _) k hk).mp live
  exact dom j mj (fun x hx => sound x (jk x hx))

theorem finite_survivors_iff (e : Listing X) (p : Laws X) (M : Menu) (C : Target X → Prop)
    (fin : ∀ T, C T → ∃ u, Fits u (failures T) ∧ FiniteSurvivors p M u) :
    (∃ L, Solves p M C L) ↔ ∀ T, C T → ∃ i, Weakest p M T i := by
  refine ⟨fun ⟨_,h⟩ _ hc => necessary e h hc,fun h =>
    isolation_suffices e p M C (fun T hc => finite_isolation p M (e.text _) (h T hc) (fin T hc))⟩

theorem every_finite_sample_iff (e : Listing X) (p : Laws X) (M : Menu) (C : Target X → Prop)
    (fin : ∀ u, FiniteSurvivors p M u) :
    (∃ L, Solves p M C L) ↔ ∀ T, C T → ∃ i, Weakest p M T i :=
  finite_survivors_iff e p M C (fun _ _ => ⟨[],by simp [Fits],fin []⟩)

theorem transfer_best {p : Laws X} {M : Menu} {T U : Target X} {i j}
    (hi : Weakest p M T i) (hj : Weakest p M U j) (si : Sound p U i)
    (sj : Sound p T j) : Weakest p M U i :=
  ⟨hi.1,si,fun k mk sk x hx => hi.2.2 _ hj.1 sj x (hj.2.2 k mk sk x hx)⟩

theorem Weakest.exists_isolated {p : Laws X} {M : Menu} {u : Word X} {i}
    (best : Weakest p M (Unseen u) i) : Isolated p M (Unseen u) :=
  ⟨u,i,fun _ hx h => h hx,best.1,best.2.1,fun j mj hj => best.2.2 j mj (clean_sound_iff.mp hj)⟩

theorem Isolated.exists_best {p : Laws X} {M : Menu} {T : Target X}
    (h : Isolated p M T) : ∃ i, Weakest p M T i := by
  obtain ⟨_,i,hu,mi,si,dom⟩ := h
  exact ⟨i,mi,si,fun j mj sj => dom j mj (sound_clean sj hu)⟩

/-- An exact order condition on classes containing every cofinite target. -/
theorem conservative_iff (e : Listing X) (p : Laws X) (M : Menu) (C : Target X → Prop)
    (rich : ∀ u, C (Unseen u)) :
    (∃ L, Solves p M C L ∧ Conservative p L) ↔ ∀ T, C T → Isolated p M T := by
  constructor
  · rintro ⟨L,h,k⟩ _ hc
    exact conservative_isolation e h k rich hc
  intro iso
  let P := fun T i => Weakest p M T i
  have least (T) (hc : C T) := least_of_exists (iso T hc).exists_best
  let L := fun u => (least _ (rich u)).choose
  have spec (u) : P (Unseen u) (L u) ∧ ∀ j, j < L u → ¬ P (Unseen u) j :=
    (least _ (rich u)).choose_spec
  have keep : Conservative p L := by
    intro u v _ pre live
    have old := (spec u).1
    have new := (spec v).1
    have su := clean_sound_iff.mp live
    have sv := clean_sound_iff.mp (clean_prefix pre (clean_sound_iff.mpr new.2.1))
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun lt => (spec v).2 _ lt (transfer_best old new su sv))
      (Nat.le_of_not_gt fun lt => (spec u).2 _ lt (transfer_best new old sv su))
  refine ⟨L,?_,keep⟩
  intro T hc s
  obtain ⟨u,i,hu,mi,si,dom⟩ := iso T hc
  obtain ⟨N,hN⟩ := s.eventually_seen hu
  let v := s.atN (N+1)
  have g := (spec v).1
  have le := dom _ g.1 (clean_seen (hN (N+1) (by omega)) (clean_sound_iff.mpr g.2.1))
  have sound : Sound p T (L v) := fun x hx => si x (le x hx)
  exact ⟨L v,⟨g.1,sound,fun j mj sj => g.2.2 j mj (clean_sound_iff.mp
    (sound_clean sj (s.legal _)))⟩,N+1,fun n hn =>
    keep v _ (by simp [v,s.len]) (s.mono hn) (sound_clean sound (s.legal n))⟩

/-- A descending chain cannot be isolated at its intersection. -/
theorem no_strict_descent {p : Laws X} {M : Menu} (d : Nat → Nat)
    (mem : ∀ n, M (d n)) (down : ∀ i j, i ≤ j → Implies p (d j) (d i))
    (strict : ∀ n, ¬ Implies p (d n) (d (n+1))) :
    ¬ Isolated p M (fun x => ∀ n, p (d n) x = true) := by
  classical
  rintro ⟨u,i,hu,_,si,dom⟩
  let P := fun a n => ∀ x, a = some x → p (d n) x ≠ true
  have event : ∀ a ∈ u, ∃ n, ∀ m, n ≤ m → P a m := by
    rintro (_|x) ha
    · exact ⟨0,fun _ _ _ e => by cases e⟩
    have ex : ∃ n, p (d n) x ≠ true := by
      exact Classical.byContradiction fun no => hu x ha (fun n =>
        Classical.byContradiction fun ne => no ⟨n,ne⟩)
    obtain ⟨n,hn⟩ := ex
    refine ⟨n,fun m hm y e => ?_⟩
    cases e
    exact fun eq => hn (down n m hm x eq)
  obtain ⟨N,hN⟩ := finite_time P u event
  have le := dom _ (mem N) (clean_iff.mpr fun x hx => hN N (Nat.le_refl _) _ hx x rfl)
  exact strict N (fun x hx => si x (le x hx) (N+1))


/-- Arbitrary unions here include the empty union. -/
def UnionClosed (p : Laws X) (M : Menu) :=
  ∀ S : Nat → Prop, ∃ i, M i ∧ ∀ x, p i x = true ↔ ∃ j, M j ∧ S j ∧ p j x = true

theorem unions_iff (p : Laws X) (M : Menu) :
    UnionClosed p M ↔ ∀ T, ∃ i, Weakest p M T i := by
  constructor
  · intro h T
    obtain ⟨i,mi,eq⟩ := h (Sound p T)
    refine ⟨i,mi,fun x hx => ?_,fun j mj sj x hx => (eq x).mpr ⟨j,mj,sj,hx⟩⟩
    obtain ⟨j,_,sj,hj⟩ := (eq x).mp hx
    exact sj x hj
  · intro h S
    obtain ⟨i,mi,si,dom⟩ := h (fun x => ∃ j, M j ∧ S j ∧ p j x = true)
    refine ⟨i,mi,fun x => ⟨si x,?_⟩⟩
    rintro ⟨j,mj,hj,hx⟩
    exact dom j mj (fun _ y => ⟨j,mj,hj,y⟩) x hx

def DescendingChainCondition (p : Laws X) (M : Menu) :=
  ∀ d : Nat → Nat, (∀ n, M (d n)) →
    (∀ i j, i ≤ j → Implies p (d j) (d i)) →
    (∀ n, ¬ Implies p (d n) (d (n+1))) → False

theorem isolation_of_chain_condition {p : Laws X} {M : Menu}
    (cofinite : ∀ u, ∃ i, Weakest p M (Unseen u) i)
    (dcc : DescendingChainCondition p M) {T : Target X}
    (s : Text (failures T)) : Isolated p M T := by
  classical
  let b := fun n => (cofinite (s.atN n)).choose
  have best (n) : Weakest p M (Unseen (s.atN n)) (b n) := (cofinite _).choose_spec
  have live (n) := clean_sound_iff.mpr (best n).2.1
  have down (i j) (h : i ≤ j) : Implies p (b j) (b i) :=
    (best i).2.2 _ (best j).1 (clean_sound_iff.mp (clean_prefix (s.mono h) (live j)))
  by_cases done : ∃ n, Sound p T (b n)
  · obtain ⟨n,hn⟩ := done
    exact ⟨s.atN n,b n,s.legal n,(best n).1,hn,
      fun j mj hj => (best n).2.2 j mj (clean_sound_iff.mp hj)⟩
  have next (i) : ∃ j, i ≤ j ∧ ¬ Implies p (b i) (b j) := by
    obtain ⟨N,hN⟩ := clean_limit p s (b i)
    exact ⟨max N i,Nat.le_max_right ..,fun le => done ⟨i,
      (hN _ (Nat.le_max_left ..)).mp (clean_down le (live _))⟩⟩
  let t : Nat → Nat := Nat.rec 0 (fun _ i => (next i).choose)
  have step (n) : t n ≤ t (n+1) ∧ ¬ Implies p (b (t n)) (b (t (n+1))) :=
    (next (t n)).choose_spec
  have mono (i j) (h : i ≤ j) : t i ≤ t j := by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (step _).1
  exact False.elim (dcc (fun n => b (t n)) (fun n => (best _).1)
    (fun i j h => down _ _ (mono i j h)) (fun n => (step n).2))

theorem all_targets_conservative_iff (e : Listing X) (p : Laws X) (M : Menu) :
    (∃ L, Solves p M (fun _ => True) L ∧ Conservative p L) ↔
    UnionClosed p M ∧ DescendingChainCondition p M := by
  rw [conservative_iff e p M _ (fun _ => trivial),unions_iff]
  constructor
  · intro h
    exact ⟨fun T => (h T trivial).exists_best,fun d mem down strict =>
      no_strict_descent d mem down strict (h _ trivial)⟩
  · rintro ⟨best,dcc⟩ T _
    exact isolation_of_chain_condition (fun _ => best _) dcc (e.text _)

/-- On cofinite-rich classes a locking sample isolates a greatest survivor. -/
theorem rich_isolation_iff (e : Listing X) (p : Laws X) (M : Menu) (C : Target X → Prop)
    (rich : ∀ u, C (Unseen u)) :
    (∃ L, Solves p M C L) ↔ ∀ T, C T → Isolated p M T := by
  refine ⟨?_,isolation_suffices e p M C⟩
  rintro ⟨L,hL⟩ T hc
  obtain ⟨u,i,hu,h⟩ := local_necessity e hL hc
  have old := h T hc hu (fun _ a => a)
  have new := h (Unseen u) (rich u) (fun _ hx a => a hx)
    (fun x hx ht => hx (fun m => hu x m ht))
  exact ⟨u,i,hu,old.1,old.2.1,fun j mj hj => new.2.2 j mj (clean_sound_iff.mp hj)⟩

theorem conservative_replacement_iff (e : Listing X) (p : Laws X) (M : Menu)
    (C : Target X → Prop) (rich : ∀ u, C (Unseen u)) :
    (∃ L, Solves p M C L) ↔ ∃ L, Solves p M C L ∧ Conservative p L :=
  (rich_isolation_iff e p M C rich).trans (conservative_iff e p M C rich).symm

theorem all_targets_iff (e : Listing X) (p : Laws X) (M : Menu) :
    (∃ L, Solves p M (fun _ => True) L) ↔
      UnionClosed p M ∧ DescendingChainCondition p M :=
  (conservative_replacement_iff e p M _ (fun _ => trivial)).trans
    (all_targets_conservative_iff e p M)

/- Finite menus. No appeal to a soundness oracle. -/
def indexed (l : List Nat) : Menu := fun i => i ∈ l
def pick (p : Laws X) (l : List Nat) (u : Word X) :=
  (l.find? (clean p u)).getD 0

def Prioritized (p : Laws X) (l : List Nat) :=
  l.Pairwise (fun i j => Implies p i j → Implies p j i)

theorem count_strict {a b : Y → Bool} {l : List Y} {x : Y}
    (mono : ∀ y, a y = true → b y = true) (mem : x ∈ l)
    (neg : a x ≠ true) (pos : b x = true) : l.countP a < l.countP b := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp mem
  have h (w : List Y) : w.countP a ≤ w.countP b :=
    List.countP_mono_left fun y _ => mono y
  rw [List.countP_append,List.countP_append,List.countP_cons,List.countP_cons,
    ite_eq_right neg,ite_eq_left pos]
  have := h s
  have := h t
  omega

def byScore (score : Nat → Nat) (l : List Nat) :=
  l.mergeSort (fun i j => decide (score j ≤ score i))

theorem ordered_score (p : Laws X) (score : Nat → Nat) (l : List Nat)
    (strict : ∀ i j, Implies p i j → ¬ Implies p j i → score i < score j) :
    Prioritized p (byScore score l) := by
  classical
  have h := List.pairwise_mergeSort (le := fun i j => decide (score j ≤ score i))
    (by simp; omega) (by simp; omega) l
  exact h.imp fun {i j} ge le => Classical.byContradiction fun ne =>
    Nat.not_lt_of_ge (of_decide_eq_true ge) (strict i j le ne)

theorem pick_conservative (p : Laws X) (l : List Nat) : Conservative p (pick p l) := by
  intro u v _ pre live
  unfold pick at *
  cases hu : l.find? (clean p u) with
  | none =>
    have nv : l.find? (clean p v) = none :=
      List.find?_eq_none.mpr fun j hj h =>
        List.find?_eq_none.mp hu j hj (clean_prefix pre h)
    rw [nv]
  | some i =>
    rw [hu] at live
    obtain ⟨_,a,b,eq,h⟩ := List.find?_eq_some_iff_append.mp hu
    have hv : l.find? (clean p v) = some i := by
      refine List.find?_eq_some_iff_append.mpr ⟨live,a,b,eq,?_⟩
      intro j hj
      have ne : clean p v j ≠ true := fun y => by
        have := h j hj
        simp [clean_prefix pre y] at this
      simpa using ne
    rw [hv]

theorem pick_live {p : Laws X} {l : List Nat} {u : Word X}
    (ex : ∃ j ∈ l, clean p u j = true) :
    pick p l u ∈ l ∧ clean p u (pick p l u) = true := by
  unfold pick
  cases h : l.find? (clean p u) with
  | none =>
    obtain ⟨j,hj,live⟩ := ex
    exact absurd live (List.find?_eq_none.mp h j hj)
  | some j => exact ⟨List.mem_of_find?_eq_some h,List.find?_some h⟩

theorem pick_correct {p : Laws X} {l : List Nat} {M : Menu}
    (ord : Prioritized p l) (menu : ∀ i, i ∈ l ↔ M i)
    {T : Target X} {u : Word X} (all : ∀ i ∈ l, clean p u i = true ↔ Sound p T i)
    (best : ∃ i, Weakest p M T i) : Weakest p M T (pick p l u) := by
  obtain ⟨j,mj,sj,dom⟩ := best
  have hj := (menu j).mpr mj
  have cj := (all j hj).mpr sj
  unfold pick
  cases h : l.find? (clean p u) with
  | none => exact absurd cj (List.find?_eq_none.mp h j hj)
  | some i =>
    have mi := List.mem_of_find?_eq_some h
    have si := (all i mi).mp (List.find?_some h)
    have le := dom i ((menu i).mp mi) si
    obtain ⟨_,a,b,eq,prior⟩ := List.find?_eq_some_iff_append.mp h
    have back : Implies p j i := by
      rw [eq] at hj ord
      rcases List.mem_append.mp hj with first | last
      · have := prior j first
        simp [cj] at this
      rcases List.mem_cons.mp last with rfl | last
      · exact fun _ e => e
      · exact (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ last le
    exact ⟨(menu i).mp mi,si,fun k mk sk x hx => back x (dom k mk sk x hx)⟩

theorem pick_learns {p : Laws X} {M : Menu} {l : List Nat} {C : Target X → Prop}
    (ord : Prioritized p l) (menu : ∀ i, i ∈ l ↔ M i)
    (best : ∀ T, C T → ∃ i, Weakest p M T i) : Solves p M C (pick p l) := by
  intro T hc s
  obtain ⟨N,hN⟩ := finite_time (fun i n => clean p (s.atN n) i = true ↔ Sound p T i)
    l (fun i _ => clean_limit p s i)
  have g := pick_correct ord menu (hN (N+1) (by omega)) (best T hc)
  exact ⟨_,g,N+1,fun n hn => pick_conservative p l _ _ (by rw [s.len]; omega)
    (s.mono hn) (sound_clean g.2.1 (s.legal n))⟩

def scoreOn (xs : List X) (p : Laws X) (i : Nat) := xs.countP (p i)
def finiteLearner (xs : List X) (p : Laws X) (l : List Nat) :=
  pick p (byScore (scoreOn xs p) l)

theorem finite_correct (xs : List X) (covers : ∀ x, x ∈ xs) (p : Laws X)
    (l : List Nat) (C : Target X → Prop)
    (best : ∀ T, C T → ∃ i, Weakest p (indexed l) T i) :
    Solves p (indexed l) C (finiteLearner xs p l) := by
  classical
  refine pick_learns (ordered_score p _ l ?_) (fun i => List.mem_mergeSort) best
  intro i j le ne
  have ex : ∃ x, p j x = true ∧ p i x ≠ true :=
    Classical.byContradiction fun no => ne (fun x hx =>
      Classical.byContradiction fun bad => no ⟨x,hx,bad⟩)
  obtain ⟨x,hx,bad⟩ := ex
  exact count_strict le (covers x) bad hx

/- Changes are counted only between actual reports, starting at entry one. -/
def changesRev (L : Learner X) : Word X → Nat
  | [] => 0
  | a :: r => changesRev L r +
      if 0 < r.length ∧ L r.reverse ≠ L (r.reverse ++ [a]) then 1 else 0

def changes (L : Learner X) (u : Word X) := changesRev L u.reverse

theorem changes_snoc (L : Learner X) (u : Word X) (a) :
    changes L (u ++ [a]) = changes L u +
      if 0 < u.length ∧ L u ≠ L (u ++ [a]) then 1 else 0 := by
  simp [changes,changesRev]

theorem snoc_ind {P : List Y → Prop} (nil : P [])
    (step : ∀ u a, P u → P (u ++ [a])) (w : List Y) : P w := by
  suffices ∀ r : List Y, P r.reverse by simpa using this w.reverse
  intro r
  induction r with
  | nil => exact nil
  | cons a r ih => rw [List.reverse_cons]; exact step _ _ ih

theorem changes_prefix (L : Learner X) {u v} (pre : u <+: v) (pos : 0 < u.length) :
    changes L u ≤ changes L v ∧ (changes L u = changes L v → L u = L v) := by
  obtain ⟨w,rfl⟩ := pre
  induction w using snoc_ind with
  | nil => simp
  | step w a ih =>
    rw [← List.append_assoc,changes_snoc]
    have hp : 0 < (u ++ w).length := by simp; omega
    split
    · omega
    · rename_i h
      exact ⟨ih.1,fun e => (ih.2 e).trans (Classical.byContradiction fun ne => h ⟨hp,ne⟩)⟩

/-- The order obstruction for every conservative, consistent run. -/
def TraceOrder (p : Laws X) (l : List Nat) :=
  l.Pairwise (fun i j => ¬ Implies p i j)

theorem trace_snoc {p : Laws X} {r : List Nat} {u : Word X} {i}
    (ord : TraceOrder p r) (dead : ∀ j ∈ r, clean p u j ≠ true)
    (live : clean p u i = true) : TraceOrder p (r ++ [i]) := by
  refine List.pairwise_append.mpr ⟨ord,List.pairwise_singleton ..,?_⟩
  intro j hj k hk le
  have eq : k = i := by simpa using hk
  subst k
  exact dead _ hj (clean_down le live)

theorem trace_bound {p : Laws X} {M : Menu} {L : Learner X} (keep : Conservative p L)
    (v : Word X) (consistent : ∀ u, u <+: v → 0 < u.length → M (L u) ∧ clean p u (L u) = true)
    (pos : 0 < v.length) :
    ∃ l, TraceOrder p l ∧ (∀ j ∈ l, M j) ∧ l.length = changes L v + 1 := by
  have aux (w : Word X) (hw : w <+: v) :
      ∃ r, TraceOrder p r ∧ (∀ j ∈ r, M j) ∧ r.length = changes L w ∧
        ∀ j ∈ r, clean p w j ≠ true := by
    induction w using snoc_ind with
    | nil => exact ⟨[],List.Pairwise.nil,by simp,rfl,by simp⟩
    | step w a ih =>
      have pre := List.prefix_append w [a]
      have sub := pre.trans hw
      obtain ⟨r,ord,mem,len,dead⟩ := ih sub
      have old (j) (hj : j ∈ r) : clean p (w ++ [a]) j ≠ true :=
        fun h => dead j hj (clean_prefix pre h)
      rw [changes_snoc]
      split
      · rename_i h
        obtain ⟨m,c⟩ := consistent w sub h.1
        refine ⟨r ++ [L w],trace_snoc ord dead c,?_,by simp [len],?_⟩
        · intro j hj
          rcases List.mem_append.mp hj with hj | hj
          · exact mem j hj
          · simp at hj; exact hj ▸ m
        · intro j hj
          rcases List.mem_append.mp hj with hj | hj
          · exact old j hj
          · simp at hj; subst j
            exact fun hit => h.2 (keep _ _ h.1 pre hit).symm
      · exact ⟨r,ord,mem,len,old⟩
  obtain ⟨r,ord,mem,len,dead⟩ := aux v List.prefix_rfl
  obtain ⟨m,c⟩ := consistent v List.prefix_rfl pos
  refine ⟨r ++ [L v],trace_snoc ord dead c,?_,by simp [len]⟩
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact mem j hj
  · simp at hj; exact hj ▸ m

def Represents (p : Laws X) (M : Menu) (r : List Nat) :=
  ∀ i, M i → ∃ j ∈ r, Implies p i j ∧ Implies p j i

theorem trace_length {p : Laws X} {M : Menu} {r l : List Nat}
    (rep : Represents p M r) (ord : TraceOrder p l) (mem : ∀ i ∈ l, M i) :
    l.length ≤ r.length := by
  classical
  let f := fun i => if h : M i then (rep i h).choose else 0
  have spec (i) (hi : i ∈ l) : f i ∈ r ∧ Implies p i (f i) ∧ Implies p (f i) i := by
    simp only [f,dite_eq_left (mem i hi)]
    exact (rep i (mem i hi)).choose_spec
  have nd : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ord
    intro i j hi hj hij eq
    change f i = f j at eq
    have le := (spec i hi).2.1
    rw [eq] at le
    exact hij fun x hx => (spec j hj).2.2 x (le x hx)
  have sub : l.map f ⊆ r := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact (spec i hi).1
  simpa using nd.length_le_of_subset sub

theorem pick_bound (p : Laws X) (l : List Nat) {r : List Nat}
    (rep : Represents p (indexed l) r) (u : Word X)
    (feasible : ∃ i ∈ l, clean p u i = true) :
    changes (pick p l) u ≤ r.length - 1 := by
  by_cases pos : 0 < u.length
  · obtain ⟨i,hi,hc⟩ := feasible
    obtain ⟨t,ord,mem,len⟩ := trace_bound (M := indexed l) (pick_conservative p l) u
      (fun _ pre _ => pick_live ⟨i,hi,clean_prefix pre hc⟩) pos
    have := trace_length rep ord mem
    omega
  · have eq := List.eq_nil_of_length_eq_zero (show u.length = 0 by omega)
    subst u
    exact Nat.zero_le _

theorem finite_bound (xs : List X) (p : Laws X) (l : List Nat)
    {T : Target X} (feasible : ∃ i ∈ l, Sound p T i) {u : Word X}
    (hu : Fits u (failures T)) :
    changes (finiteLearner xs p l) u ≤ l.length - 1 := by
  obtain ⟨i,hi,hs⟩ := feasible
  exact pick_bound p _ (r := l)
    (fun j hj => ⟨j,List.mem_mergeSort.mp hj,fun _ h => h,fun _ h => h⟩)
    u ⟨i,List.mem_mergeSort.mpr hi,sound_clean hs hu⟩

/- Finite implication quotient on an arbitrary case space. -/
theorem order_menu (p : Laws X) (l : List Nat) :
    ∃ r, Prioritized p r ∧ ∀ i, i ∈ r ↔ i ∈ l := by
  classical
  let rank := fun i => l.countP (fun j => decide (Implies p j i))
  let r := byScore rank l
  have mem : ∀ i, i ∈ r ↔ i ∈ l := fun _ => List.mem_mergeSort
  have pw : r.Pairwise (fun i j => decide (rank j ≤ rank i) = true) :=
    List.pairwise_mergeSort (le := fun i j => decide (rank j ≤ rank i))
      (by simp; omega) (by simp; omega) l
  refine ⟨r,pw.imp_of_mem ?_,mem⟩
  intro i j _ hj h le
  apply Classical.byContradiction
  intro ne
  have lt : rank i < rank j := by
    refine count_strict (fun k hk => ?_) ((mem j).mp hj)
      (by simp [ne]) (decide_eq_true (show Implies p j j from fun _ e => e))
    have ki : Implies p k i := of_decide_eq_true hk
    exact decide_eq_true (show Implies p k j from fun x hx => le x (ki x hx))
  exact Nat.not_lt_of_ge (of_decide_eq_true h) lt

theorem representatives_in_menu {p : Laws X} {M : Menu} {r : List Nat}
    (rep : Represents p M r) :
    ∃ l, Represents p M l ∧ ∀ i ∈ l, M i := by
  classical
  let has := fun j => ∃ i, M i ∧ Implies p i j ∧ Implies p j i
  let f := fun j => if h : has j then h.choose else 0
  have spec (j) (h : has j) : M (f j) ∧ Implies p (f j) j ∧ Implies p j (f j) := by
    simp only [f,dite_eq_left h]
    exact h.choose_spec
  refine ⟨(r.filter (fun j => decide (has j))).map f,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,ij,ji⟩ := rep i hi
    have hh : has j := ⟨i,hi,ij,ji⟩
    have s := spec j hh
    exact ⟨f j,List.mem_map_of_mem (List.mem_filter.mpr ⟨hj,decide_eq_true hh⟩),
      fun x hx => s.2.2 x (ij x hx),fun x hx => ji x (s.2.1 x hx)⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (spec _ (of_decide_eq_true (List.mem_filter.mp hj).2)).1

theorem quotient_bound (p : Laws X) (M : Menu) (C : Target X → Prop)
    {r : List Nat} (rep : Represents p M r) (best : ∀ T, C T → ∃ i, Weakest p M T i) :
    ∃ L, Solves p M C L ∧ Conservative p L ∧
      ∀ T, C T → ∀ u, Fits u (failures T) → changes L u ≤ r.length - 1 := by
  obtain ⟨l,rl,ml⟩ := representatives_in_menu rep
  obtain ⟨a,ord,ma⟩ := order_menu p l
  have inc (j) (hj : j ∈ a) := ml j ((ma j).mp hj)
  have subbest (T) (hc : C T) : ∃ i, Weakest p (indexed l) T i := by
    obtain ⟨i,mi,si,dom⟩ := best T hc
    obtain ⟨j,hj,ij,ji⟩ := rl i mi
    exact ⟨j,hj,fun x hx => si x (ji x hx),
      fun k hk sk x hx => ij x (dom _ (ml k hk) sk x hx)⟩
  refine ⟨pick p a,?_,pick_conservative p a,?_⟩
  · intro T hc s
    obtain ⟨i,hi,ev⟩ := pick_learns ord ma subbest T hc s
    refine ⟨i,⟨ml _ hi.1,hi.2.1,?_⟩,ev⟩
    intro j mj sj x hx
    obtain ⟨k,hk,jk,kj⟩ := rl j mj
    exact hi.2.2 _ hk (fun y hy => sj y (kj y hy)) x (jk x hx)
  · intro T hc u hu
    obtain ⟨i,hi⟩ := subbest T hc
    exact pick_bound p a (fun j hj => rep j (inc j hj)) u
      ⟨i,(ma i).mpr hi.1,sound_clean hi.2.1 hu⟩

theorem correct_extension {C : Θ → Prop} {obs : Θ → Target X}
    {good : Θ → Nat → Prop} {L : Learner X} (learn : Learns C obs good L)
    {θ : Θ} (hc : C θ) (s : Text (obs θ)) {u : Word X} (hu : Fits u (obs θ)) :
    ∃ v, u <+: v ∧ Fits v (obs θ) ∧ good θ (L v) := by
  obtain ⟨t,ht⟩ := extend_text s hu
  obtain ⟨i,hi,N,hN⟩ := learn θ hc t
  exact ⟨t.atN (max N u.length),(by have h := t.mono (Nat.le_max_right N u.length); rw [ht] at h; exact h),t.legal _,
    by rw [hN _ (Nat.le_max_left ..)]; exact hi⟩

namespace Chain

variable (n : Nat)

def listX : Listing (Fin n) where
  read i := if h : i < n then some ⟨i,h⟩ else none
  onto x := ⟨x.val,by simp [x.isLt]⟩

def law : Laws (Fin n) := fun i x => decide (x.val < i)
def menu := List.range (n+1)
def target (k : Nat) : Target (Fin n) := fun x => x.val < k
def family (T : Target (Fin n)) := ∃ k, k ≤ n ∧ T = target n k

theorem best (k : Nat) (hk : k ≤ n) : Weakest (law n) (indexed (menu n)) (target n k) k :=
  ⟨List.mem_range.mpr (Nat.lt_succ_of_le hk),fun x hx => (of_decide_eq_true hx : x.val < k),
    fun _ _ hj x hx => decide_eq_true (show x.val < k from hj x hx)⟩

theorem unique {k i} (hk : k ≤ n)
    (g : Weakest (law n) (indexed (menu n)) (target n k) i) : i = k := by
  have hi : i < n+1 := List.mem_range.mp g.1
  have h1 : i ≤ k := by
    apply Nat.le_of_not_gt
    intro lt
    have h : k < k := g.2.1 ⟨k,by omega⟩ (decide_eq_true lt)
    omega
  have le := g.2.2 _ (best n k hk).1 (best n k hk).2.1
  have h2 : k ≤ i := by
    apply Nat.le_of_not_gt
    intro lt
    have h : i < i := of_decide_eq_true (le ⟨i,by omega⟩ (decide_eq_true lt))
    omega
  omega

def algorithm := finiteLearner (List.finRange n) (law n) (menu n)
theorem upper : Solves (law n) (indexed (menu n)) (family n) (algorithm n) ∧
    ∀ T, family n T → ∀ s : Text (failures T), ∀ t, changes (algorithm n) (s.atN t) ≤ n := by
  constructor
  · refine finite_correct _ List.mem_finRange _ _ _ ?_
    rintro T ⟨k,hk,rfl⟩
    exact ⟨k,best n k hk⟩
  · rintro T ⟨k,hk,rfl⟩ s t
    have g := best n k hk
    have b := finite_bound (List.finRange n) (law n) (menu n) ⟨k,g.1,g.2.1⟩ (s.legal t)
    simpa [menu,algorithm] using b

theorem force_tail {L : Learner (Fin n)}
    (learn : Solves (law n) (indexed (menu n)) (family n) L)
    (k : Nat) (hk : k ≤ n) (u : Word (Fin n)) (pos : 0 < u.length)
    (fit : Fits u (failures (target n k))) (output : L u = k) :
    ∃ v, Fits v (failures (target n 0)) ∧ changes L u + k ≤ changes L v := by
  induction k generalizing u with
  | zero => exact ⟨u,fit,Nat.le_refl _⟩
  | succ k ih =>
    have next : Fits u (failures (target n k)) :=
      fun x hx lt => fit x hx (Nat.lt_succ_of_lt lt)
    have hc : family n (target n k) := ⟨k,by omega,rfl⟩
    obtain ⟨v,pre,hv,g⟩ := correct_extension learn hc ((listX n).text _) next
    have eq := unique n (by omega) g
    have grow : changes L u < changes L v := by
      obtain ⟨le,same⟩ := changes_prefix L pre pos
      exact Nat.lt_of_le_of_ne le fun e => by have := same e; omega
    obtain ⟨w,hw,b⟩ := ih (by omega) v (Nat.lt_of_lt_of_le pos pre.length_le) hv eq
    exact ⟨w,hw,by omega⟩

/-- Every successful learner can be forced to change n times on one
complete presentation of the empty target, even with no consistency rule. -/
theorem lower {L : Learner (Fin n)}
    (learn : Solves (law n) (indexed (menu n)) (family n) L) :
    ∃ s : Text (failures (target n 0)), ∃ t, n ≤ changes L (s.atN t) := by
  have hc : family n (target n n) := ⟨n,Nat.le_refl _,rfl⟩
  have fit : Fits [none] (failures (target n n)) := by simp [Fits]
  obtain ⟨u,pre,hu,g⟩ := correct_extension learn hc ((listX n).text _) fit
  obtain ⟨v,hv,b⟩ := force_tail n learn n (Nat.le_refl _) u pre.length_le hu
    (unique n (Nat.le_refl _) g)
  obtain ⟨s,hs⟩ := extend_text ((listX n).text _) hv
  exact ⟨s,v.length,by rw [hs]; omega⟩

theorem sharp : ∃ s : Text (failures (target n 0)), ∃ t,
    changes (algorithm n) (s.atN t) = n := by
  obtain ⟨s,t,h⟩ := lower n (upper n).1
  exact ⟨s,t,Nat.le_antisymm ((upper n).2 _ ⟨0,Nat.zero_le _,rfl⟩ s t) h⟩

example : changes (algorithm 3) [none,some 2,some 1,some 0] = 3 := by
  have h : byScore (scoreOn (List.finRange 3) (law 3)) (menu 3) = [3,2,1,0] := by
    simp [byScore,menu,List.range_succ,List.mergeSort,scoreOn,law,List.finRange_succ]
  unfold algorithm finiteLearner
  rw [h]
  decide

end Chain

/- Finite case spaces, allowing infinitely many names and arbitrary goals. -/
theorem finite_content_bound (xs : List X) (covers : ∀ x, x ∈ xs)
    (L : Learner X) (stable : ∀ u v, Unseen u = Unseen v → L u = L v)
    (w : Word X) : changes L w ≤ xs.length := by
  classical
  let seen (u : Word X) := fun x : X => decide (some x ∈ u)
  suffices changes L w ≤ xs.countP (seen w) from Nat.le_trans this List.countP_le_length
  induction w using snoc_ind with
  | nil => exact Nat.zero_le _
  | step u a ih =>
    have mono : ∀ x, seen u x = true → seen (u ++ [a]) x = true := by
      intro x h
      simp [seen] at h ⊢
      exact .inl h
    rw [changes_snoc]
    split
    · rename_i h
      have ex : ∃ x, some x ∉ u ∧ some x ∈ u ++ [a] := by
        apply Classical.byContradiction
        intro no
        apply h.2
        apply stable
        funext x
        exact propext ⟨fun absent hit => no ⟨x,absent,hit⟩,
          fun absent hit => absent (List.mem_append_left _ hit)⟩
      obtain ⟨x,hx,hit⟩ := ex
      have lt := count_strict mono (covers x) (by simp [seen,hx]) (by simp only [seen,hit,decide_true])
      omega
    · exact Nat.le_trans ih (List.countP_mono_left fun x _ => mono x)

def finiteListing (xs : List X) (covers : ∀ x, x ∈ xs) : Listing X :=
  ⟨fun n => xs[n]?,fun x => List.mem_iff_getElem?.mp (covers x)⟩

theorem finite_cases_iff (xs : List X) (covers : ∀ x, x ∈ xs)
    (C : Target X → Prop) (good : Target X → Nat → Prop) :
    (∃ L, Learns C failures good L ∧ ∀ u, changes L u ≤ xs.length) ↔
      ∀ T, C T → ∃ i, good T i := by
  classical
  constructor
  · rintro ⟨L,h,_⟩ T ht
    exact necessary (finiteListing xs covers) h ht
  intro valid
  let f (T : Target X) := if h : C T then (valid T h).choose else 0
  refine ⟨fun u => f (Unseen u),?_,finite_content_bound xs covers _ (fun _ _ h => congrArg f h)⟩
  intro T hc s
  have ev (x : X) : ∃ n, ∀ m, n ≤ m → (Unseen (s.atN m) x ↔ T x) := by
    by_cases hx : T x
    · exact ⟨0,fun m _ => ⟨fun _ => hx,fun h e => s.legal m x e h⟩⟩
    obtain ⟨n,hn⟩ := s.full x hx
    exact ⟨n,fun m hm => ⟨fun h => absurd ((s.mono hm).subset hn) h,fun h => absurd h hx⟩⟩
  obtain ⟨N,hN⟩ := finite_time (fun x m => Unseen (s.atN m) x ↔ T x) xs (fun x _ => ev x)
  refine ⟨f T,?_,N,fun m hm => congrArg f (funext fun x => propext (hN m hm x (covers x)))⟩
  simp only [f,dite_eq_left hc]
  exact (valid T hc).choose_spec

theorem pick_content (p : Laws X) (l : List Nat) (u v : Word X)
    (eq : Unseen u = Unseen v) : pick p l u = pick p l v := by
  have same : clean p u = clean p v := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [clean_sound_iff,clean_sound_iff,eq]
  simp only [pick,same]

theorem finite_both_bounds (xs : List X) (covers : ∀ x, x ∈ xs) (p : Laws X) (l : List Nat)
    {T : Target X} (feasible : ∃ i ∈ l, Sound p T i) {u : Word X}
    (hu : Fits u (failures T)) :
    changes (finiteLearner xs p l) u ≤ min xs.length (l.length - 1) :=
  Nat.le_min.mpr ⟨(finite_content_bound xs covers _ (pick_content p _) u),
    (finite_bound xs p l feasible hu)⟩

/- Edge cases. -/
theorem full_target_iff (p : Laws X) (M : Menu) (i : Nat) :
    Weakest p M (fun _ => True) i ↔ M i ∧ ∀ j, M j → Implies p j i :=
  ⟨fun h => ⟨h.1,fun j hj => h.2.2 j hj (fun _ _ => trivial)⟩,
    fun h => ⟨h.1,fun _ _ => trivial,fun j hj _ => h.2 j hj⟩⟩

theorem empty_target_iff (p : Laws X) (M : Menu) (i : Nat) :
    Weakest p M (fun _ => False) i ↔ M i ∧ ∀ x, p i x = false := by
  constructor
  · exact fun h => ⟨h.1,fun x => Bool.eq_false_iff.mpr (h.2.1 x)⟩
  · exact fun h => ⟨h.1,fun x hx => by simp [h.2 x] at hx,fun _ _ hj x hx => (hj x hx).elim⟩

theorem empty_alphabet_iff (p : Laws Empty) (M : Menu) (T : Target Empty) (i : Nat) :
    Weakest p M T i ↔ M i :=
  ⟨fun h => h.1,fun h => ⟨h,(fun x => nomatch x),(fun _ _ _ x => nomatch x)⟩⟩

theorem empty_menu_iff (e : Listing X) (p : Laws X) (C : Target X → Prop) :
    (∃ L, Solves p (indexed []) C L) ↔ ∀ T, ¬ C T := by
  constructor
  · rintro ⟨L,h⟩ T hc
    obtain ⟨i,g⟩ := necessary e h hc
    exact List.not_mem_nil g.1
  · exact fun h => ⟨fun _ => 0,fun T hc => absurd hc (h T)⟩

theorem single_iff (e : Listing X) (p : Laws X) (i : Nat) (C : Target X → Prop) :
    (∃ L, Solves p (indexed [i]) C L) ↔ ∀ T, C T → Sound p T i := by
  constructor
  · rintro ⟨L,h⟩ T hc
    obtain ⟨j,mj,sj,_⟩ := necessary e h hc
    have eq : j = i := List.mem_singleton.mp mj
    exact eq ▸ sj
  · intro h
    refine ⟨fun _ => i,fun T hc _ => ⟨i,⟨by simp [indexed],h T hc,?_⟩,0,fun _ _ => rfl⟩⟩
    intro j hj _
    have eq : j = i := List.mem_singleton.mp hj
    subst j
    exact fun _ hx => hx

theorem duplicate_iff (p : Laws X) {M' : Menu} {i j} (mi : M' i) (mj : M' j)
    (eq : ∀ x, p i x = p j x) (T : Target X) :
    Weakest p M' T i ↔ Weakest p M' T j := by
  simp only [Weakest,Sound,Implies,eq,mi,mj]

theorem weakest_same_extension {p : Laws X} {M : Menu} {T : Target X} {i j}
    (a : Weakest p M T i) (b : Weakest p M T j) : ∀ x, p i x = p j x :=
  fun x => Bool.eq_iff_iff.mpr ⟨b.2.2 _ a.1 a.2.1 x,a.2.2 _ b.1 b.2.1 x⟩

namespace Fork

def law : Laws Bool := fun i x => decide (x = decide (i ≠ 0))
def both := indexed [0,1]
def listing : Listing Bool := finiteListing [false,true] (by intro x; cases x <;> simp)

theorem finite (u : Word Bool) : FiniteSurvivors law both u :=
  ⟨[0,1],fun i hi _ => ⟨i,hi,fun _ e => e,fun _ e => e⟩⟩

theorem incomparable : ¬ Implies law 0 1 ∧ ¬ Implies law 1 0 :=
  ⟨fun h => by have := h false (by decide); contradiction,
    fun h => by have := h true (by decide); contradiction⟩

theorem no_best : ¬ ∃ i, Weakest law both (fun _ => True) i := by
  rintro ⟨i,h⟩
  obtain ⟨mem,dom⟩ := (full_target_iff ..).mp h
  simp [both,indexed] at mem
  rcases mem with rfl | rfl
  · exact incomparable.2 (dom 1 (by simp [both,indexed]))
  · exact incomparable.1 (dom 0 (by simp [both,indexed]))

theorem finite_alone_fails :
    ¬ ∃ L, Solves law both (fun T => T = (fun _ => True)) L := by
  rintro ⟨L,h⟩
  exact no_best (necessary listing h (θ := fun _ => True) rfl)

theorem conservative_incomparable :
    ∃ L, Solves law both (fun T => ∃ i, both i ∧ T = denotes law i) L ∧ Conservative law L := by
  have rep : Represents law both [0,1] := fun i hi => ⟨i,hi,fun _ h => h,fun _ h => h⟩
  have h := quotient_bound law both (fun T => ∃ i, both i ∧ T = denotes law i) rep (by
    rintro T ⟨i,hi,rfl⟩
    exact ⟨i,hi,fun _ e => e,fun _ _ hj => hj⟩)
  obtain ⟨L,a,b,_⟩ := h
  exact ⟨L,a,b⟩

end Fork

/- Approximation. Pairwise comparison works even when the infimum
is not attained. The characterization does not require boundedness. -/
section Loss

variable {R : Type} [LE R] [Add R]

def Near (p : Laws X) (M : Menu) (loss : Target X → Nat → R)
    (ε : R) (T : Target X) (i : Nat) :=
  M i ∧ Sound p T i ∧ ∀ j, M j → Sound p T j → loss T i ≤ loss T j + ε

def Infimum (p : Laws X) (M : Menu) (loss : Target X → Nat → R)
    (T : Target X) (b : R) :=
  (∀ j, M j → Sound p T j → b ≤ loss T j) ∧
    ∀ a, (∀ j, M j → Sound p T j → a ≤ loss T j) → a ≤ b

theorem near_infimum_iff [Sub R] (p : Laws X) (M : Menu) (loss : Target X → Nat → R)
    (ε : R) (T : Target X) (i : Nat) {b : R} (glb : Infimum p M loss T b)
    (shift : ∀ a c : R, a ≤ c + ε ↔ a - ε ≤ c)
    (trans : ∀ a b c : R, a ≤ b → b ≤ c → a ≤ c) :
    Near p M loss ε T i ↔ M i ∧ Sound p T i ∧ loss T i ≤ b + ε := by
  constructor
  · rintro ⟨mi,si,h⟩
    exact ⟨mi,si,(shift _ _).mpr (glb.2 _ (fun j mj sj => (shift _ _).mp (h j mj sj)))⟩
  · rintro ⟨mi,si,h⟩
    exact ⟨mi,si,fun j mj sj => (shift _ _).mpr
      (trans _ _ _ ((shift _ _).mp h) (glb.1 j mj sj))⟩

theorem approximate_iff (e : Listing X) (p : Laws X) (M : Menu) (C : Target X → Prop)
    (loss : Target X → Nat → R) (ε : R) :
    (∃ L, Learns C failures (Near p M loss ε) L) ↔
    ∃ label veto, Covers e C failures (Near p M loss ε) label veto :=
  learnable_iff ..

theorem approximate_computable_iff [DecidableEq X] (e : Listing X)
    (p : Laws X) (M : Menu) (C : Target X → Prop)
    (loss : Target X → Nat → R) (ε : R) :
    (∃ L, Recursive e L ∧ Learns C failures (Near p M loss ε) L) ↔
    ∃ label veto, Recursive e label ∧ Recursive e (fun b : Nat × Nat => veto b.1 b.2) ∧
      Covers e C failures (Near p M loss ε) label veto :=
  computable_iff ..

end Loss

/-- Fixed natural prices on a finite menu. -/
def cheapest (p : Laws X) (l : List Nat) (cost : Nat → Nat) :=
  pick p (l.mergeSort fun i j => decide (cost i ≤ cost j))

theorem cheapest_correct (p : Laws X) (l : List Nat) (cost : Nat → Nat)
    (C : Target X → Prop) (feasible : ∀ T, C T → ∃ i ∈ l, Sound p T i) (ε : Nat) :
    Learns C failures (Near p (indexed l) (fun _ => cost) ε) (cheapest p l cost) := by
  intro T hc s
  let r := l.mergeSort fun i j => decide (cost i ≤ cost j)
  have ord : r.Pairwise (fun i j => cost i ≤ cost j) :=
    (List.pairwise_mergeSort (le := fun i j => decide (cost i ≤ cost j))
      (by simp; omega) (by simp; omega) l).imp fun h => of_decide_eq_true h
  obtain ⟨N,hN⟩ := finite_time (fun i n => clean p (s.atN n) i = true ↔ Sound p T i)
    l (fun i _ => clean_limit p s i)
  let u := s.atN (N+1)
  have all : ∀ i ∈ l, clean p u i = true ↔ Sound p T i := hN (N+1) (by omega)
  have someLive : ∃ i ∈ r, clean p u i = true := by
    obtain ⟨j,hj,sj⟩ := feasible T hc
    exact ⟨j,List.mem_mergeSort.mpr hj,(all j hj).mpr sj⟩
  obtain ⟨mi,ci⟩ := pick_live someLive
  let i := pick p r u
  have mem : i ∈ l := List.mem_mergeSort.mp mi
  have si := (all i mem).mp ci
  refine ⟨i,⟨mem,si,?_⟩,N+1,fun n hn => pick_conservative p r u _
    (by simp [u,s.len]) (s.mono hn) (sound_clean si (s.legal n))⟩
  intro j mj sj
  have found : r.find? (clean p u) = some i := by
    unfold i pick
    cases eq : r.find? (clean p u) with
    | some _ => rfl
    | none => exact absurd ci (List.find?_eq_none.mp eq _ mi)
  have hj : j ∈ r := List.mem_mergeSort.mpr mj
  obtain ⟨_,a,b,eq,prior⟩ := List.find?_eq_some_iff_append.mp found
  rw [eq] at hj ord
  rcases List.mem_append.mp hj with hj | hj
  · have := prior j hj
    simp [(all _ mj).mpr sj] at this
  rcases List.mem_cons.mp hj with eq | tail
  · rw [eq]; exact Nat.le_add_right _ _
  · exact Nat.le_trans ((List.pairwise_cons.mp
      (List.pairwise_append.mp ord).2.1).1 j tail) (Nat.le_add_right _ _)

namespace Atoms

def price (_ : Target Nat) (i : Nat) : Nat := if i = 0 then 1 else 0
theorem bounded (T : Target Nat) (i) : price T i ≤ 1 := by unfold price; split <;> omega

theorem exact_price_iff (T : Target Nat) (h : small T) (i) :
    Near law allLaws price 0 T i ↔ Weakest law allLaws T i := by
  constructor
  · rintro ⟨mi,si,cheap⟩
    refine ⟨mi,si,fun j _ sj x hx => ?_⟩
    cases i with
    | zero =>
      have := cheap (x+1) trivial (present_good h (sj x hx)).2.1
      simp [price] at this
    | succ k =>
      have t : T k := si k (by simp [law])
      exact decide_eq_true (h _ _ t (sj x hx))
  · intro g
    refine ⟨g.1,g.2.1,fun j _ sj => ?_⟩
    cases j with
    | zero => exact bounded T i
    | succ k =>
      have hit := g.2.2 _ trivial sj k (by simp [law])
      have ne : i ≠ 0 := by intro eq; rw [eq] at hit; cases hit
      simp [price,ne]

theorem tolerance_threshold (ε : Nat) :
    (∃ L, Learns small failures (Near law allLaws price ε) L) ↔ 1 ≤ ε := by
  constructor
  · rintro ⟨L,h⟩
    by_cases hz : ε = 0
    · subst ε
      apply False.elim
      apply impossible
      refine ⟨L,fun T hc s => ?_⟩
      obtain ⟨i,hi,ev⟩ := h T hc s
      exact ⟨i,(exact_price_iff T hc i).mp hi,ev⟩
    · omega
  · intro h
    refine ⟨fun _ => 0,fun T _ _ =>
      ⟨0,⟨trivial,(fun x hx => by cases hx),?_⟩,0,fun _ _ => rfl⟩⟩
    intro j _ _
    exact Nat.le_trans (bounded T 0) (by omega)

end Atoms

/- All subsets of Nat have a weakest law here. Even finite membership
experiments cannot uniformly distinguish cofinite from coinfinite targets. -/
namespace Tails

def law : Laws Nat
  | 0 => fun _ => false
  | i+1 => fun x => decide (i ≤ x)

theorem all_best (T : Target Nat) : ∃ i, Weakest law allLaws T i := by
  classical
  by_cases has : ∃ j, Sound law T (j+1)
  · obtain ⟨i,si,minimal⟩ := least_of_exists has
    refine ⟨i+1,trivial,si,?_⟩
    rintro (_|j) _ sj x hx
    · cases hx
    have ij : i ≤ j := Nat.le_of_not_gt fun lt => minimal j lt sj
    exact decide_eq_true (Nat.le_trans ij (of_decide_eq_true hx))
  · refine ⟨0,trivial,(fun _ hx => by cases hx),?_⟩
    rintro (_|j) _ sj x hx
    · exact hx
    · exact absurd (Exists.intro j sj) has

def avoid (l : List Nat) : Target Nat := fun x => x ∉ l

theorem finite_holes {l : List Nat} {i} (h : Weakest law allLaws (avoid l) i) : i ≠ 0 := by
  obtain ⟨n,hn⟩ := Atoms.fresh (l.map some)
  have sound : Sound law (avoid l) (n+1) :=
    fun x hx hit => hn x (of_decide_eq_true hx) (List.mem_map_of_mem hit)
  have e := h.2.2 _ trivial sound n (by simp [law])
  intro eq
  rw [eq] at e
  cases e

def bound : Questions Nat → Nat
  | .result _ => 0
  | .ask x y n => max (x+1) (max (bound y) (bound n))

theorem locality (q : Questions Nat) (T U : Target Nat)
    (agree : ∀ x, x < bound q → (T x ↔ U x)) : Questions.eval T q = Questions.eval U q := by
  classical
  induction q with
  | result => rfl
  | ask x y n ihy ihn =>
    simp only [bound] at agree
    change (if T x then Questions.eval T y else Questions.eval T n) =
      (if U x then Questions.eval U y else Questions.eval U n)
    simp only [propext (agree x (by omega)),ihy (fun j hj => agree j (by omega)),
      ihn (fun j hj => agree j (by omega))]

theorem diagonal (q : Nat → Questions Nat)
    (often : ∀ (l : List Nat) (k : Nat), ∃ n, k ≤ n ∧ Questions.eval (avoid l) (q n) ≠ 0) :
    ∃ T : Target Nat, (∀ k, ∃ x, k ≤ x ∧ ¬ T x) ∧
      ∀ k, ∃ n, k ≤ n ∧ Questions.eval T (q n) ≠ 0 := by
  classical
  let next := fun (k : Nat) (s : Nat × List Nat) =>
    let n := (often s.2 k).choose
    let x := max s.1 (max k (bound (q n)))
    (x,x :: s.2)
  let s : Nat → Nat × List Nat := Nat.rec (0,[]) next
  let d := fun k => (s k).2
  let b := fun k => (s k).1
  let n := fun k => (often (d k) k).choose
  have fresh (k) : b (k+1) = max (b k) (max k (bound (q (n k)))) := rfl
  have grow (k) : d (k+1) = b (k+1) :: d k := rfl
  have rising (i j) (h : i ≤ j) : b i ≤ b j ∧ d i ⊆ d j := by
    induction h with
    | refl => exact ⟨Nat.le_refl _,fun _ h => h⟩
    | @step j _ ih =>
      rw [grow,fresh]
      exact ⟨Nat.le_trans ih.1 (Nat.le_max_left ..),fun _ h => List.mem_cons.mpr (.inr (ih.2 h))⟩
  let T := fun x => ∀ k, x ∉ d k
  have fixed (k x) (hx : x < bound (q (n k))) : T x ↔ avoid (d k) x := by
    refine ⟨fun h => h k,fun h j => ?_⟩
    have xb : x < b (k+1) := by rw [fresh]; omega
    induction j with
    | zero => exact fun e => h ((rising 0 k (Nat.zero_le _)).2 e)
    | succ j ih =>
      by_cases small : j+1 ≤ k
      · exact fun e => h ((rising _ _ small).2 e)
      have le := (rising (k+1) (j+1) (by omega)).1
      rw [grow]
      simp [ih,show x ≠ b (j+1) by omega]
  refine ⟨T,fun k => ⟨b (k+1),by rw [fresh]; omega,?_⟩,fun k => ?_⟩
  · exact fun h => h (k+1) (by rw [grow]; simp)
  · have a := (often (d k) k).choose_spec
    refine ⟨n k,a.1,?_⟩
    rw [locality _ _ _ (fixed k)]
    exact a.2

theorem no_questions :
    ¬ ∃ Q, WithQuestions (fun _ => True) (Weakest law allLaws) Q := by
  intro h
  obtain ⟨q,hq⟩ := (questions_iff Atoms.listing ..).mp h
  have often (l : List Nat) (k : Nat) :
      ∃ n, k ≤ n ∧ Questions.eval (avoid l) (q n) ≠ 0 := by
    obtain ⟨i,g,N,hN⟩ := hq (avoid l) trivial
    exact ⟨max k N,Nat.le_max_left ..,by rw [hN _ (Nat.le_max_right ..)]; exact finite_holes g⟩
  obtain ⟨T,holes,inf⟩ := diagonal q often
  obtain ⟨i,g,N,hN⟩ := hq T trivial
  cases i with
  | zero =>
    obtain ⟨m,hm,ne⟩ := inf N
    exact ne (hN m hm)
  | succ i =>
    obtain ⟨x,hx,nt⟩ := holes i
    exact nt (g.2.1 x (decide_eq_true hx))

theorem no_refutations : ¬ ∃ L, Solves law allLaws (fun _ => True) L :=
  fun ⟨_,h⟩ => no_questions ⟨_,without_to_with h⟩

end Tails

namespace Duplicates

def emptyLaw : Laws X := fun _ _ => false

theorem stable (T : Target X) (i : Nat) : Weakest emptyLaw allLaws T i :=
  ⟨trivial,(fun _ hx => by cases hx),fun _ _ _ _ hx => hx⟩

theorem constant_solution [DecidableEq X] (e : Listing X) :
    ∃ L : Learner X, Recursive e L ∧ Solves emptyLaw allLaws (fun _ => True) L ∧
      Conservative emptyLaw L ∧ ∀ u, changes L u = 0 := by
  refine ⟨fun _ => 0,.constant 0,fun T _ _ => ⟨0,stable T 0,0,fun _ _ => rfl⟩,
    fun _ _ _ _ _ => rfl,?_⟩
  intro u
  induction u using snoc_ind with
  | nil => rfl
  | step u a ih => rw [changes_snoc]; simp [ih]

end Duplicates

#print axioms necessary
#print axioms locking
#print axioms local_necessity
#print axioms learnable_iff
#print axioms weakest_iff
#print axioms countable_class_iff
#print axioms recursive_select
#print axioms computable_iff
#print axioms computable_weakest_iff
#print axioms questions_iff
#print axioms Atoms.each_has_weakest
#print axioms Atoms.impossible
#print axioms Atoms.learnable_with_questions
#print axioms forced_after
#print axioms conservative_maximal
#print axioms finite_survivors_iff
#print axioms every_finite_sample_iff
#print axioms conservative_iff
#print axioms no_strict_descent
#print axioms unions_iff
#print axioms all_targets_conservative_iff
#print axioms rich_isolation_iff
#print axioms conservative_replacement_iff
#print axioms all_targets_iff
#print axioms finite_correct
#print axioms trace_bound
#print axioms trace_length
#print axioms finite_bound
#print axioms quotient_bound
#print axioms Chain.upper
#print axioms Chain.lower
#print axioms Chain.sharp
#print axioms finite_cases_iff
#print axioms finite_both_bounds
#print axioms full_target_iff
#print axioms empty_target_iff
#print axioms empty_alphabet_iff
#print axioms empty_menu_iff
#print axioms single_iff
#print axioms duplicate_iff
#print axioms Fork.finite_alone_fails
#print axioms Fork.conservative_incomparable
#print axioms near_infimum_iff
#print axioms approximate_iff
#print axioms approximate_computable_iff
#print axioms cheapest_correct
#print axioms Atoms.tolerance_threshold
#print axioms Tails.all_best
#print axioms Tails.no_questions
#print axioms Tails.no_refutations
#print axioms Duplicates.constant_solution

end LearningLaws
