import Mathlib

namespace AlternationDepth

variable {P : Type*} [PartialOrder P]

def Positive : ℕ → Prop
  | 0 => True
  | n + 1 => ¬ Positive n

instance positiveDecidable (n : ℕ) : Decidable (Positive n) := by
  induction n with
  | zero => exact isTrue trivial
  | succ n ih => exact @instDecidableNot _ ih

def Color (F : P → Prop) (n : ℕ) (x : P) := F x ↔ Positive n

/-- An alternating strict chain with exactly `n` edges, ending at `x`. -/
def Ends (F : P → Prop) : ℕ → P → Prop
  | 0, x => F x
  | n + 1, x => Color F (n+1) x ∧ ∃ y, y < x ∧ Ends F n y

theorem ends_color {F : P → Prop} {n : ℕ} {x : P}
    (h : Ends F n x) : Color F n x := by
  cases n with
  | zero => exact ⟨fun _ => trivial, fun _ => h⟩
  | succ n => exact h.1

def Layer (F : P → Prop) (n : ℕ) (x : P) :=
  ∃ y, y ≤ x ∧ Ends F n y

def Up (A : P → Prop) := ∀ ⦃x y⦄, x ≤ y → A x → A y

def Nested (A : ℕ → P → Prop) := ∀ n x, A (n+1) x → A n x

theorem layer_up (F : P → Prop) (n : ℕ) : Up (Layer F n) := by
  rintro x y h ⟨z, hz, he⟩
  exact ⟨z, hz.trans h, he⟩

theorem layer_nested (F : P → Prop) : Nested (Layer F) := by
  rintro n x ⟨y, hy, he⟩
  obtain ⟨z, hz, h⟩ := he.2
  exact ⟨z, hz.le.trans hy, h⟩

theorem nested_le {A : ℕ → P → Prop} (h : Nested A)
    {i j : ℕ} (e : i ≤ j) {x : P} (hx : A j x) : A i x := by
  induction e with
  | refl => exact hx
  | step e ih => exact ih (h _ _ hx)

theorem layer_boundary {F : P → Prop} {n : ℕ} {x : P}
    (h : Layer F n x) (hn : ¬ Layer F (n+1) x) : Color F n x := by
  classical
  obtain ⟨y, hy, he⟩ := h
  by_contra bad
  have opp : Color F (n+1) x := by
    unfold Color at *
    change F x ↔ ¬ Positive n
    tauto
  have ne : y ≠ x := by
    rintro rfl
    exact bad (ends_color he)
  exact hn ⟨x, le_rfl, opp, y, lt_of_le_of_ne hy ne, he⟩

/-- Zero-padded list; length counts layers, not edges. -/
def Cut (A : ℕ → P → Prop) (m : ℕ) := ∀ x, ¬ A m x

def Difference (A : ℕ → P → Prop) (x : P) :=
  ∃ n, A n x ∧ ¬ A (n+1) x ∧ Positive n

theorem difference_boundary {A : ℕ → P → Prop} (ha : Nested A)
    {x : P} {n : ℕ} (h : A n x) (hn : ¬ A (n+1) x) :
    Difference A x ↔ Positive n := by
  constructor
  · rintro ⟨j, hj, hj', p⟩
    rcases lt_trichotomy j n with e | rfl | e
    · exact False.elim (hj' (nested_le ha e h))
    · exact p
    · exact False.elim (hn (nested_le ha e hj))
  · exact fun p => ⟨n,h,hn,p⟩

theorem canonical_least {F : P → Prop} {A : ℕ → P → Prop}
    (up : ∀ i, Up (A i)) (nest : Nested A)
    (rep : ∀ x, F x ↔ Difference A x) (n : ℕ) (x : P) :
    Layer F n x → A n x := by
  classical
  rintro ⟨y, hy, he⟩
  apply up n hy
  induction n generalizing y with
  | zero =>
    obtain ⟨j,h,_,_⟩ := (rep y).mp he
    exact nested_le nest (Nat.zero_le j) h
  | succ n ih =>
    obtain ⟨hc,z,hz,hez⟩ := he
    have h := up n hz.le (ih z (hz.le.trans hy) hez)
    by_contra hn
    have a := (rep y).trans (difference_boundary nest h hn)
    change F y ↔ ¬ Positive n at hc
    tauto

/-- No chain with `m` edges: for a nonempty goal this bounds depth strictly by `m`. -/
def Short (F : P → Prop) (m : ℕ) := ∀ x, ¬ Ends F m x

theorem short_cut_iff (F : P → Prop) (m : ℕ) :
    Short F m ↔ Cut (Layer F) m := by
  constructor
  · rintro h x ⟨y,_,he⟩
    exact h y he
  · exact fun h x he => h x ⟨x,le_rfl,he⟩

private theorem last_layer {A : ℕ → P → Prop} {x : P} {m : ℕ}
    (h : A 0 x) (hc : ¬ A m x) : ∃ i, A i x ∧ ¬ A (i+1) x := by
  classical
  induction m with
  | zero => exact (hc h).elim
  | succ m ih =>
    by_cases hm : A m x
    · exact ⟨m,hm,hc⟩
    · exact ih hm

theorem canonical_difference {F : P → Prop} {m : ℕ} (h : Short F m) (x : P) :
    F x ↔ Difference (Layer F) x := by
  constructor
  · intro hx
    obtain ⟨n,hn,hs⟩ := last_layer (A := Layer F)
      (show Layer F 0 x from ⟨x,le_rfl,hx⟩) ((short_cut_iff F m).mp h x)
    exact ⟨n,hn,hs,(layer_boundary hn hs).mp hx⟩
  · rintro ⟨n,hn,hs,hp⟩
    exact (layer_boundary hn hs).mpr hp

theorem normal_form_iff (F : P → Prop) (m : ℕ) :
    Short F m ↔ ∃ A : ℕ → P → Prop,
      (∀ i, Up (A i)) ∧ Nested A ∧ Cut A m ∧ (∀ x, F x ↔ Difference A x) := by
  constructor
  · intro h
    exact ⟨Layer F,layer_up F,layer_nested F,(short_cut_iff F m).mp h,
      canonical_difference h⟩
  · rintro ⟨A,hu,hn,hc,hr⟩ x he
    exact hc x (canonical_least hu hn hr m x ⟨x,le_rfl,he⟩)

theorem ends_rank {F : P → Prop} (r : P → ℕ) (hr : StrictMono r)
    {n : ℕ} {x : P} (h : Ends F n x) : n ≤ r x := by
  induction n generalizing x with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := h.2
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih he) (hr hy))

private theorem positive_flip (n : ℕ) : (¬ Positive (n+1)) ↔ Positive n := by
  classical
  change (¬ ¬ Positive n) ↔_
  exact not_not

theorem drop_first {F : P → Prop} (n : ℕ) {x : P}
    (h : Ends F (n+1) x) : Ends (fun y => ¬ F y) n x := by
  classical
  induction n generalizing x with
  | zero =>
    have hc := ends_color h
    change F x ↔ ¬ True at hc
    exact fun hx => hc.mp hx trivial
  | succ n ih =>
    obtain ⟨hc,y,hy,he⟩ := h
    refine ⟨?_,y,hy,ih he⟩
    exact (not_congr hc).trans (positive_flip (n+1))

theorem neg_short {F : P → Prop} {m : ℕ} (h : Short F m) :
    Short (fun x => ¬ F x) (m+1) := by
  classical
  intro x he
  have hd := drop_first m he
  have eqf : (fun x => ¬ ¬ F x) = F := by
    funext y
    exact propext not_not
  rw [eqf] at hd
  exact h x hd

section Finite

variable {U : Type*} [DecidableEq U] [Fintype U]
abbrev Goal (U : Type*) := Finset U → Prop

theorem finite_short (F : Goal U) : Short F (Fintype.card U + 1) := by
  intro x hx
  have h := ends_rank (fun s : Finset U => s.card)
    (fun _ _ h => Finset.card_lt_card h) hx
  have := Finset.card_le_univ x
  omega

/-- Bounded enumeration, including the never-true case (code zero). -/
instance endsDec (F : Goal U) [DecidablePred F] (n : ℕ) :
    DecidablePred (Ends F n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidablePred F)
  | succ n ih =>
    intro x
    change Decidable ((F x ↔ Positive (n+1)) ∧ ∃ y, y < x ∧ Ends F n y)
    infer_instance

instance layerDec (F : Goal U) [DecidablePred F] (n : ℕ) :
    DecidablePred (Layer F n) := by
  intro x
  unfold Layer
  infer_instance

def lengths (F : Goal U) [DecidablePred F] : Finset ℕ :=
  ((Finset.range (Fintype.card U + 1)).filter (fun n => ∃ x, Ends F n x)).image Nat.succ

def depthCode (F : Goal U) [DecidablePred F] := (lengths F).sup id

theorem length_mem {F : Goal U} [DecidablePred F] {n : ℕ} :
    n+1 ∈ lengths F ↔ ∃ x, Ends F n x := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
    have : j = n := Nat.succ.inj e
    subst j
    exact (Finset.mem_filter.mp hj).2
  · rintro ⟨x,h⟩
    have b := ends_rank (fun s : Finset U => s.card)
      (fun _ _ e => Finset.card_lt_card e) h
    have := Finset.card_le_univ x
    exact Finset.mem_image.mpr ⟨n,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),x,h⟩,rfl⟩

theorem depthCode_le_iff (F : Goal U) [DecidablePred F] (m : ℕ) :
    depthCode F ≤ m ↔ Short F m := by
  constructor
  · intro h x hx
    have b : m+1 ≤ depthCode F :=
      Finset.le_sup (f := id) (length_mem.mpr ⟨x,hx⟩)
    omega
  · intro h
    apply Finset.sup_le
    intro j hj
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hn).2
    change n+1 ≤ m
    by_contra! bad
    exact (short_cut_iff F m).mp h x
      (nested_le (layer_nested F) (by omega : m ≤ n)
        (show Layer F n x from ⟨x,le_rfl,hx⟩))

theorem neg_gap (F : Goal U) [DecidablePred F] :
    depthCode (fun x => ¬ F x) ≤ depthCode F + 1 ∧
    depthCode F ≤ depthCode (fun x => ¬ F x) + 1 := by
  constructor
  · apply (depthCode_le_iff _ _).mpr
    exact neg_short ((depthCode_le_iff _ _).mp le_rfl)
  · apply (depthCode_le_iff _ _).mpr
    intro x h
    exact (depthCode_le_iff _ _).mp (le_refl (depthCode (fun x => ¬ F x))) x
      (drop_first _ h)

def Minimal (A : Goal U) (s : Finset U) :=
  A s ∧ ∀ t, t ⊂ s → ¬ A t

def Hits (A : Goal U) (s : Finset U) :=
  ∀ t, A t → ∃ u, u ∈ s ∧ u ∈ t

def Blocker (A : Goal U) := Minimal (Hits A)

theorem contains_minimal {A : Goal U} {s : Finset U} (h : A s) :
    ∃ t, t ⊆ s ∧ Minimal A t := by
  classical
  by_cases hm : ∀ t, t ⊂ s → ¬ A t
  · exact ⟨s,le_rfl,h,hm⟩
  · push_neg at hm
    obtain ⟨t,ht,ha⟩ := hm
    obtain ⟨v,hv,hmin⟩ := contains_minimal ha
    exact ⟨v,hv.trans ht.le,hmin⟩
termination_by s.card
decreasing_by exact Finset.card_lt_card ht

theorem hits_blocker_iff (A : Goal U) (s : Finset U) :
    Hits (Blocker A) s ↔ ∃ t, t ⊆ s ∧ A t := by
  classical
  constructor
  · intro h
    by_contra! hn
    have hc : Hits A sᶜ := by
      intro t ht
      have ns : ¬ t ⊆ s := fun e => hn t e ht
      obtain ⟨u,hu,hnot⟩ := Finset.not_subset.mp ns
      exact ⟨u,Finset.mem_compl.mpr hnot,hu⟩
    obtain ⟨t,ht,hmin⟩ := contains_minimal hc
    obtain ⟨u,hu,hut⟩ := h t hmin
    exact Finset.mem_compl.mp (ht hut) hu
  · rintro ⟨t,ht,ha⟩ v hv
    obtain ⟨u,hu,hut⟩ := hv.1 t ha
    exact ⟨u,ht hut,hu⟩

theorem double_blocker (A : Goal U) (ha : Up A) :
    Blocker (Blocker A) = Minimal A := by
  have eqh : Hits (Blocker A) = A := by
    funext s
    apply propext
    rw [hits_blocker_iff]
    exact ⟨fun ⟨_,ht,h⟩ => ha ht h,fun h => ⟨s,le_rfl,h⟩⟩
  exact congrArg Minimal eqh

theorem alternating_hits (F : Goal U) (s : Finset U) :
    F s ↔ ∃ n, Hits (Blocker (Layer F n)) s ∧
      ¬ Hits (Blocker (Layer F (n+1))) s ∧ Positive n := by
  have h (i : ℕ) : Hits (Blocker (Layer F i)) s ↔ Layer F i s := by
    rw [hits_blocker_iff]
    exact ⟨fun ⟨_,e,a⟩ => layer_up F i e a,fun a => ⟨s,le_rfl,a⟩⟩
  simpa only [h, Difference] using canonical_difference (finite_short F) s

/-- All least-cost feasible solutions; empty precisely for infeasible goals. -/
def cheapest (F : Goal U) [DecidablePred F] (cost : Finset U → ℕ) :
    Finset (Finset U) :=
  Finset.univ.filter (fun s => F s ∧ ∀ t, F t → cost s ≤ cost t)

theorem cheapest_spec (F : Goal U) [DecidablePred F] (cost : Finset U → ℕ)
    (s : Finset U) : s ∈ cheapest F cost ↔ F s ∧ ∀ t, F t → cost s ≤ cost t := by
  simp [cheapest]

theorem cheapest_exists (F : Goal U) [DecidablePred F] (cost : Finset U → ℕ)
    (h : ∃ s, F s) : (cheapest F cost).Nonempty := by
  classical
  have ex : ∃ n, ∃ s, F s ∧ cost s = n := by
    obtain ⟨s,hs⟩ := h
    exact ⟨_,s,hs,rfl⟩
  obtain ⟨s,hs,e⟩ := Nat.find_spec ex
  exact ⟨s,(cheapest_spec ..).mpr ⟨hs,fun t ht => e ▸ Nat.find_min' ex ⟨t,ht,rfl⟩⟩⟩

end Finite

/-- Equal-length distinct lists can even represent the empty goal. -/
def duplicate (n : ℕ) (_ : Unit) := n < 2

theorem duplicate_example :
    Nested duplicate ∧ (∀ i, Up (duplicate i)) ∧ Cut duplicate 2 ∧
    (∀ x, ¬ Difference duplicate x) ∧ duplicate ≠ (fun _ _ => False) := by
  refine ⟨fun n _ h => by unfold duplicate at *; omega,
    fun _ _ _ _ h => h,fun _ h => (by decide : ¬ (2 : ℕ) < 2) h,?_,?_⟩
  · rintro x ⟨n,h,hn,hp⟩
    change n < 2 at h
    change ¬ n+1 < 2 at hn
    have : n = 1 := by omega
    subst n
    exact hp trivial
  · intro e
    have h : duplicate 0 () := show 0 < 2 by decide
    rw [e] at h
    exact h

#print axioms normal_form_iff
#print axioms canonical_least
#print axioms depthCode_le_iff
#print axioms neg_gap
#print axioms alternating_hits
#print axioms double_blocker
#print axioms cheapest_exists

end AlternationDepth
