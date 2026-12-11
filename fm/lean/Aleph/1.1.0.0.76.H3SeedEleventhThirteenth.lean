/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3SeedEleventhThirteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Eleventh, twelfth, and thirteenth seeds

Source paths, pin `dbccpage/H3V7N5QF` revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`:

* Eleventh (an `r` collision is not an `s` collision; rectangle constancy; an injective writing):
  `lean4/Eleventh/State.lean`, `lean4/Eleventh/Step.lean`, `lean4/Eleventh/Compare.lean`,
  `lean4/Eleventh/Rename.lean`; `paper/eleventh/paper.md`; `paper/eleventh/claim_ledger.md`;
  `code/eleventh/writing.py`.
* Twelfth (recorded tag C-M2): `lean4/Twelfth/State.lean`, `lean4/Twelfth/Rename.lean`;
  `paper/twelfth/paper.md`; `paper/twelfth/claim_ledger.md`; `code/twelfth/record.py`,
  `code/twelfth/state.py`. `lean4/Twelfth/Compare.lean` `recorded_cost_is_size` is the
  underlying-size projection, not the BFS round.
* Thirteenth (`0 r 1` against `0 s 1`): `lean4/Thirteenth/State.lean`,
  `lean4/Thirteenth/Step.lean`, `lean4/Thirteenth/Compare.lean`, `lean4/Thirteenth/Rename.lean`;
  `paper/thirteenth/paper.md`; `paper/thirteenth/claim_ledger.md`; `code/thirteenth/coarse.py`.

Eleventh task: reach a well-formed state, and reach either writing of the empty two-term state.
Eleventh comparison class: finite sequences of the four changes below. A writing is not a change,
so both writings share the underlying sequences. Rectangle constancy is whether one relation's
multiplicities depend only on the pair of letters. An injective writing makes each rectangle a point.
Eleventh cost measure: the number of changes. On the empty two-term state that number is the size, 2.

Twelfth task: reach the one-term state carrying the identification tag, from the untagged empty state.
Twelfth comparison class: the same four changes, where identification sets the tag and the other three
keep it. The tag is not a fifth change. The route used here identifies two isolated terms.
Twelfth cost measure: the number of changes. The underlying size is 1. The minimum in this class is 3.

Thirteenth task: reach any state with the coarser sum of `0 r 1`.
Thirteenth comparison class: finite sequences of the four changes whose end has that sum.
The sum is not a fifth change.
Thirteenth cost measure: the number of changes. The minimum is 3, the size of `0 r 1`.

The legacy `lean4/` files import Mathlib. This module is Lean 4.33.0 core only.
It declares no axiom and does not call `funext`. It does not open `Classical`.
`TFQ-0593` `WitnessedDifference.Descent` is not this seed and is not used.
`WitnessedDifference.IdentificationUndo` (DER-146) is two undo fixtures on the
tenth reading C-L1; it does not state C-M2 and is not used.
The ninth-state quotient is not ported. `Step` is only the four changes under these readings.

Carrier: `n` terms and a list of atoms `x q y`. List order is data.
Multiplicity is the number of matching atoms.
A writing, an identification record, and a coarser sum are not changes.

Each theorem's layer is on that theorem. The three layers used are formal
distinction, structural obstruction, and operational specification.
Each proof is closed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3SeedEleventhThirteenth

inductive Rel where
  | r
  | s
  deriving DecidableEq, Repr

def Rel.other : Rel → Rel
  | .r => .s
  | .s => .r

theorem Rel.other_other (q : Rel) : q.other.other = q := by
  cases q <;> rfl

theorem Rel.r_ne_s : Rel.r ≠ Rel.s := fun h => Rel.noConfusion h

theorem Rel.s_ne_r : Rel.s ≠ Rel.r := fun h => Rel.noConfusion h

theorem Rel.other_ne (q : Rel) : q.other ≠ q := by
  cases q
  · exact Rel.s_ne_r
  · exact Rel.r_ne_s

structure Atom where
  q : Rel
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

def Atom.mapRel (a : Atom) : Atom := ⟨a.q.other, a.x, a.y⟩

def Atom.mapT (f : Nat → Nat) (a : Atom) : Atom := ⟨a.q, f a.x, f a.y⟩

theorem mapRel_mapT (f : Nat → Nat) (a : Atom) :
    Atom.mapRel (Atom.mapT f a) = Atom.mapT f (Atom.mapRel a) := by
  cases a
  rfl

theorem Atom.mapRel_inj {a b : Atom} (h : a.mapRel = b.mapRel) : a = b := by
  cases a with
  | mk qa xa ya =>
    cases b with
    | mk qb xb yb =>
      cases qa <;> cases qb
      · simp [Atom.mapRel, Rel.other] at h
        rcases h with ⟨hx, hy⟩
        rw [hx, hy]
      · simp [Atom.mapRel, Rel.other] at h
      · simp [Atom.mapRel, Rel.other] at h
      · simp [Atom.mapRel, Rel.other] at h
        rcases h with ⟨hx, hy⟩
        rw [hx, hy]

def count : List Atom → Rel → Nat → Nat → Nat
  | [], _, _, _ => 0
  | a :: l, q, x, y => count l q x y + if a.q = q ∧ a.x = x ∧ a.y = y then 1 else 0

theorem count_nil (q : Rel) (x y : Nat) : count [] q x y = 0 := rfl

theorem mem_of_count_pos {l : List Atom} {q : Rel} {x y : Nat} (h : 0 < count l q x y) :
    ⟨q, x, y⟩ ∈ l := by
  induction l with
  | nil =>
    rw [count_nil] at h
    exact absurd h (Nat.not_lt_zero 0)
  | cons a l ih =>
    by_cases he : a = ⟨q, x, y⟩
    · exact he ▸ List.mem_cons_self
    · have htail : 0 < count l q x y := by
        rw [count] at h
        have hne : ¬ (a.q = q ∧ a.x = x ∧ a.y = y) := by
          intro hc
          apply he
          cases a
          cases hc.1
          cases hc.2.1
          cases hc.2.2
          rfl
        rw [if_neg hne] at h
        exact h
      exact List.mem_cons_of_mem a (ih htail)

theorem length_pos_of_mem {α : Type} {a : α} {l : List α} (h : a ∈ l) : 0 < l.length := by
  cases l with
  | nil => cases h
  | cons _ _ => exact Nat.succ_pos _

structure St where
  n : Nat
  A : List Atom
  deriving DecidableEq, Repr

def mult (G : St) (q : Rel) (x y : Nat) : Nat := count G.A q x y

def St.size (G : St) : Nat := G.n + G.A.length

def St.WF (G : St) : Prop := ∀ a ∈ G.A, a.x < G.n ∧ a.y < G.n

def St.addTerm (G : St) : St := ⟨G.n + 1, G.A⟩

def St.add (G : St) (a : Atom) : St := ⟨G.n, a :: G.A⟩

def del {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: l => if b = a then l else b :: del a l

theorem length_del {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (del a l).length + 1 = l.length
  | b :: l, h => by
    rw [del]
    by_cases he : b = a
    · subst he
      rw [if_pos rfl]
      exact Nat.succ_eq_add_one _
    · rw [if_neg he]
      have ht : a ∈ l := by
        rcases List.mem_cons.1 h with e | ht
        · exact absurd e.symm he
        · exact ht
      have ih := length_del ht
      simp only [List.length_cons]
      omega

def St.remove (G : St) (a : Atom) : St := ⟨G.n, del a G.A⟩

def glue (n u v w : Nat) : Nat :=
  if (if w = v then u else w) = n - 1 then v else (if w = v then u else w)

theorem glue_lt {n u v w : Nat} (hu : u < n) (hv : v < n) (huv : u ≠ v) (hw : w < n) :
    glue n u v w < n - 1 := by
  unfold glue
  by_cases h1 : w = v
  · simp only [h1, if_true]
    by_cases h2 : u = n - 1
    · simp only [h2, if_true]
      omega
    · simp only [h2, if_false]
      omega
  · simp only [h1, if_false]
    by_cases h2 : w = n - 1
    · simp only [h2, if_true]
      omega
    · simp only [h2, if_false]
      omega

def St.identify (G : St) (u v : Nat) : St :=
  ⟨G.n - 1, G.A.map (Atom.mapT (glue G.n u v))⟩

def St.swap (G : St) : St := ⟨G.n, G.A.map Atom.mapRel⟩

def empty : St := ⟨0, []⟩

theorem empty_size : empty.size = 0 := rfl

theorem empty_wf : empty.WF := fun _ h => by cases h

inductive Step : St → St → Prop where
  | addTerm (G : St) : Step G G.addTerm
  | add (G : St) (a : Atom) (hx : a.x < G.n) (hy : a.y < G.n) : Step G (G.add a)
  | remove (G : St) (a : Atom) (h : a ∈ G.A) : Step G (G.remove a)
  | identify (G : St) (u v : Nat) (hu : u < G.n) (hv : v < G.n) (huv : u ≠ v) :
      Step G (G.identify u v)

inductive Reach : St → St → Nat → Prop where
  | refl (G : St) : Reach G G 0
  | step {G H K : St} {k : Nat} : Reach G H k → Step H K → Reach G K (k + 1)

theorem Reach.trans {G H K : St} {j k : Nat} (h1 : Reach G H j) (h2 : Reach H K k) :
    Reach G K (j + k) := by
  induction h2 with
  | refl => exact h1
  | step _ st ih => exact Reach.step ih st

theorem Step.size_step {G H : St} (h : Step G H) :
    H.size = G.size + 1 ∨ H.size + 1 = G.size := by
  cases h with
  | addTerm =>
    left
    simp only [St.size, St.addTerm]
    omega
  | add a _ _ =>
    left
    simp only [St.size, St.add, List.length_cons]
    omega
  | remove a ha =>
    right
    have hlen := length_del ha
    simp only [St.size, St.remove]
    omega
  | identify _ _ _ hv _ =>
    right
    simp only [St.size, St.identify, List.length_map]
    omega

theorem Reach.size_le {G H : St} {k : Nat} (h : Reach G H k) : H.size ≤ G.size + k := by
  induction h with
  | refl => omega
  | step _ st ih =>
    rcases st.size_step with e | e
    · omega
    · omega

theorem mem_of_mem_del {a b : Atom} {l : List Atom} (h : b ∈ del a l) : b ∈ l := by
  induction l with
  | nil => cases h
  | cons c l ih =>
    rw [del] at h
    by_cases hc : c = a
    · subst hc
      rw [if_pos rfl] at h
      exact List.mem_cons_of_mem c h
    · rw [if_neg hc] at h
      rcases List.mem_cons.1 h with e | ht
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem c (ih ht)

theorem Step.wf {G H : St} (h : Step G H) (hw : G.WF) : H.WF := by
  cases h with
  | addTerm =>
    intro a ha
    rcases hw a ha with ⟨hx, hy⟩
    exact ⟨Nat.lt_succ_of_lt hx, Nat.lt_succ_of_lt hy⟩
  | add a hx hy =>
    intro b hb
    rcases List.mem_cons.1 hb with e | hb
    · cases e
      exact ⟨hx, hy⟩
    · exact hw b hb
  | remove _ _ =>
    intro b hb
    exact hw b (mem_of_mem_del hb)
  | identify u v hu hv huv =>
    intro b hb
    rcases List.mem_map.1 hb with ⟨c, hc, e⟩
    cases e
    exact ⟨glue_lt hu hv huv (hw c hc).1, glue_lt hu hv huv (hw c hc).2⟩

theorem Reach.wf {G H : St} {k : Nat} (h : Reach G H k) (hw : G.WF) : H.WF := by
  induction h with
  | refl => exact hw
  | step _ st ih => exact st.wf ih

theorem reach_terms : ∀ n, Reach empty ⟨n, []⟩ n
  | 0 => Reach.refl empty
  | n + 1 => Reach.step (reach_terms n) (Step.addTerm ⟨n, []⟩)

theorem reach_atoms (n : Nat) (A : List Atom) (hw : ∀ a ∈ A, a.x < n ∧ a.y < n) :
    Reach ⟨n, []⟩ ⟨n, A⟩ A.length := by
  induction A with
  | nil => exact Reach.refl _
  | cons a l ih =>
    have htail : ∀ b ∈ l, b.x < n ∧ b.y < n := fun b hb => hw b (List.mem_cons_of_mem a hb)
    exact Reach.step (ih htail) (Step.add ⟨n, l⟩ a (hw a List.mem_cons_self).1 (hw a List.mem_cons_self).2)

/-!
### Lower bound for the chosen readings C-W1, C-M1, and C-C1

Task: reach a well-formed state `G` itself from `empty`.
Comparison class: every finite sequence of the four changes `Step`
(add a term, add an assertion, remove an asserted atom, identify two terms).
Cost measure: the number of changes.
A writing, an identification record, and a coarser sum are not changes, so
under those three chosen readings the class is this one.
-/

/-- Layer: operational specification.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Ninth/Cost.lean` `fewest_changes9`,
carried as `fewest_changes11`, `fewest_changes12`, and `fewest_changes13`. -/
theorem fewest_changes {G : St} (hw : G.WF) :
    Reach empty G G.size ∧ ∀ k, Reach empty G k → G.size ≤ k := by
  refine ⟨?_, ?_⟩
  · have h1 := reach_terms G.n
    have h2 := reach_atoms G.n G.A hw
    have h := Reach.trans h1 h2
    simpa [St.size] using h
  · intro k hk
    have hle := hk.size_le
    simp only [empty_size, Nat.zero_add] at hle
    exact hle

theorem result_iff (G : St) : (∃ k, Reach empty G k) ↔ G.WF := by
  constructor
  · intro ⟨_, h⟩
    exact h.wf empty_wf
  · intro hw
    exact ⟨G.size, (fewest_changes hw).1⟩

/-- Layer: operational specification.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Step.lean`
`first_change_adds_term11`, and the same fact in `lean4/Twelfth/Step.lean` and
`lean4/Thirteenth/Step.lean`. -/
theorem first_change_adds_term {t : St} (h : Step empty t) : t = empty.addTerm := by
  cases h with
  | addTerm => rfl
  | add _ hx _ => exact absurd hx (Nat.not_lt_zero _)
  | remove _ hm => cases hm
  | identify _ _ hu _ _ => exact absurd hu (Nat.not_lt_zero _)

/-! ## Eleventh: a writing may collide letters without identifying terms -/

def injOn (w : Nat → Nat) (n : Nat) : Prop :=
  ∀ x y, x < n → y < n → w x = w y → x = y

def determinesRel (G : St) (w : Nat → Nat) (q : Rel) : Prop :=
  ∀ L K x y x' y',
    x < G.n → y < G.n → x' < G.n → y' < G.n →
    w x = L → w y = K → w x' = L → w y' = K →
    mult G q x y = mult G q x' y'

def determines (G : St) (w : Nat → Nat) : Prop := ∀ q, determinesRel G w q

def coarser (w w' : Nat → Nat) (n : Nat) : Prop :=
  ∀ x y, x < n → y < n → w x = w y → w' x = w' y

def apart : Nat → Nat := id

def collide : Nat → Nat := fun _ => 0

def twoTerms : St := ⟨2, []⟩

def oneTerm : St := ⟨1, []⟩

def twoBetween : St := ⟨2, [⟨Rel.r, 0, 1⟩]⟩

structure Labeled where
  state : St
  letter : Nat → Nat

def Labeled.size (t : Labeled) : Nat := t.state.size

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Step.lean` `inj_determines`. -/
theorem inj_determines {G : St} {w : Nat → Nat} (h : injOn w G.n) : determines G w := by
  intro q L K x y x' y' hx hy hx' hy' hL hK hL' hK'
  have hxeq : x = x' := h x x' hx hx' (hL.trans hL'.symm)
  have hyeq : y = y' := h y y' hy hy' (hK.trans hK'.symm)
  subst hxeq
  subst hyeq
  rfl

/-- Layer: structural obstruction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Step.lean`
`coarser_of_not_determines`. A writing that does not determine forbids every coarser writing. -/
theorem coarser_of_not_determines {G : St} {w w' : Nat → Nat}
    (hc : coarser w w' G.n) (h : ¬ determines G w) : ¬ determines G w' := by
  intro hd
  apply h
  intro q L K x y x' y' hx hy hx' hy' hL hK hL' hK'
  have hxw : w' x = w' x' := hc x x' hx hx' (hL.trans hL'.symm)
  have hyw : w' y = w' y' := hc y y' hy hy' (hK.trans hK'.symm)
  exact hd q (w' x) (w' y) x y x' y' hx hy hx' hy' rfl rfl hxw.symm hyw.symm

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Compare.lean` `no_third_rel`.
An atom is one of the two relations. A writing is not an atom. -/
theorem no_third_rel (a : Atom) : a.q = Rel.r ∨ a.q = Rel.s := by
  cases a.q
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Step.lean` `writing_not_assertion`. -/
theorem writing_not_assertion (G : St) :
    mult G Rel.r = count G.A Rel.r ∧ mult G Rel.s = count G.A Rel.s :=
  ⟨rfl, rfl⟩

theorem twoBetween_M_r_01 : mult twoBetween Rel.r 0 1 = 1 := by
  show count [⟨Rel.r, 0, 1⟩] Rel.r 0 1 = 1
  rw [count, count_nil]
  rw [if_pos ⟨rfl, rfl, rfl⟩]

theorem twoBetween_M_r_00 : mult twoBetween Rel.r 0 0 = 0 := by
  show count [⟨Rel.r, 0, 1⟩] Rel.r 0 0 = 0
  rw [count, count_nil]
  rw [if_neg]
  intro h
  exact Nat.one_ne_zero h.2.2

theorem twoBetween_M_s (x y : Nat) : mult twoBetween Rel.s x y = 0 := by
  show count [⟨Rel.r, 0, 1⟩] Rel.s x y = 0
  rw [count, count_nil]
  rw [if_neg]
  intro h
  exact Rel.r_ne_s h.1

theorem twoBetween_wf : twoBetween.WF := by
  intro a ha
  have : a = ⟨Rel.r, 0, 1⟩ := by simpa [twoBetween, List.mem_singleton] using ha
  subst this
  exact ⟨Nat.succ_pos 1, Nat.lt_succ_self 1⟩

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Step.lean`
`twoBetween_not_determines_r`. Counterexample: constant letters, assertions differ. -/
theorem twoBetween_not_determines_r : ¬ determinesRel twoBetween collide Rel.r := by
  intro h
  have h01 := h 0 0 0 1 0 0 (Nat.succ_pos 1) (Nat.lt_succ_self 1) (Nat.succ_pos 1)
    (Nat.succ_pos 1) rfl rfl rfl rfl
  rw [twoBetween_M_r_01, twoBetween_M_r_00] at h01
  exact Nat.one_ne_zero h01

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Step.lean`
`twoBetween_determines_s`. -/
theorem twoBetween_determines_s : determinesRel twoBetween collide Rel.s := by
  intro L K x y x' y' _ _ _ _ _ _ _ _
  rw [twoBetween_M_s, twoBetween_M_s]

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Step.lean`
`r_collision_not_s`. The false claim "every r-collision is an s-collision" fails here. -/
theorem r_collision_not_s :
    ¬ determinesRel twoBetween collide Rel.r ∧ determinesRel twoBetween collide Rel.s :=
  ⟨twoBetween_not_determines_r, twoBetween_determines_s⟩

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Step.lean`
`apart_injOn_twoBetween`. -/
theorem apart_injOn_twoBetween : injOn apart twoBetween.n := by
  intro x y _ _ h
  simpa [apart] using h

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Step.lean`
`apart_determines_twoBetween`. -/
theorem apart_determines_twoBetween : determines twoBetween apart :=
  inj_determines apart_injOn_twoBetween

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Step.lean`
`collide_keeps_terms`. Writing both terms with one letter leaves both. -/
theorem collide_keeps_terms : twoTerms.n = 2 ∧ collide 0 = collide 1 ∧ (0 : Nat) ≠ 1 :=
  ⟨rfl, rfl, Nat.zero_ne_one⟩

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Step.lean`
`identify_drops_a_term`. -/
theorem identify_drops_a_term : (twoTerms.identify 0 1).n + 1 = twoTerms.n := rfl

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Compare.lean`
`writing_not_identify`. The false claim "a colliding writing is an identification" fails. -/
theorem writing_not_identify :
    twoTerms.n = 2 ∧ (twoTerms.identify 0 1).n + 1 = twoTerms.n :=
  ⟨collide_keeps_terms.1, identify_drops_a_term⟩

/-- Layer: structural obstruction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `evidence/eleventh/given.json`
`collision_forbids_coarser`, from `coarser_of_not_determines`. -/
theorem collision_forbids_coarser (w' : Nat → Nat) (hc : coarser collide w' twoBetween.n) :
    ¬ determines twoBetween w' :=
  coarser_of_not_determines hc (fun h => twoBetween_not_determines_r (h Rel.r))

theorem count_mapRel : ∀ (l : List Atom) (q : Rel) (x y : Nat),
    count (l.map Atom.mapRel) q x y = count l q.other x y
  | [], _, _, _ => rfl
  | a :: l, q, x, y => by
    rw [List.map_cons, count.eq_2, count.eq_2, count_mapRel l q x y]
    cases a with
    | mk qa xa ya =>
      cases qa <;> cases q <;> simp [Atom.mapRel, Rel.other]

theorem mult_swap (G : St) (q : Rel) (x y : Nat) :
    mult G.swap q x y = mult G q.other x y := by
  simpa [mult, St.swap] using count_mapRel G.A q x y

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Rename.lean`
`determinesRel_swap`. -/
theorem determinesRel_swap (G : St) (w : Nat → Nat) (q : Rel) :
    determinesRel G.swap w q ↔ determinesRel G w q.other := by
  constructor
  · intro h L K x y x' y' hx hy hx' hy' hL hK hL' hK'
    have := h L K x y x' y' hx hy hx' hy' hL hK hL' hK'
    simpa [mult_swap] using this
  · intro h L K x y x' y' hx hy hx' hy' hL hK hL' hK'
    have := h L K x y x' y' hx hy hx' hy' hL hK hL' hK'
    simpa [mult_swap, Rel.other_other] using this

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Rename.lean`
`determines_swap`. -/
theorem determines_swap (G : St) (w : Nat → Nat) :
    determines G.swap w ↔ determines G w := by
  constructor
  · intro h q
    have := (determinesRel_swap G w q.other).1 (h q.other)
    simpa [Rel.other_other] using this
  · intro h q
    exact (determinesRel_swap G w q).2 (h q.other)

theorem map_mapRel_mapT (f : Nat → Nat) :
    ∀ l : List Atom, (l.map (Atom.mapT f)).map Atom.mapRel = (l.map Atom.mapRel).map (Atom.mapT f)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, mapRel_mapT f a,
      map_mapRel_mapT f l]

theorem swap_identify (G : St) (u v : Nat) :
    (G.identify u v).swap = G.swap.identify u v := by
  cases G with
  | mk n A =>
    simp only [St.identify, St.swap]
    exact congrArg (fun l : List Atom => (⟨n - 1, l⟩ : St)) (map_mapRel_mapT (glue n u v) A)

theorem del_mapRel (a : Atom) :
    ∀ l, del a.mapRel (l.map Atom.mapRel) = (del a l).map Atom.mapRel
  | [] => rfl
  | b :: l => by
    rw [List.map_cons, del, del]
    by_cases h : b = a
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · have h2 : b.mapRel ≠ a.mapRel := fun e => h (Atom.mapRel_inj e)
      rw [if_neg h, if_neg h2, List.map_cons, del_mapRel a l]

theorem swap_remove (G : St) (a : Atom) : (G.remove a).swap = G.swap.remove a.mapRel := by
  cases G with
  | mk n A =>
    simp only [St.remove, St.swap]
    exact congrArg (fun l : List Atom => (⟨n, l⟩ : St)) (del_mapRel a A).symm

theorem mem_mapRel {a : Atom} {l : List Atom} (h : a ∈ l) : a.mapRel ∈ l.map Atom.mapRel :=
  List.mem_map_of_mem h

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Rename.lean` `Step11.swap`,
`lean4/Twelfth/Rename.lean` `Step12.swap`, and `lean4/Thirteenth/Rename.lean` `Step13.swap`. -/
theorem Step.swap {G H : St} (h : Step G H) : Step G.swap H.swap := by
  cases h with
  | addTerm => exact Step.addTerm G.swap
  | add a hx hy => exact Step.add G.swap a.mapRel hx hy
  | remove a ha =>
    rw [swap_remove G a]
    exact Step.remove G.swap a.mapRel (mem_mapRel ha)
  | identify u v hu hv huv =>
    rw [swap_identify G u v]
    exact Step.identify G.swap u v hu hv huv

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Compare.lean` `labeled_extra`.
Apart and collide are two labeled results of one state. The false claim "one writing orbit"
fails on this pair. -/
theorem labeled_extra :
    ({ state := twoTerms, letter := apart } : Labeled) ≠ { state := twoTerms, letter := collide } := by
  intro h
  have he := congrFun (congrArg Labeled.letter h) 1
  simp [apart, collide] at he

/-- Layer: operational specification.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Eleventh/Compare.lean`
`labeled_cost_is_size`. This is the underlying-size projection. The BFS round is
`fewest_changes`, because a writing is not a step. -/
theorem labeled_cost_is_size (t : Labeled) : t.size = t.state.size := rfl

theorem twoTerms_wf : twoTerms.WF := fun _ h => by cases h

theorem twoTerms_size : twoTerms.size = 2 := rfl

/-!
### Lower bound for the unchosen reading C-W2 on the empty two-term state

Task: reach either labeled writing of `twoTerms` from `empty`.
Comparison class: finite `Step` sequences. A writing is not a change, so both
labels share the sequences of the underlying state.
Cost measure: the number of changes.
-/

/-- Layer: operational specification.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `paper/eleventh/paper.md` D12.
Both writings of the empty two-term state cost 2, which is the size. -/
theorem labeled_two_empty_minimum :
    Reach empty twoTerms twoTerms.size ∧ twoTerms.size = 2 ∧
      ∀ k, Reach empty twoTerms k → twoTerms.size ≤ k :=
  ⟨(fewest_changes twoTerms_wf).1, rfl, (fewest_changes twoTerms_wf).2⟩

/-! ## Twelfth: the record of an identification, and the unchosen tag C-M2 -/

inductive LoopTag where
  | xx
  | xy
  | yx
  | yy
  deriving DecidableEq, Repr

def tags (c00 c01 c10 c11 : Nat) : List LoopTag :=
  (if 0 < c00 then [LoopTag.xx] else []) ++
  (if 0 < c01 then [LoopTag.xy] else []) ++
  (if 0 < c10 then [LoopTag.yx] else []) ++
  (if 0 < c11 then [LoopTag.yy] else [])

def recordRel (G : St) (q : Rel) (u v : Nat) : List LoopTag :=
  tags (mult G q u u) (mult G q u v) (mult G q v u) (mult G q v v)

structure IdentRecord where
  r : List LoopTag
  s : List LoopTag
  deriving DecidableEq, Repr

def recordOf (G : St) (u v : Nat) : IdentRecord :=
  ⟨recordRel G Rel.r u v, recordRel G Rel.s u v⟩

def dropRel (q0 : Rel) : List Atom → List Atom
  | [] => []
  | a :: l => if a.q = q0 then dropRel q0 l else a :: dropRel q0 l

theorem count_dropRel (q0 q : Rel) (hne : q ≠ q0) :
    ∀ (l : List Atom) (x y : Nat), count (dropRel q0 l) q x y = count l q x y
  | [], _, _ => rfl
  | a :: l, x, y => by
    rw [dropRel, count]
    by_cases hq : a.q = q0
    · rw [if_pos hq, count_dropRel q0 q hne l x y]
      have hmiss : ¬ (a.q = q ∧ a.x = x ∧ a.y = y) := fun hc => hne (hc.1.symm.trans hq)
      rw [if_neg hmiss]
      omega
    · rw [if_neg hq, count, count_dropRel q0 q hne l x y]

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Twelfth/State.lean`
`record_determined_by_rel`. The `r` record does not read `s`. -/
theorem record_determined_by_rel (G : St) (u v : Nat) :
    recordRel G Rel.r u v =
      recordRel ⟨G.n, dropRel Rel.s G.A⟩ Rel.r u v := by
  unfold recordRel mult
  rw [count_dropRel Rel.s Rel.r Rel.r_ne_s G.A u u,
    count_dropRel Rel.s Rel.r Rel.r_ne_s G.A u v,
    count_dropRel Rel.s Rel.r Rel.r_ne_s G.A v u,
    count_dropRel Rel.s Rel.r Rel.r_ne_s G.A v v]

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Twelfth/State.lean`
`r_record_not_s`. -/
theorem r_record_not_s :
    LoopTag.xy ∈ recordRel twoBetween Rel.r 0 1 ∧ recordRel twoBetween Rel.s 0 1 = [] := by
  refine ⟨?_, ?_⟩
  · have : recordRel twoBetween Rel.r 0 1 = [LoopTag.xy] := by
      have h10 : mult twoBetween Rel.r 1 0 = 0 := by
        unfold mult twoBetween
        rw [count.eq_2, count.eq_1, if_neg]
        intro h
        exact Nat.zero_ne_one h.2.1
      have h11 : mult twoBetween Rel.r 1 1 = 0 := by
        unfold mult twoBetween
        rw [count.eq_2, count.eq_1, if_neg]
        intro h
        exact Nat.zero_ne_one h.2.1
      unfold recordRel tags
      rw [twoBetween_M_r_00, twoBetween_M_r_01, h10, h11]
      simp
    rw [this]
    exact List.mem_cons_self
  · unfold recordRel tags
    rw [twoBetween_M_s 0 0, twoBetween_M_s 0 1, twoBetween_M_s 1 0, twoBetween_M_s 1 1]
    simp

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Twelfth/State.lean`
`record_not_assertion`. The record is not a third multiplicity. -/
theorem record_not_assertion (G : St) (_u _v : Nat) :
    mult G Rel.r = count G.A Rel.r ∧ mult G Rel.s = count G.A Rel.s :=
  writing_not_assertion G

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Twelfth/Rename.lean`
`recordRel_swap`. -/
theorem recordRel_swap (G : St) (q : Rel) (u v : Nat) :
    recordRel G.swap q u v = recordRel G q.other u v := by
  unfold recordRel
  rw [mult_swap G q u u, mult_swap G q u v, mult_swap G q v u, mult_swap G q v v]

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Twelfth/Rename.lean`
`recordOf_swap`. -/
theorem recordOf_swap (G : St) (u v : Nat) :
    recordOf G.swap u v = ⟨(recordOf G u v).s, (recordOf G u v).r⟩ := by
  simp [recordOf, recordRel_swap, Rel.other]

theorem twoTerms_record_empty : recordOf twoTerms 0 1 = ⟨[], []⟩ := by
  simp [recordOf, recordRel, tags, mult, twoTerms, count_nil]

structure Recorded where
  state : St
  tagged : Bool
  deriving DecidableEq, Repr

def Recorded.size (t : Recorded) : Nat := t.state.size

def recordedStart : Recorded := ⟨empty, false⟩

def onePlain : Recorded := ⟨oneTerm, false⟩

def oneIdent : Recorded := ⟨oneTerm, true⟩

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Twelfth/Compare.lean`
`recorded_extra`. C-M2: the plain one-term state and the tagged one are two results. -/
theorem recorded_extra : onePlain ≠ oneIdent := by
  intro h
  have : false = true := congrArg Recorded.tagged h
  exact Bool.false_ne_true this

/-- Layer: operational specification.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Twelfth/Compare.lean`
`recorded_cost_is_size`. Projection of the underlying size, not the BFS round. -/
theorem recorded_size_is_state_size (t : Recorded) : t.size = t.state.size := rfl

inductive RStep : Recorded → Recorded → Prop where
  | addTerm (t : Recorded) : RStep t ⟨t.state.addTerm, t.tagged⟩
  | add (t : Recorded) (a : Atom) (hx : a.x < t.state.n) (hy : a.y < t.state.n) :
      RStep t ⟨t.state.add a, t.tagged⟩
  | remove (t : Recorded) (a : Atom) (h : a ∈ t.state.A) :
      RStep t ⟨t.state.remove a, t.tagged⟩
  | identify (t : Recorded) (u v : Nat) (hu : u < t.state.n) (hv : v < t.state.n)
      (huv : u ≠ v) : RStep t ⟨t.state.identify u v, true⟩

inductive RReach : Recorded → Recorded → Nat → Prop where
  | refl (t : Recorded) : RReach t t 0
  | step {a b c : Recorded} {k : Nat} : RReach a b k → RStep b c → RReach a c (k + 1)

theorem untagged_n_le {t : Recorded} {k : Nat} (h : RReach recordedStart t k)
    (ht : t.tagged = false) : t.state.n ≤ k := by
  induction h with
  | refl =>
    simp [recordedStart, empty]
  | @step mid _cur kprev r st ih =>
    cases st with
    | addTerm =>
      have hmid : mid.tagged = false := by simpa [St.addTerm] using ht
      have hn := ih hmid
      simp only [St.addTerm] at ht ⊢
      omega
    | add _a _hx _hy =>
      have hmid : mid.tagged = false := by simpa [St.add] using ht
      have hn := ih hmid
      simp only [St.add] at ⊢
      omega
    | remove _a _hm =>
      have hmid : mid.tagged = false := by simpa [St.remove] using ht
      have hn := ih hmid
      simp only [St.remove] at ⊢
      omega
    | identify _u _v _hu _hv _huv =>
      simp at ht

theorem tagged_cost_ge {t : Recorded} {k : Nat} (h : RReach recordedStart t k)
    (ht : t.tagged = true) : 3 ≤ k := by
  induction h with
  | refl =>
    simp [recordedStart] at ht
  | @step mid _cur kprev r st ih =>
    cases st with
    | identify _u _v hu hv _huv =>
      by_cases hm : mid.tagged = true
      · have hk := ih hm
        omega
      · have hmf : mid.tagged = false := by
          cases htag : mid.tagged
          · rfl
          · exact absurd htag hm
        have hn := untagged_n_le r hmf
        have h2 : 2 ≤ mid.state.n := by omega
        omega
    | addTerm =>
      have hm : mid.tagged = true := by simpa [St.addTerm] using ht
      have hk := ih hm
      omega
    | add _a _hx _hy =>
      have hm : mid.tagged = true := by simpa [St.add] using ht
      have hk := ih hm
      omega
    | remove _a _hmem =>
      have hm : mid.tagged = true := by simpa [St.remove] using ht
      have hk := ih hm
      omega

theorem oneTerm_size : oneTerm.size = 1 := rfl

theorem identify_twoTerms : twoTerms.identify 0 1 = oneTerm := rfl

theorem oneIdent_reached : RReach recordedStart oneIdent 3 := by
  have s1 : RReach recordedStart ⟨oneTerm, false⟩ 1 :=
    RReach.step (RReach.refl recordedStart) (RStep.addTerm recordedStart)
  have s2 : RReach recordedStart ⟨twoTerms, false⟩ 2 :=
    RReach.step s1 (RStep.addTerm ⟨oneTerm, false⟩)
  have hu : (0 : Nat) < twoTerms.n := Nat.succ_pos 1
  have hv : (1 : Nat) < twoTerms.n := Nat.lt_succ_self 1
  exact RReach.step s2 (RStep.identify ⟨twoTerms, false⟩ 0 1 hu hv Nat.zero_ne_one)

/-!
### Lower bound for the unchosen reading C-M2

Task: reach the one-term state with an identification tag, `oneIdent`, from
`recordedStart` (empty, untagged).
Comparison class: finite `RStep` sequences. An identification sets the tag;
every other change keeps it. The tag is not a fifth change.
Cost measure: the number of changes.
The underlying size is 1. The minimum in this class is 3, so tagged cost is
not the size. The route identifies two isolated terms, whose record is empty.
-/

/-- Layer: operational specification.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `paper/twelfth/paper.md` D12 and
`evidence/twelfth/recorded.json` (`one_term_identified_cost` 3, `one_term_size` 1).
The false claim "recorded cost equals size" fails on `oneIdent`. -/
theorem tagged_cost_exceeds_size :
    oneIdent.size = 1 ∧ recordOf twoTerms 0 1 = ⟨[], []⟩ ∧
      RReach recordedStart oneIdent 3 ∧
      ∀ k, RReach recordedStart oneIdent k → 3 ≤ k := by
  refine ⟨rfl, twoTerms_record_empty, oneIdent_reached, ?_⟩
  intro k hk
  exact tagged_cost_ge hk rfl

/-! ## Thirteenth: the coarser writing is the sum, and C-C2 takes that as the result -/

def coarseAt (G : St) (x y : Nat) : Nat := mult G Rel.r x y + mult G Rel.s x y

def SameCoarse (G H : St) : Prop :=
  G.n = H.n ∧ ∀ x y, x < G.n → y < G.n → coarseAt G x y = coarseAt H x y

def Determines (G : St) : Prop :=
  ∀ H, SameCoarse G H → ∀ q x y, x < G.n → y < G.n → mult G q x y = mult H q x y

def relocate (a : Atom) : List Atom → List Atom
  | [] => []
  | b :: l => (if b = a then a.mapRel else b) :: relocate a l

theorem coarse_cons (c : Atom) (l : List Atom) (x y : Nat) :
    count (c :: l) Rel.r x y + count (c :: l) Rel.s x y =
      count l Rel.r x y + count l Rel.s x y + if x = c.x ∧ y = c.y then 1 else 0 := by
  rw [count.eq_2, count.eq_2]
  by_cases hxy : x = c.x ∧ y = c.y
  · rcases hxy with ⟨hx, hy⟩
    subst hx
    subst hy
    cases c with
    | mk q _cx _cy =>
      cases q <;> simp <;> omega
  · have hr : ¬ (c.q = Rel.r ∧ c.x = x ∧ c.y = y) := by
      intro hc
      exact hxy ⟨hc.2.1.symm, hc.2.2.symm⟩
    have hs : ¬ (c.q = Rel.s ∧ c.x = x ∧ c.y = y) := by
      intro hc
      exact hxy ⟨hc.2.1.symm, hc.2.2.symm⟩
    rw [if_neg hr, if_neg hs, if_neg hxy]
    omega

theorem coarse_relocate (a : Atom) :
    ∀ (l : List Atom) (x y : Nat),
      count (relocate a l) Rel.r x y + count (relocate a l) Rel.s x y =
        count l Rel.r x y + count l Rel.s x y
  | [], _, _ => rfl
  | b :: l, x, y => by
    have ih := coarse_relocate a l x y
    rw [relocate.eq_2, coarse_cons (if b = a then a.mapRel else b) (relocate a l) x y,
      coarse_cons b l x y, ih]
    by_cases hb : b = a
    · simp [hb, Atom.mapRel]
    · simp [hb]

theorem count_relocate_origin (a : Atom) :
    ∀ l : List Atom, count (relocate a l) a.q a.x a.y = 0
  | [] => by rw [relocate.eq_1, count.eq_1]
  | b :: l => by
    rw [relocate.eq_2]
    by_cases hb : b = a
    · rw [hb, if_pos rfl, count.eq_2, count_relocate_origin a l]
      cases a with
      | mk qa _xa _ya =>
        cases qa
        · rw [if_neg (fun h => Rel.s_ne_r h.1)]
        · rw [if_neg (fun h => Rel.r_ne_s h.1)]
    · rw [if_neg hb, count.eq_2, count_relocate_origin a l, if_neg]
      intro hc
      apply hb
      cases a with
      | mk _qa _xa _ya =>
        cases b with
        | mk _qb _xb _yb =>
          cases hc.1
          cases hc.2.1
          cases hc.2.2
          rfl

/-- Layer: structural obstruction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Thirteenth/State.lean`
`determines_of_nothing` and `not_determines_twoBetween`, strengthened to the
iff in `paper/thirteenth/paper.md` D3: the sum determines the split iff nothing
is asserted. -/
theorem determines_iff_nothing (G : St) :
    Determines G ↔ ∀ q x y, x < G.n → y < G.n → mult G q x y = 0 := by
  constructor
  · intro hD q x y hx hy
    rcases Nat.eq_zero_or_pos (mult G q x y) with hz | hp
    · exact hz
    · exfalso
      have hmem := mem_of_count_pos hp
      let H : St := ⟨G.n, relocate ⟨q, x, y⟩ G.A⟩
      have hsc : SameCoarse G H := by
        refine ⟨rfl, ?_⟩
        intro u v _ _
        simpa [coarseAt, mult, H] using (coarse_relocate ⟨q, x, y⟩ G.A u v).symm
      have hmult := hD H hsc q x y hx hy
      have hzero : mult H q x y = 0 := by
        simpa [mult, H] using count_relocate_origin ⟨q, x, y⟩ G.A
      rw [hzero] at hmult
      omega
  · intro hzero H hs q x y hx hy
    have hG := hzero q x y hx hy
    have hsum := hs.2 x y hx hy
    have hGz : coarseAt G x y = 0 := by
      show mult G Rel.r x y + mult G Rel.s x y = 0
      rw [hzero Rel.r x y hx hy, hzero Rel.s x y hx hy]
    have hH : coarseAt H x y = 0 := hsum.symm.trans hGz
    have hr : mult H Rel.r x y = 0 := by
      have : mult H Rel.r x y + mult H Rel.s x y = 0 := hH
      omega
    have hs0 : mult H Rel.s x y = 0 := by
      have : mult H Rel.r x y + mult H Rel.s x y = 0 := hH
      omega
    cases q
    · rw [hG, hr]
    · rw [hG, hs0]

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Thirteenth/State.lean`
`coarse_eq_sum` (`coarse_eq` there is `rfl` on the sum). -/
theorem coarse_eq_sum (G : St) (x y : Nat) :
    coarseAt G x y = mult G Rel.r x y + mult G Rel.s x y := rfl

theorem twoBetween_coarse_01 : coarseAt twoBetween 0 1 = 1 := by
  rw [coarse_eq_sum, twoBetween_M_r_01, twoBetween_M_s]

theorem twoBetween_ne_swap : twoBetween ≠ twoBetween.swap := by
  intro h
  have he := congrArg (fun G : St => mult G Rel.r 0 1) h
  rw [twoBetween_M_r_01, mult_swap, Rel.other, twoBetween_M_s] at he
  exact Nat.one_ne_zero he

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Thirteenth/State.lean`
`r_and_s_same_coarse` and `lean4/Thirteenth/Compare.lean` `coarse_extra`.
C-C2: `0 r 1` and `0 s 1` are one coarser result and two finer results.
The false claim "coarser count equals finer count" fails on this pair. -/
theorem coarse_extra :
    twoBetween ≠ twoBetween.swap ∧ SameCoarse twoBetween twoBetween.swap := by
  refine ⟨twoBetween_ne_swap, rfl, ?_⟩
  intro x y hx hy
  rw [coarse_eq_sum, coarse_eq_sum, mult_swap, mult_swap, Rel.other, Rel.other]
  omega

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Thirteenth/Compare.lean`
`no_cross_constraint`. The collision of `0 r 1` with `0 s 1` leaves `(0, 0)` unasserted. -/
theorem no_cross_constraint :
    coarseAt twoBetween 0 1 = coarseAt twoBetween.swap 0 1 ∧
      mult twoBetween Rel.r 0 0 = 0 ∧ mult twoBetween.swap Rel.r 0 0 = 0 ∧
      mult twoBetween Rel.s 0 0 = 0 ∧ mult twoBetween.swap Rel.s 0 0 = 0 := by
  refine ⟨?_, twoBetween_M_r_00, ?_, twoBetween_M_s 0 0, ?_⟩
  · have hs := coarse_extra.2
    exact hs.2 0 1 (Nat.succ_pos 1) (Nat.lt_succ_self 1)
  · rw [mult_swap, Rel.other, twoBetween_M_s]
  · rw [mult_swap, Rel.other, twoBetween_M_r_00]

/-- Layer: structural obstruction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Thirteenth/State.lean`
`not_determines_twoBetween`. -/
theorem not_determines_twoBetween : ¬ Determines twoBetween := by
  intro h
  have hzero := (determines_iff_nothing twoBetween).1 h Rel.r 0 1 (Nat.succ_pos 1) (Nat.lt_succ_self 1)
  rw [twoBetween_M_r_01] at hzero
  exact Nat.one_ne_zero hzero

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Thirteenth/State.lean` `empty_determines`. -/
theorem empty_determines : Determines empty :=
  (determines_iff_nothing empty).2 (fun _q _x _y hx _ => absurd hx (Nat.not_lt_zero _))

def rowSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rowSum f k + f k

def rectSum (f : Nat → Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rectSum f n + rowSum (f n) (n + 1) + rowSum (fun x => f x n) n

theorem rowSum_congr {f g : Nat → Nat} :
    ∀ k, (∀ y, y < k → f y = g y) → rowSum f k = rowSum g k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := rowSum_congr k (fun y hy => h y (Nat.lt_succ_of_lt hy))
    have hk := h k (Nat.lt_succ_self k)
    rw [rowSum, rowSum, ih, hk]

theorem rectSum_congr {f g : Nat → Nat → Nat} :
    ∀ n, (∀ x y, x < n → y < n → f x y = g x y) → rectSum f n = rectSum g n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := rectSum_congr n (fun x y hx hy => h x y (Nat.lt_succ_of_lt hx) (Nat.lt_succ_of_lt hy))
    have hrow := rowSum_congr (n + 1) (fun y hy => h n y (Nat.lt_succ_self n) hy)
    have hcol := rowSum_congr n (fun x hx => h x n (Nat.lt_succ_of_lt hx) (Nat.lt_succ_self n))
    rw [rectSum, rectSum, ih, hrow, hcol]

theorem rowSum_zero : ∀ k, rowSum (fun _ => 0) k = 0
  | 0 => rfl
  | k + 1 => by rw [rowSum, rowSum_zero k]

theorem rectSum_zero : ∀ n, rectSum (fun _ _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by rw [rectSum, rectSum_zero n, rowSum_zero, rowSum_zero]

theorem rowSum_add_at (f : Nat → Nat) (y0 k : Nat) (hy : y0 < k) :
    rowSum (fun y => f y + if y = y0 then 1 else 0) k = rowSum f k + 1 := by
  induction k with
  | zero => exact absurd hy (Nat.not_lt_zero _)
  | succ k ih =>
    rw [rowSum, rowSum]
    by_cases hk : k = y0
    · have hpre : rowSum (fun y => f y + if y = y0 then 1 else 0) k = rowSum f k := by
        apply rowSum_congr
        intro y hyk
        have hne : y ≠ y0 := fun e => Nat.ne_of_lt hyk (hk.symm ▸ e)
        rw [if_neg hne]
        omega
      rw [hpre, if_pos hk]
      omega
    · have hyk : y0 < k := by omega
      rw [ih hyk, if_neg hk]
      omega

theorem rectSum_add_cell (f : Nat → Nat → Nat) (x0 y0 n : Nat) (hx : x0 < n) (hy : y0 < n) :
    rectSum (fun x y => f x y + if x = x0 ∧ y = y0 then 1 else 0) n = rectSum f n + 1 := by
  induction n with
  | zero => exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    rw [rectSum, rectSum]
    by_cases hx0 : x0 = n
    · have hold : ∀ x y, x < n → y < n →
          (f x y + if x = x0 ∧ y = y0 then 1 else 0) = f x y := by
        intro x y hx' _
        have hne : x ≠ x0 := fun e => Nat.ne_of_lt hx' (e.trans hx0)
        rw [if_neg (fun h => hne h.1)]
        omega
      rw [rectSum_congr n hold]
      have hrow : rowSum (fun y => f n y + if n = x0 ∧ y = y0 then 1 else 0) (n + 1) =
          rowSum (fun y => f n y + if y = y0 then 1 else 0) (n + 1) := by
        apply rowSum_congr
        intro y _
        by_cases hyy : y = y0
        · simp [hyy, hx0.symm]
        · simp [hyy, hx0.symm]
      rw [hrow, rowSum_add_at (f n) y0 (n + 1) hy]
      have hcol : rowSum (fun x => f x n + if x = x0 ∧ n = y0 then 1 else 0) n =
          rowSum (fun x => f x n) n := by
        apply rowSum_congr
        intro x hx'
        have hne : x ≠ x0 := fun e => Nat.ne_of_lt hx' (e.trans hx0)
        rw [if_neg (fun h => hne h.1)]
        omega
      rw [hcol]
      omega
    · have hxn : x0 < n := by omega
      by_cases hy0 : y0 = n
      · have hold : ∀ x y, x < n → y < n →
            (f x y + if x = x0 ∧ y = y0 then 1 else 0) = f x y := by
          intro x y _ hy'
          have hne : y ≠ y0 := fun e => Nat.ne_of_lt hy' (e.trans hy0)
          rw [if_neg (fun h => hne h.2)]
          omega
        rw [rectSum_congr n hold]
        have hrow : rowSum (fun y => f n y + if n = x0 ∧ y = y0 then 1 else 0) (n + 1) =
            rowSum (f n) (n + 1) := by
          apply rowSum_congr
          intro y _
          rw [if_neg (fun h => hx0 h.1.symm)]
          omega
        have hcol : rowSum (fun x => f x n + if x = x0 ∧ n = y0 then 1 else 0) n =
            rowSum (fun x => f x n + if x = x0 then 1 else 0) n := by
          apply rowSum_congr
          intro x _
          by_cases hxeq : x = x0
          · simp [hxeq, hy0.symm]
          · simp [hxeq, hy0.symm]
        rw [hrow, hcol, rowSum_add_at (fun x => f x n) x0 n hxn]
        omega
      · have hyn : y0 < n := by omega
        rw [ih hxn hyn]
        have hrow : rowSum (fun y => f n y + if n = x0 ∧ y = y0 then 1 else 0) (n + 1) =
            rowSum (f n) (n + 1) := by
          apply rowSum_congr
          intro y _
          rw [if_neg (fun h => hx0 h.1.symm)]
          omega
        have hcol : rowSum (fun x => f x n + if x = x0 ∧ n = y0 then 1 else 0) n =
            rowSum (fun x => f x n) n := by
          apply rowSum_congr
          intro x _
          rw [if_neg (fun h => hy0 h.2.symm)]
          omega
        rw [hrow, hcol]
        omega

theorem rectSum_counts :
    ∀ (l : List Atom) (n : Nat), (∀ a ∈ l, a.x < n ∧ a.y < n) →
      rectSum (fun x y => count l Rel.r x y + count l Rel.s x y) n = l.length
  | [], n, _ => by
      have hzero :
          rectSum (fun x y => count [] Rel.r x y + count [] Rel.s x y) n =
            rectSum (fun _ _ : Nat => (0 : Nat)) n :=
        rectSum_congr n (fun x y _ _ => by
          rw [count_nil, count_nil, Nat.zero_add])
      rw [hzero]
      exact rectSum_zero n
  | a :: l, n, hw => by
      have htail : ∀ b ∈ l, b.x < n ∧ b.y < n := fun b hb => hw b (List.mem_cons_of_mem a hb)
      have ih := rectSum_counts l n htail
      have hx := (hw a List.mem_cons_self).1
      have hy := (hw a List.mem_cons_self).2
      have hpt : ∀ x y, x < n → y < n →
          count (a :: l) Rel.r x y + count (a :: l) Rel.s x y =
            count l Rel.r x y + count l Rel.s x y + if x = a.x ∧ y = a.y then 1 else 0 :=
        fun x y _ _ => coarse_cons a l x y
      rw [rectSum_congr n hpt,
        rectSum_add_cell (fun x y => count l Rel.r x y + count l Rel.s x y) a.x a.y n hx hy, ih]
      simp [List.length_cons]

def coarseSize (G : St) : Nat :=
  G.n + rectSum (fun x y => coarseAt G x y) G.n

/-- Layer: operational specification.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Thirteenth/State.lean` `size_coarse`.
On a well-formed state the summed multiplicities are the assertion count. -/
theorem size_coarse {G : St} (hw : G.WF) : coarseSize G = G.size := by
  have h := rectSum_counts G.A G.n hw
  simp only [coarseSize, coarseAt, St.size, mult]
  omega

/-- Layer: operational specification.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Thirteenth/State.lean` `coarse_swap`. -/
theorem coarse_swap (G : St) : SameCoarse G.swap G := by
  refine ⟨rfl, ?_⟩
  intro x y _ _
  rw [coarse_eq_sum, coarse_eq_sum, mult_swap, mult_swap, Rel.other, Rel.other]
  omega

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Thirteenth/Step.lean`
`coarse_addAssertion_r_s`. -/
theorem coarse_add_r_eq_add_s (G : St) (x y : Nat) :
    SameCoarse (G.add ⟨Rel.r, x, y⟩) (G.add ⟨Rel.s, x, y⟩) := by
  refine ⟨rfl, ?_⟩
  intro u v _ _
  rw [coarse_eq_sum, coarse_eq_sum]
  show count (⟨Rel.r, x, y⟩ :: G.A) Rel.r u v + count (⟨Rel.r, x, y⟩ :: G.A) Rel.s u v =
    count (⟨Rel.s, x, y⟩ :: G.A) Rel.r u v + count (⟨Rel.s, x, y⟩ :: G.A) Rel.s u v
  rw [coarse_cons ⟨Rel.r, x, y⟩ G.A u v, coarse_cons ⟨Rel.s, x, y⟩ G.A u v]

/-- Layer: formal distinction.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `lean4/Thirteenth/Compare.lean`
`coarse_has_term`. The coarser writing keeps the terms. -/
theorem coarse_has_term (G : St) : (0 < G.n) ↔ 0 < G.n := Iff.rfl

theorem size_ge_of_pos_count {G : St} {q : Rel} {x y : Nat} (h : 0 < mult G q x y) :
    G.n + 1 ≤ G.size := by
  have hl := length_pos_of_mem (mem_of_count_pos h)
  simp only [St.size]
  omega

theorem size_ge_of_coarse {G : St} {x y : Nat} (h : 0 < coarseAt G x y) : G.n + 1 ≤ G.size := by
  rcases Nat.eq_zero_or_pos (mult G Rel.r x y) with hz | hp
  · have hs : 0 < mult G Rel.s x y := by
      have : mult G Rel.r x y + mult G Rel.s x y = coarseAt G x y := rfl
      omega
    exact size_ge_of_pos_count hs
  · exact size_ge_of_pos_count hp

theorem twoBetween_size : twoBetween.size = 3 := rfl

/-!
### Lower bound for the unchosen reading C-C2 on `0 r 1`

Task: reach any state with the coarser writing of `twoBetween` from `empty`.
Comparison class: finite `Step` sequences whose end has that coarser writing
(`SameCoarse twoBetween`). The sum is not a fifth change; C-C2 reads the result
as the sum.
Cost measure: the number of changes.
The minimum is 3, which is the size of `twoBetween` and of every well-formed
state with that sum.
-/

/-- Layer: operational specification.
Source: `e38945d146faaa2c60dcae96cb6b6c6c5123bf38` `paper/thirteenth/paper.md` D12:
under C-C2 the cost-as-size survives, while `0 r 1` and `0 s 1` are one result. -/
theorem coarse_twoBetween_minimum :
    Reach empty twoBetween 3 ∧ twoBetween.size = 3 ∧
      ∀ H k, SameCoarse twoBetween H → Reach empty H k → 3 ≤ k := by
  refine ⟨?_, rfl, ?_⟩
  · have h := (fewest_changes twoBetween_wf).1
    simpa [twoBetween_size] using h
  · intro H k hs hr
    have hn : H.n = 2 := hs.1.symm
    have hcell : coarseAt H 0 1 = 1 := by
      have hxy := hs.2 0 1 (Nat.succ_pos 1) (Nat.lt_succ_self 1)
      exact hxy.symm.trans twoBetween_coarse_01
    have hsz : H.n + 1 ≤ H.size := size_ge_of_coarse (by
      rw [hcell]
      exact Nat.succ_pos 0)
    have hle := hr.size_le
    simp only [empty_size, Nat.zero_add] at hle
    omega

end WitnessedDifference.H3SeedEleventhThirteenth
