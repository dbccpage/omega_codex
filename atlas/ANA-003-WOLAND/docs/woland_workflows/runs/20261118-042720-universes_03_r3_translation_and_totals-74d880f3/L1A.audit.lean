namespace R3

universe u v w z k

def run {X : Type u} {A : Type v} (f : X → A → X)
    (l : List A) (x : X) : X :=
  l.foldl f x

theorem run_append {X : Type u} {A : Type v} (f : X → A → X)
    (l r : List A) (x : X) :
    run f (l ++ r) x = run f r (run f l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    change run f (l ++ r) (f x a) = run f r (run f l (f x a))
    exact ih (f x a)

structure Sim {S : Type u} {E : Type v} {X : Type w} {A : Type z}
    (g : S → E → S) (f : X → A → X) where
  enc : S → X
  tr : S → E → List A
  comm : ∀ s e, run f (tr s e) (enc s) = enc (g s e)

structure MonotoneHost {X : Type u} {A : Type v} (f : X → A → X)
    (K : Type w) where
  mu : X → Nat
  core : X → K
  mono : ∀ x a, mu x ≤ mu (f x a)
  keep : ∀ x a, mu (f x a) = mu x → core (f x a) = core x

section Translations
variable {S : Type u} {E : Type v} {X : Type w} {A : Type z}
variable {g : S → E → S} {f : X → A → X}

def Sim.trHist (m : Sim g f) (s : S) : List E → List A
  | [] => []
  | e :: l => m.tr s e ++ m.trHist (g s e) l

theorem run_trHist (m : Sim g f) (s : S) (l : List E) :
    run f (m.trHist s l) (m.enc s) = m.enc (run g l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    change run f (m.tr s e ++ m.trHist (g s e) l) (m.enc s) =
      m.enc (run g l (g s e))
    rw [run_append, m.comm, ih]

theorem endpoint_observations {P : Sort k} (m1 m2 : Sim g f)
    (he : m1.enc = m2.enc) (s : S) (l : List E) (nobs : X → P) :
    nobs (run f (m1.trHist s l) (m1.enc s)) =
    nobs (run f (m2.trHist s l) (m2.enc s)) := by
  simp only [run_trHist, he]

theorem translation_unique (m1 m2 : Sim g f) (he : m1.enc = m2.enc)
    (hi : ∀ s l1 l2, run f l1 (m1.enc s) = run f l2 (m1.enc s) → l1 = l2) :
    m1.tr = m2.tr := by
  funext s e
  apply hi s
  calc
    run f (m1.tr s e) (m1.enc s) = m1.enc (g s e) := m1.comm s e
    _ = m2.enc (g s e) := congrFun he _
    _ = run f (m2.tr s e) (m2.enc s) := (m2.comm s e).symm
    _ = run f (m2.tr s e) (m1.enc s) :=
      congrArg (run f (m2.tr s e)) (congrFun he s).symm
end Translations

inductive Point where
  | start | left | right | extra | finish | off | offA | offB
  deriving DecidableEq

inductive Event where
  | a | b | t

def branchStep : Point → Event → Point
  | .start, .a => .left
  | .start, .b => .right
  | .off, .a => .offA
  | .off, .b => .offB
  | .left, .t => .finish
  | .right, .t => .extra
  | .extra, .t => .finish
  | x, _ => x

def height : Point → Nat
  | .start | .off => 0
  | .left | .right | .offA | .offB => 1
  | .extra => 2
  | .finish => 3

def branchCore : Point → Nat
  | .start | .off => 0
  | .left => 1
  | .right => 2
  | .extra => 3
  | .finish => 4
  | .offA => 5
  | .offB => 6

def branchHost : MonotoneHost branchStep Nat where
  mu := height
  core := branchCore
  mono := by intro x e; cases x <;> cases e <;> decide
  keep := by intro x e; cases x <;> cases e <;> decide

def branchSource (_ : Bool) (_ : Unit) : Bool := true

def branchEnc : Bool → Point
  | false => .start
  | true => .finish

def branch1 : Sim branchSource branchStep where
  enc := branchEnc
  tr := fun s _ => if s then [] else [.a, .t]
  comm := by intro s e; cases s <;> rfl

def branch2 : Sim branchSource branchStep where
  enc := branchEnc
  tr := fun s _ => if s then [] else [.b, .t, .t]
  comm := by intro s e; cases s <;> rfl

theorem branch_selection :
    branch1.enc = branch2.enc ∧
    branch1.tr false () = [.a, .t] ∧
    branch2.tr false () = [.b, .t, .t] ∧
    branch1.tr false () ≠ branch2.tr false () ∧
    (branch1.tr false ()).length ≠ (branch2.tr false ()).length ∧
    branchHost.core (run branchStep [.a] (branch1.enc false)) ≠
      branchHost.core (run branchStep [.b] (branch2.enc false)) ∧
    branchHost.core Point.off = branchHost.core (branch1.enc false) ∧
    branchHost.core (run branchStep (branch1.tr false ()) Point.off) ≠
      branchHost.core (run branchStep (branch2.tr false ()) Point.off) ∧
    (∀ s, Point.off ≠ branch1.enc s) := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, rfl, by decide, ?_⟩
  intro s
  cases s <;> decide

def occStep {A : Type u} (x : List A) (a : A) : List A := x ++ [a]

def occHost (A : Type u) : MonotoneHost (@occStep A) (List A) where
  mu := List.length
  core := id
  mono := by
    intro x a
    simpa only [occStep, List.length_append, List.length_cons, List.length_nil]
      using Nat.le_succ x.length
  keep := by
    intro x a h
    have hh : x.length + 1 = x.length := by
      simpa only [occStep, List.length_append, List.length_cons, List.length_nil]
        using h
    omega

theorem occ_run {A : Type u} (x l : List A) :
    run occStep l x = x ++ l := by
  induction l generalizing x with
  | nil => simp [run]
  | cons a l ih =>
    change run occStep l (x ++ [a]) = x ++ (a :: l)
    simp only [ih, List.append_assoc, List.cons_append, List.nil_append]

theorem append_cancel {A : Type u} (x l1 l2 : List A)
    (h : x ++ l1 = x ++ l2) : l1 = l2 := by
  induction x with
  | nil => exact h
  | cons a x ih =>
    change a :: (x ++ l1) = a :: (x ++ l2) at h
    exact ih (List.cons.inj h).2

theorem occ_run_injective {A : Type u} (x l1 l2 : List A)
    (h : run occStep l1 x = run occStep l2 x) : l1 = l2 := by
  simp only [occ_run] at h
  exact append_cancel x l1 l2 h

theorem occ_unique {S : Type u} {E : Type v} {A : Type w}
    {g : S → E → S} (m1 m2 : Sim g (@occStep A)) (he : m1.enc = m2.enc) :
    m1.tr = m2.tr :=
  translation_unique m1 m2 he (fun s => occ_run_injective (m1.enc s))

def succStep (n : Nat) (_ : Unit) : Nat := n + 1

def occEnc (w : List Unit) : Nat → List Unit
  | 0 => []
  | n + 1 => occEnc w n ++ w

def occSim (w : List Unit) : Sim succStep (@occStep Unit) where
  enc := occEnc w
  tr := fun _ _ => w
  comm := by
    intro n e
    exact occ_run (occEnc w n) w

theorem occ_distinct_cores :
    (occHost Unit).core ((occSim [()]).enc 1) ≠
    (occHost Unit).core ((occSim [(), ()]).enc 1) := by
  decide

inductive Rel where
  | r | s
  deriving DecidableEq

structure Atom where
  q : Rel
  x : Nat
  y : Nat
  deriving DecidableEq

def Atom.mapT (f : Nat → Nat) (a : Atom) : Atom := ⟨a.q, f a.x, f a.y⟩

def del {A : Type u} [DecidableEq A] (a : A) : List A → List A
  | [] => []
  | b :: bs => if a = b then bs else b :: del a bs

abbrev Glue := Nat → Nat → Nat → Nat → Nat

def pairGlue (glue : Glue) (n u v : Nat) (p : Nat × Nat) : Nat × Nat :=
  (glue n u v p.1, glue n u v p.2)

structure St where
  n : Nat
  A : List Atom

def St.size (x : St) : Nat := x.n + x.A.length

structure RSt where
  st : St
  L : List (Nat × Nat)

def RSt.potential (x : RSt) : Nat := x.st.size + 2 * x.L.length
def RSt.mass (x : RSt) : Nat := x.st.A.length + x.L.length
def empty16 : RSt := ⟨⟨0, []⟩, []⟩

inductive Step16 (glue : Glue) : RSt → RSt → Prop where
  | addTerm (x : RSt) :
      Step16 glue x ⟨⟨x.st.n + 1, x.st.A⟩, x.L⟩
  | addAssertion (x : RSt) (a : Atom) (hx : a.x < x.st.n) (hy : a.y < x.st.n) :
      Step16 glue x ⟨⟨x.st.n, a :: x.st.A⟩, x.L⟩
  | remove (x : RSt) (a : Atom) (h : a ∈ x.st.A) :
      Step16 glue x ⟨⟨x.st.n, del a x.st.A⟩, (a.x, a.y) :: x.L⟩
  | admitLeftover (x : RSt) (q : Rel) (i j : Nat) (h : (i, j) ∈ x.L) :
      Step16 glue x ⟨⟨x.st.n, ⟨q, i, j⟩ :: x.st.A⟩, del (i, j) x.L⟩
  | identify (x : RSt) (u v : Nat) (hu : u < x.st.n) (hv : v < x.st.n)
      (huv : u ≠ v) :
      Step16 glue x
        ⟨⟨x.st.n - 1, x.st.A.map (Atom.mapT (glue x.st.n u v))⟩,
          x.L.map (pairGlue glue x.st.n u v)⟩

structure Totals where
  n : Nat
  r : Nat
  s : Nat
  l : Nat

def Totals.potential (x : Totals) : Nat := x.n + x.r + x.s + 2 * x.l
def Totals.mass (x : Totals) : Nat := x.r + x.s + x.l
def empty : Totals := ⟨0, 0, 0, 0⟩

inductive Step : Totals → Totals → Prop where
  | term (n r s l : Nat) : Step ⟨n, r, s, l⟩ ⟨n + 1, r, s, l⟩
  | addR (n r s l : Nat) : Step ⟨n, r, s, l⟩ ⟨n, r + 1, s, l⟩
  | addS (n r s l : Nat) : Step ⟨n, r, s, l⟩ ⟨n, r, s + 1, l⟩
  | removeR (n r s l : Nat) : Step ⟨n, r + 1, s, l⟩ ⟨n, r, s, l + 1⟩
  | removeS (n r s l : Nat) : Step ⟨n, r, s + 1, l⟩ ⟨n, r, s, l + 1⟩
  | admitR (n r s l : Nat) : Step ⟨n, r, s, l + 1⟩ ⟨n, r + 1, s, l⟩
  | admitS (n r s l : Nat) : Step ⟨n, r, s, l + 1⟩ ⟨n, r, s + 1, l⟩
  | identify (n r s l : Nat) : Step ⟨n + 1, r, s, l⟩ ⟨n, r, s, l⟩

inductive Reach16 (glue : Glue) : RSt → RSt → Nat → Prop where
  | nil (x : RSt) : Reach16 glue x x 0
  | cons {x y z : RSt} {k : Nat} :
      Step16 glue x y → Reach16 glue y z k → Reach16 glue x z (k + 1)

inductive Run : Totals → Totals → Nat → Prop where
  | nil (x : Totals) : Run x x 0
  | cons {x y z : Totals} {k : Nat} :
      Step x y → Run y z k → Run x z (k + 1)

def tally {A : Type u} (w : A → Nat) : List A → Nat
  | [] => 0
  | a :: l => tally w l + w a

theorem tally_del {A : Type u} [DecidableEq A] (w : A → Nat)
    (a : A) (xs : List A) (h : a ∈ xs) :
    tally w (del a xs) + w a = tally w xs := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    by_cases e : a = b
    · subst b
      simp [del, tally]
    · have hb : a ∈ bs := (List.mem_cons.mp h).resolve_left e
      have hh := ih hb
      simp only [del, if_neg e, tally]
      omega

theorem tally_ones {A : Type u} (xs : List A) :
    tally (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change tally (fun _ => 1) xs + 1 = xs.length + 1
    rw [ih]

theorem length_del {A : Type u} [DecidableEq A] (a : A)
    (xs : List A) (h : a ∈ xs) : (del a xs).length + 1 = xs.length := by
  simpa only [tally_ones] using tally_del (fun _ => 1) a xs h

theorem mem_of_mem_del {A : Type u} [DecidableEq A] (a p : A) (xs : List A)
    (h : p ∈ del a xs) : p ∈ xs := by
  induction xs with
  | nil => simp [del] at h
  | cons b bs ih =>
    by_cases e : a = b
    · simp only [del, if_pos e] at h
      exact List.mem_cons.mpr (Or.inr h)
    · simp only [del, if_neg e, List.mem_cons] at h
      exact List.mem_cons.mpr (h.imp id ih)

def bump (q p : Rel) : Nat := if p = q then 1 else 0
def cnt (q : Rel) (xs : List Atom) : Nat := tally (fun a => bump q a.q) xs

theorem count_partition (xs : List Atom) : cnt .r xs + cnt .s xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨q, x, y⟩
    cases q with
    | r =>
      change (cnt .r xs + 1) + cnt .s xs = xs.length + 1
      omega
    | s =>
      change cnt .r xs + (cnt .s xs + 1) = xs.length + 1
      omega

theorem count_mapT (q : Rel) (f : Nat → Nat) (xs : List Atom) :
    cnt q (xs.map (Atom.mapT f)) = cnt q xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change cnt q (xs.map (Atom.mapT f)) + bump q a.q = cnt q xs + bump q a.q
    rw [ih]

def totals (x : RSt) : Totals := ⟨x.st.n, cnt .r x.st.A, cnt .s x.st.A, x.L.length⟩

theorem totals_empty : totals empty16 = empty := rfl

theorem totals_potential (x : RSt) : (totals x).potential = x.potential := by
  change x.st.n + cnt .r x.st.A + cnt .s x.st.A + 2 * x.L.length =
    x.st.n + x.st.A.length + 2 * x.L.length
  rw [Nat.add_assoc x.st.n (cnt .r x.st.A) (cnt .s x.st.A), count_partition]

theorem totals_mass (x : RSt) : (totals x).mass = x.mass := by
  change cnt .r x.st.A + cnt .s x.st.A + x.L.length =
    x.st.A.length + x.L.length
  rw [count_partition]

theorem step_totals {glue : Glue} {x y : RSt} (h : Step16 glue x y) :
    Step (totals x) (totals y) := by
  cases h with
  | addTerm x => exact .term _ _ _ _
  | addAssertion x a hx hy =>
    change Step (totals x)
      ⟨x.st.n, cnt .r x.st.A + bump .r a.q, cnt .s x.st.A + bump .s a.q, x.L.length⟩
    rcases a with ⟨q, i, j⟩
    cases q with
    | r => exact .addR _ _ _ _
    | s => exact .addS _ _ _ _
  | remove x a ha =>
    have hr : cnt .r (del a x.st.A) + bump .r a.q = cnt .r x.st.A :=
      tally_del (fun b : Atom => bump .r b.q) a x.st.A ha
    have hs : cnt .s (del a x.st.A) + bump .s a.q = cnt .s x.st.A :=
      tally_del (fun b : Atom => bump .s b.q) a x.st.A ha
    change Step ⟨x.st.n, cnt .r x.st.A, cnt .s x.st.A, x.L.length⟩
      ⟨x.st.n, cnt .r (del a x.st.A), cnt .s (del a x.st.A), x.L.length + 1⟩
    rw [← hr, ← hs]
    rcases a with ⟨q, i, j⟩
    cases q with
    | r => exact .removeR _ _ _ _
    | s => exact .removeS _ _ _ _
  | admitLeftover x q i j h =>
    change Step ⟨x.st.n, cnt .r x.st.A, cnt .s x.st.A, x.L.length⟩
      ⟨x.st.n, cnt .r x.st.A + bump .r q, cnt .s x.st.A + bump .s q,
        (del (i, j) x.L).length⟩
    rw [← length_del (i, j) x.L h]
    cases q with
    | r => exact .admitR _ _ _ _
    | s => exact .admitS _ _ _ _
  | identify x u v hu hv huv =>
    change Step ⟨x.st.n, cnt .r x.st.A, cnt .s x.st.A, x.L.length⟩
      ⟨x.st.n - 1, cnt .r (x.st.A.map (Atom.mapT (glue x.st.n u v))),
        cnt .s (x.st.A.map (Atom.mapT (glue x.st.n u v))),
        (x.L.map (pairGlue glue x.st.n u v)).length⟩
    simp only [count_mapT, List.length_map]
    have hn : x.st.n - 1 + 1 = x.st.n := by omega
    have hs := Step.identify (x.st.n - 1) (cnt .r x.st.A) (cnt .s x.st.A) x.L.length
    rw [hn] at hs
    exact hs

theorem reach_totals {glue : Glue} {x y : RSt} {k : Nat}
    (h : Reach16 glue x y k) : Run (totals x) (totals y) k := by
  induction h with
  | nil x => exact .nil _
  | cons hs hrest ih => exact .cons (step_totals hs) ih

theorem decrease_needs_two {glue : Glue} {x y : RSt} (h : Step16 glue x y) :
    y.st.n < x.st.n → 2 ≤ x.st.n := by
  cases h with
  | addTerm x =>
    intro hh
    change x.st.n + 1 < x.st.n at hh
    omega
  | addAssertion x a hx hy =>
    intro hh
    change x.st.n < x.st.n at hh
    omega
  | remove x a ha =>
    intro hh
    change x.st.n < x.st.n at hh
    omega
  | admitLeftover x q i j h =>
    intro hh
    change x.st.n < x.st.n at hh
    omega
  | identify x u v hu hv huv =>
    intro _
    have hn : x.st.n ≠ 0 := by omega
    have h1 : x.st.n ≠ 1 := by
      intro he
      have hu0 : u = 0 := by omega
      have hv0 : v = 0 := by omega
      exact huv (hu0.trans hv0.symm)
    omega

theorem one_term_gap (glue : Glue) (x : RSt) (hx : x.st.n = 1) :
    Step (totals x) ⟨0, cnt .r x.st.A, cnt .s x.st.A, x.L.length⟩ ∧
    ¬ ∃ y, Step16 glue x y ∧
      totals y = ⟨0, cnt .r x.st.A, cnt .s x.st.A, x.L.length⟩ := by
  constructor
  · change Step ⟨x.st.n, cnt .r x.st.A, cnt .s x.st.A, x.L.length⟩ _
    rw [hx]
    exact .identify 0 _ _ _
  · rintro ⟨y, hs, ht⟩
    have hn := congrArg Totals.n ht
    change y.st.n = 0 at hn
    have hd : y.st.n < x.st.n := by omega
    have htwo := decrease_needs_two hs hd
    omega

def oneEmpty : RSt := ⟨⟨1, []⟩, []⟩

theorem reachable_one_gap (glue : Glue) :
    Reach16 glue empty16 oneEmpty 1 ∧
    Step (totals oneEmpty) (totals empty16) ∧
    ¬ ∃ y, Step16 glue oneEmpty y ∧ totals y = totals empty16 := by
  exact ⟨.cons (.addTerm empty16) (.nil oneEmpty), one_term_gap glue oneEmpty rfl⟩

theorem pairs_of_shrinking_step {glue : Glue} {x y : RSt}
    (h : Step16 glue x y) (p : Nat × Nat) :
    y.st.n = x.st.n → y.L.length < x.L.length → p ∈ y.L → p ∈ x.L := by
  cases h with
  | addTerm x =>
    intro _ hl _
    change x.L.length < x.L.length at hl
    omega
  | addAssertion x a hx hy =>
    intro _ hl _
    change x.L.length < x.L.length at hl
    omega
  | remove x a ha =>
    intro _ hl _
    change x.L.length + 1 < x.L.length at hl
    omega
  | admitLeftover x q i j h =>
    intro _ _ hp
    exact mem_of_mem_del (i, j) p x.L hp
  | identify x u v hu hv huv =>
    intro hn _ _
    change x.st.n - 1 = x.st.n at hn
    omega

def pairX : RSt := ⟨⟨2, []⟩, [(0, 0), (0, 0)]⟩
def pairY : RSt := ⟨⟨2, [⟨.r, 0, 0⟩]⟩, [(1, 1)]⟩

theorem pair_fibre_gap (glue : Glue) :
    Step (totals pairX) (totals pairY) ∧ ¬ Step16 glue pairX pairY := by
  constructor
  · exact .admitR 2 0 0 1
  · intro h
    have hm : (1, 1) ∉ pairX.L := by decide
    exact hm (pairs_of_shrinking_step h (1, 1) rfl (by decide) (by decide))

end R3

#check R3.run_append
#print axioms R3.run_append
#check R3.run_trHist
#print axioms R3.run_trHist
#check R3.endpoint_observations
#print axioms R3.endpoint_observations
#check R3.translation_unique
#print axioms R3.translation_unique
#check R3.branchHost
#print axioms R3.branchHost
#check R3.branch_selection
#print axioms R3.branch_selection
#check R3.occHost
#print axioms R3.occHost
#check R3.occ_run
#print axioms R3.occ_run
#check R3.append_cancel
#print axioms R3.append_cancel
#check R3.occ_run_injective
#print axioms R3.occ_run_injective
#check R3.occ_unique
#print axioms R3.occ_unique
#check R3.occ_distinct_cores
#print axioms R3.occ_distinct_cores
#check R3.tally_del
#print axioms R3.tally_del
#check R3.tally_ones
#print axioms R3.tally_ones
#check R3.length_del
#print axioms R3.length_del
#check R3.mem_of_mem_del
#print axioms R3.mem_of_mem_del
#check R3.count_partition
#print axioms R3.count_partition
#check R3.count_mapT
#print axioms R3.count_mapT
#check R3.totals_empty
#print axioms R3.totals_empty
#check R3.totals_potential
#print axioms R3.totals_potential
#check R3.totals_mass
#print axioms R3.totals_mass
#check R3.step_totals
#print axioms R3.step_totals
#check R3.reach_totals
#print axioms R3.reach_totals
#check R3.decrease_needs_two
#print axioms R3.decrease_needs_two
#check R3.one_term_gap
#print axioms R3.one_term_gap
#check R3.reachable_one_gap
#print axioms R3.reachable_one_gap
#check R3.pairs_of_shrinking_step
#print axioms R3.pairs_of_shrinking_step
#check R3.pair_fibre_gap
#print axioms R3.pair_fibre_gap
