namespace R3
universe u v w z k

def run {X : Type u} {A : Type v} (f : X → A → X) (l : List A) (x : X) : X :=
  l.foldl f x

structure Sim {S : Type u} {E : Type v} {X : Type w} {A : Type z}
    (g : S → E → S) (f : X → A → X) where
  enc : S → X
  tr : S → E → List A
  comm : ∀ s e, run f (tr s e) (enc s) = enc (g s e)

structure MonotoneHost {X : Type u} {A : Type v} (f : X → A → X) (K : Type w) where
  mu : X → Nat
  core : X → K
  mono : ∀ x a, mu x ≤ mu (f x a)
  keep : ∀ x a, mu (f x a) = mu x → core (f x a) = core x

section Systems
variable {S : Type u} {E : Type v} {X : Type w} {A : Type z}
variable {g : S → E → S} {f : X → A → X}

def Sim.trHist (m : Sim g f) (s : S) : List E → List A
  | [] => []
  | e :: l => m.tr s e ++ m.trHist (g s e) l

theorem runApp (a b : List A) (x : X) :
    run f (a ++ b) x = run f b (run f a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons d t ih => exact ih (f x d)

theorem runHist (m : Sim g f) (s : S) (l : List E) :
    run f (m.trHist s l) (m.enc s) = m.enc (run g l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    change run f (m.tr s e ++ m.trHist (g s e) l) (m.enc s) =
      m.enc (run g l (g s e))
    rw [runApp, m.comm, ih]

theorem endpoints {P : Sort k} (a b : Sim g f) (h : a.enc = b.enc)
    (s : S) (l : List E) (obs : X → P) :
    obs (run f (a.trHist s l) (a.enc s)) = obs (run f (b.trHist s l) (b.enc s)) := by
  simp only [runHist, h]

theorem uniqueTr (a b : Sim g f) (h : a.enc = b.enc)
    (inj : ∀ s (i j : List A), run f i (a.enc s) = run f j (a.enc s) → i = j) :
    a.tr = b.tr := by
  funext s e
  apply inj s
  calc
    run f (a.tr s e) (a.enc s) = a.enc (g s e) := a.comm s e
    _ = b.enc (g s e) := congrFun h _
    _ = run f (b.tr s e) (b.enc s) := (b.comm s e).symm
    _ = run f (b.tr s e) (a.enc s) := congrArg (run f (b.tr s e)) (congrFun h s).symm
end Systems

inductive Q where | o | i | j | fin | x
  deriving DecidableEq

def go : Q → Bool → Q
  | .o, false => .i
  | .o, true => .j
  | .i, _ => .fin
  | .j, false => .j
  | .j, true => .fin
  | .fin, _ => .fin
  | .x, false => .x
  | .x, true => .j

def rank : Q → Nat
  | .o | .x => 0
  | .i | .j => 1
  | .fin => 2

def color : Q → Nat
  | .o | .x => 0
  | .i => 1
  | .j => 2
  | .fin => 3

def branchHost : MonotoneHost go Nat where
  mu := rank
  core := color
  mono := by intro x d; cases x <;> cases d <;> decide
  keep := by intro x d; cases x <;> cases d <;> decide

def src (_ : Bool) (_ : Unit) := true
def code : Bool → Q
  | false => .o
  | true => .fin
def path : Bool → List Bool
  | false => [false,true]
  | true => [true,false,true]
def branch (b : Bool) : Sim src go where
  enc := code
  tr := fun _ _ => path b
  comm := by intro s e; cases s <;> cases b <;> rfl

theorem branching :
    (branch false).enc = (branch true).enc ∧
    (branch false).tr false () = [false,true] ∧
    (branch true).tr false () = [true,false,true] ∧
    (branch false).tr false () ≠ (branch true).tr false () ∧
    ((branch false).tr false ()).length ≠ ((branch true).tr false ()).length ∧
    branchHost.core (run go [false] ((branch false).enc false)) ≠
      branchHost.core (run go [true] ((branch true).enc false)) ∧
    Q.x ≠ (branch false).enc false ∧ Q.x ≠ (branch false).enc true ∧
    branchHost.core Q.x = branchHost.core ((branch false).enc false) ∧
    branchHost.core (run go ((branch false).tr false ()) Q.x) ≠
      branchHost.core (run go ((branch true).tr false ()) Q.x) := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_,rfl,?_⟩ <;> decide

def occStep {A : Type u} (x : List A) (a : A) := x ++ [a]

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
      simpa only [occStep, List.length_append, List.length_cons, List.length_nil] using h
    omega

theorem occRun {A : Type u} (x l : List A) : run occStep l x = x ++ l := by
  induction l generalizing x with
  | nil => simp [run]
  | cons d l ih =>
    change run occStep l (x ++ [d]) = x ++ (d :: l)
    simp only [ih, List.append_assoc, List.cons_append, List.nil_append]

theorem occInj {A : Type u} (x i j : List A)
    (h : run occStep i x = run occStep j x) : i = j := by
  simp only [occRun] at h
  induction x with
  | nil => exact h
  | cons d x ih => exact ih (List.cons.inj h).2

theorem occUnique {S : Type u} {E : Type v} {A : Type w} {g : S → E → S}
    (a b : Sim g (@occStep A)) (h : a.enc = b.enc) : a.tr = b.tr :=
  uniqueTr a b h (fun s => occInj (a.enc s))

def succStep (n : Nat) (_ : Unit) := n + 1
def occEnc (w : List Unit) : Nat → List Unit
  | 0 => []
  | n+1 => occEnc w n ++ w
def occSim (w : List Unit) : Sim succStep (@occStep Unit) where
  enc := occEnc w
  tr := fun _ _ => w
  comm := by intro n e; exact occRun (occEnc w n) w

theorem freeEnc :
    (occHost Unit).core ((occSim [()]).enc 1) ≠
    (occHost Unit).core ((occSim [(),()]).enc 1) := by decide

inductive Rel where | r | s
  deriving DecidableEq
structure Atom where
  q : Rel
  x : Nat
  y : Nat
  deriving DecidableEq

def Atom.mapT (f : Nat → Nat) (a : Atom) : Atom := ⟨a.q,f a.x,f a.y⟩
abbrev Glue := Nat → Nat → Nat → Nat → Nat
def pairGlue (G : Glue) (n u v : Nat) (p : Nat × Nat) := (G n u v p.1,G n u v p.2)

def del {D : Type u} [DecidableEq D] (a : D) : List D → List D
  | [] => []
  | b :: t => if a = b then t else b :: del a t

structure St where
  n : Nat
  A : List Atom
def St.size (x : St) := x.n + x.A.length
structure RSt where
  st : St
  L : List (Nat × Nat)
def RSt.potential (x : RSt) := x.st.size + 2*x.L.length
def RSt.mass (x : RSt) := x.st.A.length + x.L.length
def empty16 : RSt := ⟨⟨0,[]⟩,[]⟩

inductive Step16 (G : Glue) : RSt → RSt → Prop where
  | addTerm (x : RSt) : Step16 G x ⟨⟨x.st.n+1,x.st.A⟩,x.L⟩
  | addAssertion (x : RSt) (a : Atom) (hx : a.x < x.st.n) (hy : a.y < x.st.n) :
      Step16 G x ⟨⟨x.st.n,a :: x.st.A⟩,x.L⟩
  | remove (x : RSt) (a : Atom) (h : a ∈ x.st.A) :
      Step16 G x ⟨⟨x.st.n,del a x.st.A⟩,(a.x,a.y) :: x.L⟩
  | admitLeftover (x : RSt) (q : Rel) (i j : Nat) (h : (i,j) ∈ x.L) :
      Step16 G x ⟨⟨x.st.n,⟨q,i,j⟩ :: x.st.A⟩,del (i,j) x.L⟩
  | identify (x : RSt) (u v : Nat) (hu : u < x.st.n) (hv : v < x.st.n) (hne : u ≠ v) :
      Step16 G x ⟨⟨x.st.n-1,x.st.A.map (Atom.mapT (G x.st.n u v))⟩,
                  x.L.map (pairGlue G x.st.n u v)⟩

structure Totals where
  n : Nat
  r : Nat
  s : Nat
  l : Nat
def Totals.potential (t : Totals) := t.n+t.r+t.s+2*t.l
def Totals.mass (t : Totals) := t.r+t.s+t.l
def empty : Totals := ⟨0,0,0,0⟩

inductive Step : Totals → Totals → Prop where
  | term (n r s l : Nat) : Step ⟨n,r,s,l⟩ ⟨n+1,r,s,l⟩
  | addR (n r s l : Nat) : Step ⟨n,r,s,l⟩ ⟨n,r+1,s,l⟩
  | addS (n r s l : Nat) : Step ⟨n,r,s,l⟩ ⟨n,r,s+1,l⟩
  | removeR (n r s l : Nat) : Step ⟨n,r+1,s,l⟩ ⟨n,r,s,l+1⟩
  | removeS (n r s l : Nat) : Step ⟨n,r,s+1,l⟩ ⟨n,r,s,l+1⟩
  | admitR (n r s l : Nat) : Step ⟨n,r,s,l+1⟩ ⟨n,r+1,s,l⟩
  | admitS (n r s l : Nat) : Step ⟨n,r,s,l+1⟩ ⟨n,r,s+1,l⟩
  | identify (n r s l : Nat) : Step ⟨n+1,r,s,l⟩ ⟨n,r,s,l⟩

inductive Reach16 (G : Glue) : RSt → RSt → Nat → Prop where
  | nil (x : RSt) : Reach16 G x x 0
  | cons {x y z : RSt} {k : Nat} : Step16 G x y → Reach16 G y z k → Reach16 G x z (k+1)
inductive Run : Totals → Totals → Nat → Prop where
  | nil (x : Totals) : Run x x 0
  | cons {x y z : Totals} {k : Nat} : Step x y → Run y z k → Run x z (k+1)

def tally {D : Type u} (w : D → Nat) : List D → Nat
  | [] => 0
  | a :: t => tally w t + w a

theorem tallyDel {D : Type u} [DecidableEq D] (w : D → Nat)
    (a : D) (t : List D) (h : a ∈ t) :
    tally w (del a t) + w a = tally w t := by
  induction t with
  | nil => simp at h
  | cons b t ih =>
    by_cases e : a = b
    · subst b; simp [del,tally]
    · have hh := ih ((List.mem_cons.mp h).resolve_left e)
      simp only [del,if_neg e,tally]
      omega

theorem tallyOnes {D : Type u} (t : List D) :
    tally (fun _ => 1) t = t.length := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    change tally (fun _ => 1) t + 1 = t.length + 1
    rw [ih]

theorem lenDel {D : Type u} [DecidableEq D] (a : D) (t : List D) (h : a ∈ t) :
    (del a t).length + 1 = t.length := by
  simpa only [tallyOnes] using tallyDel (fun _ => 1) a t h

def bit (q p : Rel) : Nat := if p = q then 1 else 0
def cnt (q : Rel) (l : List Atom) := tally (fun a => bit q a.q) l

theorem partition (l : List Atom) : cnt .r l + cnt .s l = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨q,i,j⟩
    cases q with
    | r =>
      change (cnt .r t + 1) + cnt .s t = t.length + 1
      omega
    | s =>
      change cnt .r t + (cnt .s t + 1) = t.length + 1
      omega

theorem cntMap (q : Rel) (f : Nat → Nat) (t : List Atom) :
    cnt q (t.map (Atom.mapT f)) = cnt q t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    change cnt q (t.map (Atom.mapT f)) + bit q a.q = cnt q t + bit q a.q
    rw [ih]

def totals (x : RSt) : Totals := ⟨x.st.n,cnt .r x.st.A,cnt .s x.st.A,x.L.length⟩
theorem totalsEmpty : totals empty16 = empty := rfl

theorem costs (x : RSt) :
    (totals x).potential = x.potential ∧ (totals x).mass = x.mass := by
  constructor
  · change x.st.n + cnt .r x.st.A + cnt .s x.st.A + 2*x.L.length =
      x.st.n + x.st.A.length + 2*x.L.length
    rw [Nat.add_assoc x.st.n (cnt .r x.st.A) (cnt .s x.st.A), partition]
  · change cnt .r x.st.A + cnt .s x.st.A + x.L.length = x.st.A.length + x.L.length
    rw [partition]

theorem stepMap {G : Glue} {x y : RSt} (h : Step16 G x y) : Step (totals x) (totals y) := by
  cases h with
  | addTerm x => exact .term _ _ _ _
  | addAssertion x a hx hy =>
    change Step (totals x)
      ⟨x.st.n,cnt .r x.st.A + bit .r a.q,cnt .s x.st.A + bit .s a.q,x.L.length⟩
    rcases a with ⟨q,i,j⟩
    cases q with
    | r => exact .addR _ _ _ _
    | s => exact .addS _ _ _ _
  | remove x a hm =>
    have hr : cnt .r (del a x.st.A) + bit .r a.q = cnt .r x.st.A :=
      tallyDel (fun b : Atom => bit .r b.q) a x.st.A hm
    have hs : cnt .s (del a x.st.A) + bit .s a.q = cnt .s x.st.A :=
      tallyDel (fun b : Atom => bit .s b.q) a x.st.A hm
    change Step ⟨x.st.n,cnt .r x.st.A,cnt .s x.st.A,x.L.length⟩
      ⟨x.st.n,cnt .r (del a x.st.A),cnt .s (del a x.st.A),x.L.length+1⟩
    rw [← hr, ← hs]
    rcases a with ⟨q,i,j⟩
    cases q with
    | r => exact .removeR _ _ _ _
    | s => exact .removeS _ _ _ _
  | admitLeftover x q i j hm =>
    change Step ⟨x.st.n,cnt .r x.st.A,cnt .s x.st.A,x.L.length⟩
      ⟨x.st.n,cnt .r x.st.A + bit .r q,cnt .s x.st.A + bit .s q,(del (i,j) x.L).length⟩
    rw [← lenDel (i,j) x.L hm]
    cases q with
    | r => exact .admitR _ _ _ _
    | s => exact .admitS _ _ _ _
  | identify x u v hu hv hne =>
    change Step ⟨x.st.n,cnt .r x.st.A,cnt .s x.st.A,x.L.length⟩
      ⟨x.st.n-1,cnt .r (x.st.A.map (Atom.mapT (G x.st.n u v))),
       cnt .s (x.st.A.map (Atom.mapT (G x.st.n u v))),
       (x.L.map (pairGlue G x.st.n u v)).length⟩
    simp only [cntMap,List.length_map]
    have hn : x.st.n - 1 + 1 = x.st.n := by omega
    have ht := Step.identify (x.st.n-1) (cnt .r x.st.A) (cnt .s x.st.A) x.L.length
    rw [hn] at ht
    exact ht

theorem runMap {G : Glue} {x y : RSt} {k : Nat} (h : Reach16 G x y k) :
    Run (totals x) (totals y) k := by
  induction h with
  | nil x => exact .nil _
  | cons hs _ ih => exact .cons (stepMap hs) ih

theorem notZero {G : Glue} {x y : RSt} (h : Step16 G x y) :
    x.st.n = 1 → y.st.n ≠ 0 := by
  cases h with
  | addTerm x => intro hx; change x.st.n+1 ≠ 0; omega
  | addAssertion x a hx hy => intro hn; change x.st.n ≠ 0; omega
  | remove x a hm => intro hn; change x.st.n ≠ 0; omega
  | admitLeftover x q i j hm => intro hn; change x.st.n ≠ 0; omega
  | identify x u v hu hv hne =>
    intro hn
    have eu : u = 0 := by omega
    have ev : v = 0 := by omega
    exact False.elim (hne (eu.trans ev.symm))

theorem oneGap (G : Glue) (x : RSt) (hx : x.st.n = 1) :
    Step (totals x) ⟨0,cnt .r x.st.A,cnt .s x.st.A,x.L.length⟩ ∧
    ¬ ∃ y, Step16 G x y ∧ totals y = ⟨0,cnt .r x.st.A,cnt .s x.st.A,x.L.length⟩ := by
  constructor
  · change Step ⟨x.st.n,cnt .r x.st.A,cnt .s x.st.A,x.L.length⟩ _
    rw [hx]
    exact .identify 0 _ _ _
  · rintro ⟨y,h,e⟩
    exact notZero h hx (congrArg Totals.n e)

def bare (n : Nat) (l : List (Nat × Nat)) : RSt := ⟨⟨n,[]⟩,l⟩
def diagR (i : Nat) : Atom := ⟨.r,i,i⟩
def withR (i : Nat) (l : List (Nat × Nat)) : RSt := ⟨⟨2,[diagR i]⟩,l⟩

theorem reachableOneGap (G : Glue) :
    Reach16 G empty16 (bare 1 []) 1 ∧ Step (totals (bare 1 [])) (totals empty16) ∧
    ¬ ∃ y, Step16 G (bare 1 []) y ∧ totals y = totals empty16 := by
  exact ⟨.cons (.addTerm empty16) (.nil _), oneGap G (bare 1 []) rfl⟩

theorem memDel {D : Type u} [DecidableEq D] (a p : D) (t : List D)
    (h : p ∈ del a t) : p ∈ t := by
  induction t with
  | nil => simp [del] at h
  | cons b t ih =>
    by_cases e : a = b
    · simp only [del,if_pos e] at h
      exact List.mem_cons.mpr (Or.inr h)
    · simp only [del,if_neg e,List.mem_cons] at h
      exact List.mem_cons.mpr (h.imp id ih)

theorem shrinkMem {G : Glue} {x y : RSt} (h : Step16 G x y) (p : Nat × Nat) :
    y.L.length < x.L.length → p ∈ y.L → p ∈ x.L := by
  cases h with
  | addTerm x =>
    intro hl
    exact False.elim (Nat.lt_irrefl x.L.length hl)
  | addAssertion x a hx hy =>
    intro hl
    exact False.elim (Nat.lt_irrefl x.L.length hl)
  | remove x a hm =>
    intro hl
    change x.L.length+1 < x.L.length at hl
    omega
  | admitLeftover x q i j hm =>
    intro _ hp
    exact memDel (i,j) p x.L hp
  | identify x u v hu hv hne =>
    intro hl
    change (x.L.map (pairGlue G x.st.n u v)).length < x.L.length at hl
    rw [List.length_map] at hl
    exact False.elim (Nat.lt_irrefl _ hl)

def pairX := bare 2 [(0,0),(0,0)]
def pairY := withR 0 [(1,1)]

theorem pairGap (G : Glue) : Step (totals pairX) (totals pairY) ∧ ¬ Step16 G pairX pairY := by
  constructor
  · exact .admitR 2 0 0 1
  · intro h
    have hn : (1,1) ∉ pairX.L := by decide
    exact hn (shrinkMem h (1,1) (by decide) (by decide))

theorem fromTwo {G : Glue} {z : RSt} {k : Nat} (h : Reach16 G (bare 2 []) z k) :
    Reach16 G empty16 z (k+2) :=
  .cons (.addTerm empty16) (.cons (.addTerm (bare 1 [])) h)

theorem pairReachable (G : Glue) : Reach16 G empty16 pairX 6 ∧ Reach16 G empty16 pairY 5 := by
  constructor
  · apply fromTwo (k := 4)
    exact .cons (.addAssertion (bare 2 []) (diagR 0) (by decide) (by decide))
      (.cons (.remove (withR 0 []) (diagR 0) (by decide))
      (.cons (.addAssertion (bare 2 [(0,0)]) (diagR 0) (by decide) (by decide))
      (.cons (.remove (withR 0 [(0,0)]) (diagR 0) (by decide)) (.nil pairX))))
  · apply fromTwo (k := 3)
    exact .cons (.addAssertion (bare 2 []) (diagR 1) (by decide) (by decide))
      (.cons (.remove (withR 1 []) (diagR 1) (by decide))
      (.cons (.addAssertion (bare 2 [(1,1)]) (diagR 0) (by decide) (by decide)) (.nil pairY)))

end R3

#check R3.runApp
#print axioms R3.runApp
#check R3.runHist
#print axioms R3.runHist
#check R3.endpoints
#print axioms R3.endpoints
#check R3.uniqueTr
#print axioms R3.uniqueTr
#check R3.branchHost
#print axioms R3.branchHost
#check R3.branch
#print axioms R3.branch
#check R3.branching
#print axioms R3.branching
#check R3.occHost
#print axioms R3.occHost
#check R3.occRun
#print axioms R3.occRun
#check R3.occInj
#print axioms R3.occInj
#check R3.occUnique
#print axioms R3.occUnique
#check R3.occSim
#print axioms R3.occSim
#check R3.freeEnc
#print axioms R3.freeEnc
#check R3.tallyDel
#print axioms R3.tallyDel
#check R3.tallyOnes
#print axioms R3.tallyOnes
#check R3.lenDel
#print axioms R3.lenDel
#check R3.partition
#print axioms R3.partition
#check R3.cntMap
#print axioms R3.cntMap
#check R3.totalsEmpty
#print axioms R3.totalsEmpty
#check R3.costs
#print axioms R3.costs
#check R3.stepMap
#print axioms R3.stepMap
#check R3.runMap
#print axioms R3.runMap
#check R3.notZero
#print axioms R3.notZero
#check R3.oneGap
#print axioms R3.oneGap
#check R3.reachableOneGap
#print axioms R3.reachableOneGap
#check R3.memDel
#print axioms R3.memDel
#check R3.shrinkMem
#print axioms R3.shrinkMem
#check R3.pairGap
#print axioms R3.pairGap
#check R3.fromTwo
#print axioms R3.fromTwo
#check R3.pairReachable
#print axioms R3.pairReachable
