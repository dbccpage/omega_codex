namespace Rthree
universe u v w z p c

def run {X : Type w} {D : Type z} (f : X → D → X)
    (l : List D) (x : X) := l.foldl f x

section Systems
variable {S : Type u} {E : Type v} {X : Type w} {D : Type z}
variable {g : S → E → S} {f : X → D → X}

structure Sim (g : S → E → S) (f : X → D → X) where
  enc : S → X
  tr : S → E → List D
  comm : ∀ s e, run f (tr s e) (enc s) = enc (g s e)

structure Host (f : X → D → X) (K : Type c) where
  mu : X → Nat
  core : X → K
  mono : ∀ x d, mu x ≤ mu (f x d)
  keep : ∀ x d, mu (f x d) = mu x → core (f x d) = core x

def Sim.hist (m : Sim g f) (s : S) : List E → List D
  | [] => []
  | e :: t => m.tr s e ++ m.hist (g s e) t

theorem runApp (a b : List D) (x : X) :
    run f (a ++ b) x = run f b (run f a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons d t ih => exact ih (f x d)

theorem runHist (m : Sim g f) (s : S) (l : List E) :
    run f (m.hist s l) (m.enc s) = m.enc (run g l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons e t ih =>
    rw [Sim.hist, runApp, m.comm]
    exact ih (g s e)

theorem endpoints (a b : Sim g f) (h : a.enc = b.enc)
    (s : S) (l : List E) {P : Sort p} (obs : X → P) :
    obs (run f (a.hist s l) (a.enc s)) =
    obs (run f (b.hist s l) (b.enc s)) := by rw [runHist, runHist, h]

theorem uniqueTr (a b : Sim g f) (h : a.enc = b.enc)
    (inj : ∀ s (i j : List D),
      run f i (a.enc s) = run f j (a.enc s) → i = j) : a.tr = b.tr := by
  funext s e
  apply inj s
  rw [a.comm, h, b.comm]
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
def bh : Host go Nat where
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
def bm (b : Bool) : Sim src go where
  enc := code
  tr := fun _ _ => path b
  comm := by intro s e; cases s <;> cases b <;> rfl

theorem branching :
    (bm false).enc = (bm true).enc ∧
    (bm false).tr false () = [false,true] ∧
    (bm true).tr false () = [true,false,true] ∧
    (bm false).tr false () ≠ (bm true).tr false () ∧
    ((bm false).tr false ()).length ≠ ((bm true).tr false ()).length ∧
    bh.core (run go [false] ((bm false).enc false)) ≠
      bh.core (run go [true] ((bm true).enc false)) ∧
    Q.x ≠ (bm false).enc false ∧ Q.x ≠ (bm false).enc true ∧
    bh.core Q.x = bh.core ((bm false).enc false) ∧
    bh.core (run go ((bm false).tr false ()) Q.x) ≠
      bh.core (run go ((bm true).tr false ()) Q.x) := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_,rfl,?_⟩ <;> decide

def occStep {D : Type z} (x : List D) (d : D) := x ++ [d]
def occHost (D : Type z) : Host (@occStep D) (List D) where
  mu := List.length
  core := id
  mono := by intro x d; simp [occStep]
  keep := by intro x d h; simp [occStep] at h

theorem occRun {D : Type z} (x l : List D) :
    run occStep l x = x ++ l := by
  induction l generalizing x with
  | nil => simp [run]
  | cons d t ih =>
    change run occStep t (x ++ [d]) = x ++ (d :: t)
    simp [ih, List.append_assoc]

theorem occInj {D : Type z} (x a b : List D) :
    run occStep a x = run occStep b x → a = b := by
  rw [occRun, occRun]
  induction x with
  | nil => exact fun h => h
  | cons d t ih => exact fun h => ih (List.cons.inj h).2

def succStep (n : Nat) (_ : Unit) := n+1
def marks : Nat → List Unit
  | 0 => []
  | n+1 => marks n ++ [()]
def counter (k : Nat) : Sim succStep (@occStep Unit) where
  enc := fun n => marks (k+n)
  tr := fun _ _ => [()]
  comm := by intro n e; rfl

theorem freeEnc :
    (occHost Unit).core ((counter 0).enc 1) ≠
    (occHost Unit).core ((counter 1).enc 1) := by decide

namespace Records

inductive Rel where | r | s
  deriving DecidableEq
structure Atom where
  q : Rel
  x : Nat
  y : Nat
  deriving DecidableEq
def Atom.mapT (f : Nat → Nat) (a : Atom) : Atom := ⟨a.q,f a.x,f a.y⟩
abbrev Glue := Nat → Nat → Nat → Nat → Nat
def pairGlue (G : Glue) (n u v : Nat) (p : Nat × Nat) :=
  (G n u v p.1, G n u v p.2)

def del {α : Type u} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: t => if a = b then t else b :: del a t

structure St where
  n : Nat
  A : List Atom
def St.size (s : St) := s.n + s.A.length
structure RSt where
  st : St
  L : List (Nat × Nat)
def RSt.potential (s : RSt) := s.st.size + 2*s.L.length
def RSt.mass (s : RSt) := s.st.A.length + s.L.length

inductive Step16 (G : Glue) : RSt → RSt → Prop where
  | addTerm (x) : Step16 G x ⟨⟨x.st.n+1,x.st.A⟩,x.L⟩
  | addAssertion (x) (a : Atom) (hx : a.x < x.st.n) (hy : a.y < x.st.n) :
      Step16 G x ⟨⟨x.st.n,a :: x.st.A⟩,x.L⟩
  | remove (x) (a : Atom) (h : a ∈ x.st.A) :
      Step16 G x ⟨⟨x.st.n,del a x.st.A⟩,(a.x,a.y) :: x.L⟩
  | admitLeftover (x) (q : Rel) (i j : Nat) (h : (i,j) ∈ x.L) :
      Step16 G x ⟨⟨x.st.n,⟨q,i,j⟩ :: x.st.A⟩,del (i,j) x.L⟩
  | identify (x) (u v : Nat) (hu : u < x.st.n) (hv : v < x.st.n) (hne : u ≠ v) :
      Step16 G x ⟨⟨x.st.n-1,x.st.A.map (Atom.mapT (G x.st.n u v))⟩,
                  x.L.map (pairGlue G x.st.n u v)⟩

structure Totals where
  n : Nat
  r : Nat
  s : Nat
  l : Nat
def Totals.potential (t : Totals) := t.n+t.r+t.s+2*t.l
def Totals.mass (t : Totals) := t.r+t.s+t.l

inductive Step : Totals → Totals → Prop where
  | term : Step ⟨n,r,s,l⟩ ⟨n+1,r,s,l⟩
  | addR : Step ⟨n,r,s,l⟩ ⟨n,r+1,s,l⟩
  | addS : Step ⟨n,r,s,l⟩ ⟨n,r,s+1,l⟩
  | removeR : Step ⟨n,r+1,s,l⟩ ⟨n,r,s,l+1⟩
  | removeS : Step ⟨n,r,s+1,l⟩ ⟨n,r,s,l+1⟩
  | admitR : Step ⟨n,r,s,l+1⟩ ⟨n,r+1,s,l⟩
  | admitS : Step ⟨n,r,s,l+1⟩ ⟨n,r,s+1,l⟩
  | identify : Step ⟨n+1,r,s,l⟩ ⟨n,r,s,l⟩

def bit (q : Rel) (a : Atom) := if a.q = q then 1 else 0
def cnt (q : Rel) : List Atom → Nat
  | [] => 0
  | a :: t => cnt q t + bit q a
def totals (x : RSt) : Totals :=
  ⟨x.st.n,cnt .r x.st.A,cnt .s x.st.A,x.L.length⟩

theorem partition (t : List Atom) : cnt .r t + cnt .s t = t.length := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨q,i,j⟩
    cases q <;> simp [cnt,bit] <;> omega

theorem costs (x : RSt) :
    (totals x).potential = x.potential ∧ (totals x).mass = x.mass := by
  have h := partition x.st.A
  unfold totals Totals.potential Totals.mass RSt.potential RSt.mass St.size
  constructor <;> dsimp <;> omega

theorem cntMap (q : Rel) (f : Nat → Nat) (t : List Atom) :
    cnt q (t.map (Atom.mapT f)) = cnt q t := by
  induction t with
  | nil => rfl
  | cons a t ih => simp [cnt,bit,Atom.mapT,ih]

theorem cntDel (q : Rel) {a : Atom} {t : List Atom} (h : a ∈ t) :
    cnt q t = cnt q (del a t) + bit q a := by
  induction t with
  | nil => simp at h
  | cons b t ih =>
    by_cases eq : a = b
    · subst b; simp [cnt,del]
    · have ht := (List.mem_cons.mp h).resolve_left eq
      have hh := ih ht
      simp only [del,if_neg eq,cnt]
      omega

theorem lenDel {α : Type u} [DecidableEq α] {a : α} {t : List α}
    (h : a ∈ t) : t.length = (del a t).length + 1 := by
  induction t with
  | nil => simp at h
  | cons b t ih =>
    by_cases eq : a = b
    · subst b; simp [del]
    · have hh := ih ((List.mem_cons.mp h).resolve_left eq)
      simp only [del,if_neg eq,List.length_cons]
      omega

theorem stepMap {G : Glue} {x y : RSt} (h : Step16 G x y) :
    Step (totals x) (totals y) := by
  cases h with
  | addTerm t => exact .term
  | addAssertion t a hx hy =>
    rcases a with ⟨q,i,j⟩
    cases q
    · simpa [totals,cnt,bit] using
        (Step.addR (n := t.st.n) (r := cnt .r t.st.A)
                   (s := cnt .s t.st.A) (l := t.L.length))
    · simpa [totals,cnt,bit] using
        (Step.addS (n := t.st.n) (r := cnt .r t.st.A)
                   (s := cnt .s t.st.A) (l := t.L.length))
  | remove t a hm =>
    have hr := cntDel .r hm
    have hs := cntDel .s hm
    rcases a with ⟨q,i,j⟩
    cases q <;> simp [bit] at hr hs <;>
      simp only [totals,List.length_cons] <;> rw [hr,hs]
    · exact .removeR
    · exact .removeS
  | admitLeftover t q i j hm =>
    have hl := lenDel hm
    cases q <;> simp [totals,cnt,bit] <;> rw [hl]
    · exact .admitR
    · exact .admitS
  | identify t u v hu hv hne =>
    cases hn : t.st.n with
    | zero => omega
    | succ k =>
      simpa [totals,hn,cntMap] using
        (Step.identify (n := k) (r := cnt .r t.st.A)
                       (s := cnt .s t.st.A) (l := t.L.length))

inductive Reach16 (G : Glue) : RSt → RSt → Nat → Prop where
  | nil (x) : Reach16 G x x 0
  | cons : Step16 G x y → Reach16 G y z k → Reach16 G x z (k+1)
inductive Run : Totals → Totals → Nat → Prop where
  | nil (x) : Run x x 0
  | cons : Step x y → Run y z k → Run x z (k+1)

theorem runMap {G : Glue} {x y k} (h : Reach16 G x y k) :
    Run (totals x) (totals y) k := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (stepMap h) ih

theorem notZero {G : Glue} {x y} (h : Step16 G x y) (hx : x.st.n = 1) :
    y.st.n ≠ 0 := by
  cases h <;> dsimp at * <;> omega

def single : RSt := ⟨⟨1,[]⟩,[]⟩
theorem strict (G : Glue) :
    Step (totals single) ⟨0,0,0,0⟩ ∧
    ¬ ∃ y, Step16 G single y ∧ totals y = ⟨0,0,0,0⟩ := by
  constructor
  · exact .identify
  · rintro ⟨y,h,e⟩
    exact notZero h rfl (congrArg Totals.n e)

end Records
end Rthree

#check Rthree.runApp
#print axioms Rthree.runApp
#check Rthree.runHist
#print axioms Rthree.runHist
#check Rthree.endpoints
#print axioms Rthree.endpoints
#check Rthree.uniqueTr
#print axioms Rthree.uniqueTr
#check Rthree.branching
#print axioms Rthree.branching
#check Rthree.occRun
#print axioms Rthree.occRun
#check Rthree.occInj
#print axioms Rthree.occInj
#check Rthree.freeEnc
#print axioms Rthree.freeEnc
#check Rthree.Records.partition
#print axioms Rthree.Records.partition
#check Rthree.Records.costs
#print axioms Rthree.Records.costs
#check Rthree.Records.cntMap
#print axioms Rthree.Records.cntMap
#check Rthree.Records.cntDel
#print axioms Rthree.Records.cntDel
#check Rthree.Records.lenDel
#print axioms Rthree.Records.lenDel
#check Rthree.Records.stepMap
#print axioms Rthree.Records.stepMap
#check Rthree.Records.runMap
#print axioms Rthree.Records.runMap
#check Rthree.Records.notZero
#print axioms Rthree.Records.notZero
#check Rthree.Records.strict
#print axioms Rthree.Records.strict
