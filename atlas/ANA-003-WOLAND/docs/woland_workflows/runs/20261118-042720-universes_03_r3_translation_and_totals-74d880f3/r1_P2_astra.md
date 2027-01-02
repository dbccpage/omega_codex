**Claim v1 (comparison classes fixed).** For total deterministic systems and commuting translations, equal encodings force equality of all endpoint state readouts on all translated histories, but not equality of the one-step words, their lengths, their proper-prefix core readouts, or their core effects on all same-core inputs. With the encoding free, even the encoded core at source count 1 need not agree in the append host. In the subclass with word-injective runs from each encoded state, equal encodings force equal translation functions. Independently, on **all** pair-record states, counting terms, the two tags, and leftover entries sends each detailed step to one aggregate step, preserving both stated quantities and the number of steps in runs. This is a forward map, not a step-lifting property for arbitrary aggregate steps out of the image.

**Small countermodels and proof.** Use two source states, with the only event sending both to `true`. Encode `false,true` as \(O,F\). Use letters \(0,1\), with this entire target table:

|state|0|1|measure|core|
|---|---|---|---:|---:|
| \(O\) | \(I\) | \(J\) |0|0|
| \(I\) | \(F\) | \(F\) |1|1|
| \(J\) | \(J\) | \(F\) |1|2|
| \(F\) | \(F\) | \(F\) |2|3|
| \(X\) | \(X\) | \(J\) |0|0|

Use constant words \(01\) and \(101\). Both finish at \(F\) from either encoded input. Their first proper nonempty prefixes from \(O\) reach \(I,J\); the whole words from \(X\) reach \(J,F\). No constant-measure step changes the core. For arbitrary systems, concatenation of runs and induction on the source list give the encoded final source state, explaining why no endpoint readout on the encoded input separates the translations. Injectivity from that input cancels the runs in the commuting equations, pointwise. In the append host this cancellation is left cancellation of a common list. In that very host, encoding \(n\) by \(n\) marks or by \(n+1\) marks gives distinct lists (even distinct lengths) at 1 with the same singleton translation word.

For the count map, deleting the first occurrence of a present item subtracts exactly that item's contribution, not the contribution of every equal item. Identification preserves *each* tag, not just the sum of the two counts; mapping the pairs preserves list length even at collisions. Its bounds imply the old term count is a successor. Thus identification uses aggregate `identify`, with no validity invariant needed. Partition of the atom list by tag proves both numerical identities. Composition gives the run statement. Conversely, one term and no entries already enables aggregate identification but has no distinct valid term indices. Also, with two terms and the single leftover \((0,0)\), a prescribed target with just the assertion \(r(1,1)\) and no leftovers has the right aggregate change for `admitR` but is not a detailed successor. The forgetfulness is about prescribed records as well as enabled counts; it does not imply that every aggregate move fails to lift.

**Replay scope.** The Rust file counts removal and leftover requests with repetition by list position, always executing *first-hit* deletion. It does not clip successors to the enumeration box. For identification the count test includes a symbolic evaluation: within a fixed \((n,u,v)\) it can use the input index \(w\) as the token for the unevaluated result `glue n u v w`. Interpreting the tokens by any table produces exactly the two mapped lists; totals and the two costs never inspect those tokens. The file also checks a concrete compacting glue. The universal proof below quantifies over the glue function itself. These are supplied replay files, not a report of local compiler runs.

```rust
type N = usize;
type P = (N,N);
type A = (N,N,N);
type C = [N;4];

fn inc(a:N,b:N)->N { a.checked_add(b).expect("add overflow") }
fn sub(a:N,b:N)->N { a.checked_sub(b).expect("sub underflow") }
fn mul(a:N,b:N)->N { a.checked_mul(b).expect("mul overflow") }

fn walk(mut x:N, w:&[N])->N {
    let table = [[1,2],[3,3],[2,3],[3,3],[4,2]];
    for &a in w { x=table[x][a]; }
    x
}
fn words(k:N)->Vec<Vec<N>> {
    let mut all=vec![vec![]];
    let mut level=vec![vec![]];
    for _ in 0..k {
        let mut next=Vec::new();
        for w in level {
            for a in 0..2 {
                let mut z=w.clone(); z.push(a); next.push(z);
            }
        }
        all.extend(next.iter().cloned()); level=next;
    }
    all
}
fn append(x:&[N],w:&[N])->Vec<N> {
    let mut y=x.to_vec();
    for &e in w { y.push(e); }
    y
}
#[test]
fn translations() {
    let a=[0,1]; let b=[1,0,1];
    let mu=[0,1,1,2,0]; let core=[0,1,2,3,0];
    for x in 0..5 {
        for e in 0..2 {
            let y=walk(x,&[e]);
            assert!(mu[x]<=mu[y] && (mu[x]!=mu[y] || core[x]==core[y]));
        }
    }
    assert_eq!((a.len(),b.len()),(2,3));
    assert_eq!((core[walk(0,&a[..1])],core[walk(0,&b[..1])]),(1,2));
    assert_eq!(core[4],core[0]);
    assert_eq!((core[walk(4,&a)],core[walk(4,&b)]),(2,3));
    for x in [0,3] {
        for k in 0..=4 {
            let expected=if k==0 {x} else {3};
            assert_eq!(walk(x,&a.repeat(k)),expected);
            assert_eq!(walk(x,&b.repeat(k)),expected);
        }
    }
    let ws=words(4);
    assert_eq!(ws.len(),31);
    for x in &ws { for u in &ws { for v in &ws {
        assert_eq!(append(x,u)==append(x,v),u==v);
    }}}
    assert_ne!(append(&[],&[0]),append(&[0],&[0]));
}

// Stack storage includes room for successors outside the box.
#[derive(Copy,Clone)]
struct Row<T:Copy,const K:usize> { a:[T;K], k:N }
impl<T:Copy+Default+Eq,const K:usize> Row<T,K> {
    fn empty()->Self { Self{a:[T::default();K],k:0} }
    fn items(&self)->&[T] { &self.a[..self.k] }
    fn cons(mut self,x:T)->Self {
        let j=inc(self.k,1); assert!(j<=K);
        self.a.copy_within(0..self.k,1);
        self.a[0]=x; self.k=j; self
    }
    fn del(mut self,x:T)->Self {
        let i=self.items().iter().position(|&y|y==x).expect("missing");
        self.a.copy_within(inc(i,1)..self.k,i);
        self.k=sub(self.k,1); self
    }
    fn map(mut self, f:impl Fn(T)->T)->Self {
        for x in &mut self.a[..self.k] { *x=f(*x); } self
    }
}
fn rows<T:Copy+Default+Eq,const K:usize>(alpha:&[T],depth:N)->Vec<Row<T,K>> {
    let mut all=vec![Row::empty()];
    let mut layer=all.clone();
    for _ in 0..depth {
        let mut next=Vec::new();
        for w in layer { for &a in alpha { next.push(w.cons(a)); } }
        all.extend_from_slice(&next); layer=next;
    }
    all
}
#[derive(Copy,Clone)]
struct St { n:N, a:Row<A,4>, l:Row<P,3> }
fn read(x:St)->C {
    let mut t=[x.n,0,0,x.l.k];
    for &(q,_,_) in x.a.items() {
        let i=inc(1,q); t[i]=inc(t[i],1);
    }
    assert_eq!(inc(inc(inc(t[0],t[1]),t[2]),mul(2,t[3])),
               inc(inc(x.n,x.a.k),mul(2,x.l.k)));
    assert_eq!(inc(inc(t[1],t[2]),t[3]),inc(x.a.k,x.l.k));
    t
}
fn related([n,r,s,l]:C,t:C)->bool {
    t==[inc(n,1),r,s,l] || t==[n,inc(r,1),s,l] ||
    t==[n,r,inc(s,1),l] ||
    (r!=0 && t==[n,sub(r,1),s,inc(l,1)]) ||
    (s!=0 && t==[n,r,sub(s,1),inc(l,1)]) ||
    (l!=0 && (t==[n,inc(r,1),s,sub(l,1)] || t==[n,r,inc(s,1),sub(l,1)])) ||
    (n!=0 && t==[sub(n,1),r,s,l])
}
fn verify(src:C,y:St) {
    let mut t=read(y);
    assert!(related(src,t));
    t[0]=inc(src[0],2);
    assert!(!related(src,t));
}
fn ident(x:St,f:impl Fn(N)->N)->St {
    St{n:sub(x.n,1),a:x.a.map(|(q,i,j)|(q,f(i),f(j))),
       l:x.l.map(|(i,j)|(f(i),f(j)))}
}
#[test]
fn records() {
    let mut atoms=Vec::new(); let mut pairs=Vec::new();
    for i in 0..3 { for j in 0..3 {
        pairs.push((i,j)); for q in 0..2 {atoms.push((q,i,j));}
    }}
    let aa=rows::<A,4>(&atoms,3);
    let ll=rows::<P,3>(&pairs,2);
    assert_eq!((aa.len(),ll.len()),(6175,91));
    let mut hits=[0;5];
    for n in 0..=3 { for &a in &aa { for &l in &ll {
        let x=St{n,a,l}; let src=read(x);
        let mut see=|i:usize,y:St| { verify(src,y); hits[i]=inc(hits[i],1); };
        see(0,St{n:inc(n,1),..x});
        for &b in &atoms {
            if b.1<n && b.2<n {see(1,St{a:a.cons(b),..x});}
        }
        for &b in a.items() {
            see(2,St{a:a.del(b),l:l.cons((b.1,b.2)),..x});
        }
        for &p in l.items() { for q in 0..2 {
            see(3,St{a:a.cons((q,p.0,p.1)),l:l.del(p),..x});
        }}
        for u in 0..n { for v in 0..n { if u!=v {
            let symbolic=ident(x,|w|w);
            see(4,symbolic);
            // Merge v into u, then close the gap at v for valid indices.
            let compact=|w:N| {
                let j=if w==v {u} else {w};
                if j<n && v<j {sub(j,1)} else {j}
            };
            verify(src,ident(x,compact));
        }}}
    }}}
    assert_eq!(hits,[2247700,15733900,6610968,8447400,4495400]);
    assert!(related([1,0,0,0],[0,0,0,0]));
    assert!(!related([0,0,0,0],[0,0,0,0]));
}
```

```lean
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
```

**Terms and proposed retirements.** `OWE-34`: retire by separating the fixed-encoding endpoint theorem, the failures for richer observations, the free-encoding example, and the sufficient injectivity condition (not claimed necessary). `OWE-35`: retire by the all-states forward step and cost theorems, not by assuming a converse or equating records with counts. The finite census is separate bounded evidence for replay. No repository edits are required.

**statement500:** Equal encodings agree on translated endpoints, not necessarily on word length, intermediate cores, or same-core replay. Append runs cancel, so image run-injectivity suffices for unique words; free encodings can differ in core. Counting tags and leftover entries preserves every record step, both costs, and run length, but need not lift aggregate steps back.

```json
{"verdict":"ESTABLISHED","claim_version":"v1","narrowing":null,"scope":"R3 total deterministic commuting translations at the three specified comparison levels; all pair-record states, five detailed step constructors, and finite runs counted into the eight-constructor aggregate relation","counterexample":null,"lean_theorems":["Rthree.runApp","Rthree.runHist","Rthree.endpoints","Rthree.uniqueTr","Rthree.branching","Rthree.occRun","Rthree.occInj","Rthree.freeEnc","Rthree.Records.partition","Rthree.Records.costs","Rthree.Records.cntMap","Rthree.Records.cntDel","Rthree.Records.lenDel","Rthree.Records.stepMap","Rthree.Records.runMap","Rthree.Records.notZero","Rthree.Records.strict"],"terms":["Fixed encoding and commuting runs for endpoint equality","Monotone branching host; replay input off the image with equal initial core","Word-injectivity only from encoded states for conditional uniqueness","First-hit deletion of a present item; two tags; identification maps both lists without deduplication","Forward step preservation only; no record validity assumption","Bounded Rust census is distinct from universal core statements"],"blockers":[],"statement500":"Equal encodings agree on translated endpoints, not necessarily on word length, intermediate cores, or same-core replay. Append runs cancel, so image run-injectivity suffices for unique words; free encodings can differ in core. Counting tags and leftover entries preserves every record step, both costs, and run length, but need not lift aggregate steps back."}
```