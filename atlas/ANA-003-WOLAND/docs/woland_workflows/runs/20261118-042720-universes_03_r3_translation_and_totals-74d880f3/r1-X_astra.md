**Claim v1 — proposed mathematical answer: yes to the forward map, no to unconditional list uniqueness. Checked retirement is pending for both obligations.**

For total deterministic \(g,f\), quantify over all simulations, source states, events, finite histories, and endpoint readouts in v1. Equality of encodings implies equality of all translated endpoint readouts. It does not imply equality of one-step words, their lengths, their proper-prefix core readouts, or their final cores on replay from all same-core inputs. Without equality of encodings, the occurrence host need not give equal encoded cores at source state \(1\). Within the subclass with run-injectivity from each encoded state, equality of encodings implies equality of translation functions.

For every pair-record state \(x\), let \(T(x)=(x.st.n,\#r,\#s,|x.L|)\), counting occurrences, not distinct entries. For every `Step16 x y`, `Step (T x) (T y)` holds. Both specified costs agree at every state, and every record run of length \(k\) maps to an aggregate run of length \(k\). Neither reflection between prescribed records nor lifting every enabled aggregate step from a prescribed record follows.

### Proof and correspondence to the frozen terms

For `OWE-34`, split a run on a concatenation at the end of the first word. Induction on the source history, using `comm` at its first event, gives the encoded final source state. This proves the readout statement without any host monotonicity hypothesis. For uniqueness, fix \(s,e\). The two translated words run from the same encoded input to the same encoded successor; run-injectivity at that input gives equality of the words. Function extensionality gives equality of `tr`.

Here is the finite host used below. The two source states encode as \(O,F\); the single source event sends both to the state encoded as \(F\).

| Target state | Event 0 | Event 1 | Measure | Core |
|---|---|---|---:|---:|
| \(O\) | \(I\) | \(J\) | 0 | 0 |
| \(I\) | \(F\) | \(F\) | 1 | 1 |
| \(J\) | \(J\) | \(F\) | 1 | 2 |
| \(F\) | \(F\) | \(F\) | 2 | 3 |
| \(X\) | \(X\) | \(J\) | 0 | 0 |

Use words \(01\) and \(101\) at both source states. Both commute. Their first letters from \(O\) reach different cores; the complete words from \(X\) reach \(J,F\), respectively. The table checks both host laws: every step either stays put or strictly increases the measure. In the occurrence host a run appends its word, so left cancellation gives the required injectivity. Appending one mark per successor versus two gives encodings with different list cores at \(1\).

For `OWE-35`, the correspondence used in the proof is as follows:

- In `R3`, `Sim` has the three DER-127 fields in the stated order, `run` is left fold, and `trHist` concatenates at the **updated source state**. `occStep` appends a singleton, with length as measure and the word as core.
- The record representation sends a frozen tuple \(\langle\langle n,A\rangle,L\rangle\) to the tuple with the same fields, copying lists in order and copying each tag and coordinate. The aggregate representation copies the four naturals in order. Inverses on these data read the same fields back. `del` compares the whole item and removes only its first hit.
- Instantiate the Lean parameter `G` by the frozen `glue`. Under the field correspondence, `addTerm` copies the lists, `addAssertion` copies both bounds and prepends the atom, `remove` copies the membership witness and records the ordered pair, and `admitLeftover` copies the pair-membership witness and the chosen tag. `identify` copies both bounds and the disequality, maps **each coordinate in both lists** by `G n u v`, and subtracts one term. This term-by-term substitution does not require a law about `G`, even at out-of-range coordinates. The eight aggregate constructors below copy the eight count patterns of v1. Zero-step and cons correspond to zero-step and cons, with the same index.

Thus at the level of the **displayed specification**, the use of a parameter for glue is a generalization with the required specialization, not a change of claim. This dictionary is not a machine-checked comparison against repository files.

The two tag counts partition the atom list. Deleting a present item subtracts exactly its weight for *any* additive item count, including the constant weight one. Thus `remove` trades one occurrence of the correct tag for one leftover; `admitLeftover` trades in the other direction. The two addition cases increment their indicated counts. For `identify`, the term count is positive, each mapped atom retains its tag, and mapping the leftover list preserves length even when pairs become equal. This gives exactly aggregate `identify`. The partition gives both cost equalities, and induction on the run gives the length-preserving map.

There are two distinct failures of converse. From **any** one-term preimage, aggregate `identify` to zero cannot lift: the record rule needs two distinct valid indices. This includes malformed preimages and the reachable one-term empty-list state. For a prescribed-pair failure, take two terms, no atoms, and two leftovers \((0,0),(0,0)\). A target with atom \(r(0,0)\) and sole leftover \((1,1)\) has the totals of an `admitR` successor but is not a record successor. Both records are reachable: after adding two terms, add and remove \(r(0,0)\) twice for the first; add and remove \(r(1,1)\), then add \(r(0,0)\), for the second.

### Bounded replay file

The census counts enabled constructor **arguments** once (not once per proof of membership), with ordered identification indices and no bound on successors. Its expected per-kind counts are \(2{,}247{,}700,\ 15{,}733{,}900,\ 6{,}257{,}160,\ 8{,}002{,}800,\ 4{,}495{,}400\). For example, for a particular atom the number of lists containing it is \(6175-(1+17+17^2+17^3)=955\); this explains why the removal count is \(18\cdot955\cdot91\cdot4\) even with duplicates.

The exact `identify` **expression** is replayed using distinct terms for a literal and an application of `glue`. The oracle compares whole ordered lists, not just counts. Numeric evaluation is separate: `DER144_GLUE_TABLE`, if supplied when compiling, is a comma-separated list of 24 naturals in increasing lexicographic \((n,u,v,w)\) order for \(n\le3,\ u,v<n,\ u\ne v,\ w\le2\). These are all the needed calls. Without that input, the numeric check uses distinct diagnostic values; those values are **not** asserted to be the repository glue table.

```rust
type N = usize;
type P<T> = (T, T);
type A<T> = (N, T, T);
type C = [N; 4];

fn add(a: N, b: N) -> N { a.checked_add(b).expect("add overflow") }
fn sub(a: N, b: N) -> N { a.checked_sub(b).expect("sub underflow") }
fn mul(a: N, b: N) -> N { a.checked_mul(b).expect("mul overflow") }

fn words<T: Copy>(alphabet: &[T], bound: u32) -> Vec<Vec<T>> {
    let mut level = vec![vec![]];
    let mut all = level.clone();
    for _ in 0..usize::try_from(bound).expect("bound overflow") {
        let mut layer = Vec::with_capacity(mul(level.len(), alphabet.len()));
        for w in &level {
            for &a in alphabet {
                let mut v = w.clone();
                v.push(a);
                layer.push(v);
            }
        }
        all.extend(layer.iter().cloned());
        level = layer;
    }
    all
}

fn walk(mut x: N, w: &[N]) -> N {
    let f = [[1,2], [3,3], [2,3], [3,3], [4,2]];
    for &a in w { x = f[x][a]; }
    x
}
fn append<T: Copy>(x: &[T], y: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(add(x.len(), y.len()));
    out.extend_from_slice(x);
    out.extend_from_slice(y);
    out
}
fn code(e: N) -> [N; 2] {
    match e { 0 => [0,1], 1 => [1,0], _ => panic!("not binary") }
}
fn encode(s: &[N]) -> Vec<N> {
    let mut out = Vec::with_capacity(mul(2,s.len()));
    for &e in s { out.extend_from_slice(&code(e)); }
    out
}
// A second total selector for this encoding and append source step.
fn by_suffix(s: &[N], e: N) -> Vec<N> {
    let target = encode(&append(s, &[e]));
    target.strip_prefix(encode(s).as_slice()).expect("bad encoding").to_vec()
}

#[test]
fn checked_translations() {
    let mu = [0,1,1,2,0];
    let core = [0,1,2,3,0];
    let a = [0,1];
    let b = [1,0,1];
    for x in 0..5 {
        for e in 0..2 {
            let y = walk(x, &[e]);
            assert!(mu[x] <= mu[y] && (mu[x] != mu[y] || core[x] == core[y]));
        }
    }
    assert_eq!((a.len(),b.len()), (2,3));
    assert_eq!((core[walk(0,&a[..1])],core[walk(0,&b[..1])]), (1,2));
    assert_eq!(core[4],core[0]);
    assert_eq!((core[walk(4,&a)],core[walk(4,&b)]), (2,3));
    for x in [0,3] {
        let (mut i,mut j) = (x,x);
        for k in 0..=4 {
            assert_eq!((i,j), if k == 0 {(x,x)} else {(3,3)});
            i = walk(i,&a);
            j = walk(j,&b);
        }
    }

    let ws = words(&[0usize,1],4);
    assert_eq!(ws.len(),31);
    let mut comparisons = 0;
    let mut equal = 0;
    for x in &ws { for u in &ws { for v in &ws {
        let same = append(x,u) == append(x,v);
        assert_eq!(same,u == v);
        comparisons = add(comparisons,1);
        if same { equal = add(equal,1); }
    }}}
    assert_eq!((comparisons,equal),(29791,961));

    // Fixed encoding, two commuting selectors, and an exhaustive rival-word
    // check against the *prescribed successor*, not just cancellation.
    let mut instances = 0;
    for s in &ws {
        for e in 0..2 {
            let x = encode(s);
            let y = encode(&append(s,&[e]));
            let first = code(e).to_vec();
            let second = by_suffix(s,e);
            assert_eq!(append(&x,&first),y);
            assert_eq!(append(&x,&second),y);
            let mut hits = 0;
            for w in &ws {
                if append(&x,w) == y {
                    hits = add(hits,1);
                    assert_eq!(w,&first);
                    assert_eq!(w,&second);
                }
            }
            assert_eq!(hits,1);
            instances = add(instances,1);
        }
    }
    assert_eq!(instances,62);
    for h in &ws {
        let (mut s,mut i,mut j) = (Vec::new(),Vec::new(),Vec::new());
        for &e in h {
            i.extend_from_slice(&code(e));
            j.extend_from_slice(&by_suffix(&s,e));
            s.push(e);
        }
        assert_eq!(i,encode(h));
        assert_eq!(j,i);
    }
    let (mut one,mut two) = (Vec::new(),Vec::new());
    for k in 0..=4 {
        assert_eq!(one,vec![0usize;k]);
        assert_eq!(two,vec![0usize;mul(2,k)]);
        if k == 1 { assert_ne!(one,two); }
        one = append(&one,&[0]);
        two = append(&two,&[0,0]);
    }
}

fn cons<T: Copy>(a: T, xs: &[T]) -> Vec<T> { append(&[a],xs) }
fn del<T: Copy + Eq>(a: T, xs: &[T]) -> Vec<T> {
    let i = xs.iter().position(|&b| a == b).expect("missing");
    append(&xs[..i],&xs[add(i,1)..])
}

fn read<T>(n: N, a: &[A<T>], l: &[P<T>]) -> C {
    let mut t = [n,0,0,l.len()];
    for (q,_,_) in a {
        assert!(*q < 2);
        let i = add(1,*q);
        t[i] = add(t[i],1);
    }
    assert_eq!(add(add(add(t[0],t[1]),t[2]),mul(2,t[3])),
               add(add(n,a.len()),mul(2,l.len())));
    assert_eq!(add(add(t[1],t[2]),t[3]),add(a.len(),l.len()));
    t
}
fn step([n,r,s,l]: C, t: C) -> bool {
    t == [add(n,1),r,s,l] || t == [n,add(r,1),s,l] ||
    t == [n,r,add(s,1),l] ||
    (r != 0 && t == [n,sub(r,1),s,add(l,1)]) ||
    (s != 0 && t == [n,r,sub(s,1),add(l,1)]) ||
    (l != 0 && (t == [n,add(r,1),s,sub(l,1)] ||
                t == [n,r,add(s,1),sub(l,1)])) ||
    (n != 0 && t == [sub(n,1),r,s,l])
}
fn check(x: C, y: C, expected: C) {
    assert_eq!(y,expected);
    assert!(step(x,y));
    for i in 0..4 {
        let mut bad = y;
        bad[i] = add(x[i],2);
        assert!(!step(x,bad));
    }
}

#[derive(Debug,Copy,Clone,PartialEq,Eq)]
enum Expr { Literal(N), Call(N,N,N,N) }
type Table = [[[[N;3];3];3];4];
fn table() -> Table {
    let given: Option<Vec<N>> = option_env!("DER144_GLUE_TABLE").map(|s|
        s.split(',').map(|v| v.trim().parse::<N>().expect("table entry")).collect());
    if let Some(ref z) = given { assert_eq!(z.len(),24); }
    let mut t = [[[[0;3];3];3];4];
    let mut k = 0;
    for n in 0..=3 { for u in 0..n { for v in 0..n {
        if u != v { for w in 0..3 {
            t[n][u][v][w] = given.as_ref().map_or_else(|| add(3,k), |z| z[k]);
            k = add(k,1);
        }}
    }}}
    assert_eq!(k,24);
    t
}
fn eval(t: &Table, e: Expr) -> N {
    match e { Expr::Literal(w) => w, Expr::Call(n,u,v,w) => t[n][u][v][w] }
}
fn identify(n: N,u: N,v: N,a: &[A<N>],l: &[P<N>])
    -> (N,Vec<A<Expr>>,Vec<P<Expr>>) {
    assert!(u < n && v < n && u != v);
    let f = |w| Expr::Call(n,u,v,w);
    (sub(n,1), a.iter().map(|&(q,i,j)| (q,f(i),f(j))).collect(),
     l.iter().map(|&(i,j)| (f(i),f(j))).collect())
}
fn check_ident(t: &Table,n: N,u: N,v: N,a: &[A<N>],l: &[P<N>],x: C) {
    let (m,b,k) = identify(n,u,v,a,l);
    let expected = [sub(n,1),x[1],x[2],x[3]];
    assert_eq!((b.len(),k.len()),(a.len(),l.len()));
    for (&(q,i,j), &(tag,left,right)) in a.iter().zip(&b) {
        assert_eq!((tag,left,right),(q,Expr::Call(n,u,v,i),Expr::Call(n,u,v,j)));
        assert_ne!(left,Expr::Literal(i));
        assert_eq!((eval(t,left),eval(t,right)),(t[n][u][v][i],t[n][u][v][j]));
    }
    for (&(i,j), &(left,right)) in l.iter().zip(&k) {
        assert_eq!((left,right),(Expr::Call(n,u,v,i),Expr::Call(n,u,v,j)));
        assert_ne!(right,Expr::Literal(j));
        assert_eq!((eval(t,left),eval(t,right)),(t[n][u][v][i],t[n][u][v][j]));
    }
    check(x,read(m,&b,&k),expected);
}

#[test]
fn checked_controls() {
    assert_eq!(del(1,&[1,0,1]),vec![0,1]);
    let x = [2,1,0,1];
    assert!(step(x,[2,0,0,2]));
    assert!(!step(x,[2,0,0,1])); // removed tag without recording pair
    assert!(!step(x,[2,1,0,2])); // pair without removal
    assert!(step(x,[2,1,1,0]));
    assert!(!step(x,[2,1,0,0])); // consumed pair without tag
    assert!(!step(x,[2,2,1,0])); // two tags for one pair
    let empty = [0;4];
    for n in 0..=1 { for r in 0..=1 { for s in 0..=1 { for l in 0..=1 {
        let t = [n,r,s,l];
        assert_eq!(step(empty,t), [[1,0,0,0],[0,1,0,0],[0,0,1,0]].contains(&t));
    }}}}
}
#[test]
fn checked_records() {
    let mut atoms = Vec::new();
    let mut pairs = Vec::new();
    for i in 0..3 { for j in 0..3 {
        pairs.push((i,j));
        for q in 0..2 { atoms.push((q,i,j)); }
    }}
    let aa = words(&atoms,3);
    let ll = words(&pairs,2);
    let t = table();
    assert_eq!((aa.len(),ll.len()),(6175,91));
    let mut hits = [0;5];
    for n in 0..=3 { for a in &aa { for l in &ll {
        let x = read(n,a,l);
        let [_,r,s,p] = x;
        check(x,read(add(n,1),a,l),[add(n,1),r,s,p]);
        hits[0] = add(hits[0],1);
        for &b in &atoms {
            if b.1 < n && b.2 < n {
                let mut y = x;
                let j = add(1,b.0);
                y[j] = add(y[j],1);
                check(x,read(n,&cons(b,a),l),y);
                hits[1] = add(hits[1],1);
            }
        }
        for (i,&b) in a.iter().enumerate() {
            if a[..i].contains(&b) { continue; }
            let mut y = x;
            let j = add(1,b.0);
            y[j] = sub(y[j],1);
            y[3] = add(p,1);
            check(x,read(n,&del(b,a),&cons((b.1,b.2),l)),y);
            hits[2] = add(hits[2],1);
        }
        for (i,&h) in l.iter().enumerate() {
            if l[..i].contains(&h) { continue; }
            for q in 0..2 {
                let mut y = x;
                let j = add(1,q);
                y[j] = add(y[j],1);
                y[3] = sub(p,1);
                check(x,read(n,&cons((q,h.0,h.1),a),&del(h,l)),y);
                hits[3] = add(hits[3],1);
            }
        }
        for u in 0..n { for v in 0..n {
            if u != v {
                check_ident(&t,n,u,v,a,l,x);
                hits[4] = add(hits[4],1);
            }
        }}
    }}}
    assert_eq!(hits,[2247700,15733900,6257160,8002800,4495400]);
    assert_eq!(hits.into_iter().fold(0,add),36736960);
}
```

### Standalone core file

```lean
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
```

**Retirement verdicts.** `OWE-34`: the proof gives the three requested comparisons; **hold checked retirement** pending replay and correspondence review. `OWE-35`: the proof gives an all-states forward homomorphism, not a converse; **hold checked retirement** on the same terms. Neither revised file was executed here. There is no selected-declaration axiom report and no independently verified repository correspondence. The pending status is not an in-domain counterexample. No files in `dag/` or `lean4/` were modified.

**statement500:** Equal encodings give equal translated endpoints, but lengths, intermediate cores, and same-core replay can differ. Free occurrence encodings can differ in core. Run-injectivity on the encoded image gives unique words. Counting tags and leftovers preserves every record step, both costs, and run length, but does not reflect steps.

```json
{
  "verdict": "UNKNOWN",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "DER-14202, R3: all three v1 translation comparisons; every Step16 on all record states and every finite Reach16, with exact potential and mass and strict aggregate coarseness. Requested census: histories through length 4, n through 3, coordinates through 2, atom lists through length 3, leftover lists through length 2.",
  "counterexample": null,
  "lean_theorems": ["R3.runApp","R3.runHist","R3.endpoints","R3.uniqueTr","R3.branchHost","R3.branch","R3.branching","R3.occHost","R3.occRun","R3.occInj","R3.occUnique","R3.occSim","R3.freeEnc","R3.tallyDel","R3.tallyOnes","R3.lenDel","R3.partition","R3.cntMap","R3.totalsEmpty","R3.costs","R3.stepMap","R3.runMap","R3.notZero","R3.oneGap","R3.reachableOneGap","R3.memDel","R3.shrinkMem","R3.pairGap","R3.fromTwo","R3.pairReachable"],
  "terms": ["OWE-34: commutation and a common encoding for endpoints; run-injectivity only from encoded states for unique selection.","OWE-35: count occurrences, delete the first hit, preserve tags under coordinate mapping, and map both lists without deduplication. No reachability or validity premise.","Specialize G to the named glue. Symbolic call comparison is distinct from replay with independently sourced numeric glue values."],
  "blockers": ["Revised Rust and Lean files not executed; no census pass or Lean 4.33.0 elaboration result.","No selected-declaration axiom audit.","Independent correspondence review against DER-127, DER-144 and DER-70, including the occurrence host and numeric glue specialization, is outstanding."],
  "statement500": "Equal encodings give equal translated endpoints, but lengths, intermediate cores, and same-core replay can differ. Free occurrence encodings can differ in core. Run-injectivity on the encoded image gives unique words. Counting tags and leftovers preserves every record step, both costs, and run length, but does not reflect steps."
}
```