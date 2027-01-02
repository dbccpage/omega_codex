## Frozen statement and direct proof

**Claim `v1`.** For total deterministic step systems, commuting translations with the same encoding agree on every endpoint readout of every finite source history. They need not agree on the event list, its length, a proper-prefix core readout, or the core obtained by replay from an off-image state with the same initial core. Without fixing the encoding, even two simulations of successor into the occurrence host can disagree on the core at source state `1`. Run-injectivity from the encoded image is sufficient for uniqueness of the translation. Separately, on **all** record states and all five `Step16` constructors, `totals` preserves one step, potential, and mass, and therefore preserves the length of every finite run. It does not reflect aggregate steps.

**A.** Induct on the source history. For a cons, split the translated target run at the end of the first translated list, then apply the commuting equation and the induction hypothesis. Thus both endpoint states equal the encoding of the same source endpoint. For uniqueness, apply run-injectivity to the two commuting equations at each `(s,e)`; their starting and ending states are identical.

For non-uniqueness, use source states `false` and `true`, with every step ending at `true`. Encode them by `start` and `finish`. The two lists at `false` follow these routes:
\[
\text{start}\xrightarrow{a}\text{left}\xrightarrow{t}\text{finish},
\qquad
\text{start}\xrightarrow{b}\text{right}\xrightarrow{t}\text{extra}\xrightarrow{t}\text{finish}.
\]
Both lists at `true` are empty. An off-image state `off` has the same core as `start`, but events `a` and `b` send it to distinct terminal states `offA` and `offB`. All unspecified steps are self-loops. Give `start, off` height 0, `left, right, offA, offB` height 1, `extra` height 2, and `finish` height 3. Every non-loop raises height; take all cores distinct except those of `start` and `off`. This gives both fixed-encoding countermodels in one host.

In the occurrence host, running a list appends it to the current word, so left cancellation proves run-injectivity. For the unfixed-encoding comparison, append one tick per successor in one simulation and two ticks in the other, starting both at the empty word. Their cores already differ at `1`.

**B.** The two relation counts partition the atom list. First-hit deletion of a present item subtracts exactly its contribution, even when that item occurs more than once. The five record constructors consequently act on totals as follows:

| Record step | Aggregate effect |
|---|---|
| `addTerm` | Increase the term count |
| `addAssertion` | Increase the count of the assertion’s relation |
| `remove` | Decrease that relation count and increase the leftover count |
| `admitLeftover` | Increase the chosen relation count and decrease the leftover count |
| `identify` | Decrease the term count; leave all three other counts unchanged |

For `identify`, the two distinct in-range indices imply there are at least two terms. Mapping `Atom.mapT` preserves relation tags, and mapping `pairGlue` preserves list length. No property of the numerical value returned by `glue` is needed. The count partition gives both measure equalities, and induction on a record run gives the length-preserving lift.

The aggregate `identify` from one term to zero has no record lift from **any** one-term preimage, including the reachable state with no atoms or leftovers and malformed preimages. There is also a gap on pair-multiplicity fibres: from two copies of `(0,0)` and no atoms at term count 2, the aggregate `admitR` allows the totals of the state with atom `r(0,0)` and sole leftover `(1,1)`. No record step can make that change. Both record states are reachable: after adding two terms, recycle `r(0,0)` twice for the first state; for the second, recycle `r(1,1)` once and then add `r(0,0)`.

## Bounded replay artifact

The census uses coordinates `0..=2` for both atoms and leftovers, with no well-formedness filter on starting states. It counts each enabled constructor argument tuple once: duplicate occurrences do not duplicate first-hit deletion, and identification arguments are ordered. The expected counts are **2,247,700 starting states** and **36,736,960 transitions**, with one rejected mutation per generated transition. The glue implementation in the census redirects `v` to `u` and then renumbers after removing `v`; the proof works for any glue function of the stated type. Neither artifact below was executed in this response.

```rust
fn add(x: usize, y: usize) -> usize {
    x.checked_add(y).expect("addition overflow")
}
fn sub(x: usize, y: usize) -> usize {
    x.checked_sub(y).expect("subtraction underflow")
}
fn mul(x: usize, y: usize) -> usize {
    x.checked_mul(y).expect("multiplication overflow")
}
fn next(x: usize, y: usize) -> bool {
    add(x, 1) == y
}

fn words<T: Copy>(alphabet: &[T], bound: u8) -> Vec<Vec<T>> {
    let bound = usize::try_from(bound).expect("bound does not fit");
    let mut all = vec![Vec::new()];
    let mut level = vec![Vec::new()];
    for _ in 0..bound {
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Point { Start, Left, Right, Extra, Finish, Off, OffA, OffB }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Event { A, B, T }

fn host(x: Point, e: Event) -> Point {
    use Event::*;
    use Point::*;
    match (x, e) {
        (Start, A) => Left,
        (Start, B) => Right,
        (Off, A) => OffA,
        (Off, B) => OffB,
        (Left, T) => Finish,
        (Right, T) => Extra,
        (Extra, T) => Finish,
        _ => x,
    }
}
fn height(x: Point) -> usize {
    use Point::*;
    match x {
        Start | Off => 0,
        Left | Right | OffA | OffB => 1,
        Extra => 2,
        Finish => 3,
    }
}
fn core(x: Point) -> usize {
    use Point::*;
    match x {
        Start | Off => 0,
        Left => 1,
        Right => 2,
        Extra => 3,
        Finish => 4,
        OffA => 5,
        OffB => 6,
    }
}
fn enc(s: bool) -> Point {
    if s { Point::Finish } else { Point::Start }
}
fn tr(second: bool, s: bool) -> &'static [Event] {
    if s { &[] }
    else if second { &[Event::B, Event::T, Event::T] }
    else { &[Event::A, Event::T] }
}
fn replay(x: Point, w: &[Event]) -> Point {
    w.iter().copied().fold(x, host)
}
fn tr_hist(second: bool, s: bool, history: &[()]) -> Vec<Event> {
    let mut w = Vec::new();
    let mut state = s;
    for _ in history {
        w.extend_from_slice(tr(second, state));
        state = true;
    }
    w
}
fn occ_replay(x: &[u8], w: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(add(x.len(), w.len()));
    out.extend_from_slice(x);
    for &e in w { out.push(e); }
    out
}

#[test]
fn checked_translation_and_occurrence() {
    use Event::*;
    use Point::*;
    let points = [Start, Left, Right, Extra, Finish, Off, OffA, OffB];
    let mut host_cases = 0;
    for x in points {
        for e in [A, B, T] {
            let y = host(x, e);
            assert!(height(x) <= height(y));
            if height(x) == height(y) { assert_eq!(core(x), core(y)); }
            host_cases = add(host_cases, 1);
        }
    }
    assert_eq!(host_cases, 24);
    assert_eq!(tr(false, false), &[A, T]);
    assert_eq!(tr(true, false), &[B, T, T]);
    assert_eq!((tr(false, false).len(), tr(true, false).len()), (2, 3));
    assert_eq!((core(replay(Start, &[A])), core(replay(Start, &[B]))), (1, 2));
    assert_eq!(core(Off), core(Start));
    assert_ne!(Off, enc(false));
    assert_ne!(Off, enc(true));
    assert_eq!(
        (core(replay(Off, tr(false, false))), core(replay(Off, tr(true, false)))),
        (5, 6)
    );
    let histories = words(&[()], 4);
    assert_eq!(histories.len(), 5);
    let mut endpoint_cases = 0;
    for s in [false, true] {
        for h in &histories {
            let expected = enc(s || !h.is_empty());
            for second in [false, true] {
                assert_eq!(replay(enc(s), &tr_hist(second, s, h)), expected);
                endpoint_cases = add(endpoint_cases, 1);
            }
        }
    }
    assert_eq!(endpoint_cases, 20);

    let binary = words(&[0u8, 1u8], 4);
    assert_eq!(binary.len(), 31);
    let mut comparisons = 0;
    let mut equal = 0;
    for x in &binary {
        for a in &binary {
            let xa = occ_replay(x, a);
            for b in &binary {
                let eq = xa == occ_replay(x, b);
                assert_eq!(eq, a == b);
                comparisons = add(comparisons, 1);
                if eq { equal = add(equal, 1); }
            }
        }
    }
    assert_eq!(comparisons, 29_791);
    assert_eq!(equal, 961);

    let mut one = Vec::new();
    let mut two = Vec::new();
    for h in &histories {
        assert_eq!(one, vec![0u8; h.len()]);
        assert_eq!(two, vec![0u8; mul(2, h.len())]);
        if h.len() == 1 { assert_ne!(one, two); }
        one = occ_replay(&one, &[0]);
        two = occ_replay(&two, &[0, 0]);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rel { R, S }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Atom { q: Rel, x: usize, y: usize }
type Pair = (usize, usize);
const DUMMY: Atom = Atom { q: Rel::R, x: 0, y: 0 };

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Totals { n: usize, r: usize, s: usize, l: usize }

fn measured(n: usize, a: &[Atom], l: &[Pair]) -> Totals {
    let mut t = Totals { n, r: 0, s: 0, l: l.len() };
    for atom in a {
        match atom.q {
            Rel::R => t.r = add(t.r, 1),
            Rel::S => t.s = add(t.s, 1),
        }
    }
    assert_eq!(add(add(t.n, add(t.r, t.s)), mul(2, t.l)),
               add(add(n, a.len()), mul(2, l.len())));
    assert_eq!(add(add(t.r, t.s), t.l), add(a.len(), l.len()));
    t
}

fn count_step(x: Totals, y: Totals) -> bool {
    let same_rs = x.r == y.r && x.s == y.s;
    if x.n != y.n {
        return same_rs && x.l == y.l && (next(x.n, y.n) || next(y.n, x.n));
    }
    let up = (next(x.r, y.r) && x.s == y.s) || (next(x.s, y.s) && x.r == y.r);
    let down = (next(y.r, x.r) && x.s == y.s) || (next(y.s, x.s) && x.r == y.r);
    (up && x.l == y.l) || (down && next(x.l, y.l)) || (up && next(y.l, x.l))
}

fn check_transition(x: Totals, n: usize, a: &[Atom], l: &[Pair], seen: &mut usize) {
    let y = measured(n, a, l);
    assert!(count_step(x, y), "{x:?} -> {y:?}");
    let mutant = Totals { n: add(y.n, 3), ..y };
    assert!(!count_step(x, mutant), "{x:?} -> {mutant:?}");
    *seen = add(*seen, 1);
}

fn prepend<T: Copy>(x: T, xs: &[T], out: &mut [T]) -> usize {
    let len = add(xs.len(), 1);
    out[0] = x;
    out[1..len].copy_from_slice(xs);
    len
}
fn delete<T: Copy + Eq>(x: T, xs: &[T], out: &mut [T]) -> usize {
    let i = xs.iter().position(|&y| x == y).expect("first hit required");
    let len = sub(xs.len(), 1);
    out[..i].copy_from_slice(&xs[..i]);
    out[i..len].copy_from_slice(&xs[add(i, 1)..]);
    len
}
fn glue(n: usize, u: usize, v: usize, w: usize) -> usize {
    assert!(u < n && v < n && u != v);
    let z = if w == v { u } else { w };
    if z > v { sub(z, 1) } else { z }
}

#[test]
fn checked_record_census() {
    let mut pairs = Vec::new();
    let mut atoms = Vec::new();
    for x in 0..=2 {
        for y in 0..=2 {
            pairs.push((x, y));
            for q in [Rel::R, Rel::S] { atoms.push(Atom { q, x, y }); }
        }
    }
    let atom_lists = words(&atoms, 3);
    let pair_lists = words(&pairs, 2);
    assert_eq!((atom_lists.len(), pair_lists.len()), (6175, 91));
    let mut states = 0;
    let mut seen = [0; 5];
    for n in 0..=3 {
        for a in &atom_lists {
            for l in &pair_lists {
                states = add(states, 1);
                let x = measured(n, a, l);
                let mut aa = [DUMMY; 4];
                let mut ll = [(0, 0); 3];
                check_transition(x, add(n, 1), a, l, &mut seen[0]);
                for &atom in &atoms {
                    if atom.x < n && atom.y < n {
                        let na = prepend(atom, a, &mut aa);
                        check_transition(x, n, &aa[..na], l, &mut seen[1]);
                    }
                }
                for (i, &atom) in a.iter().enumerate() {
                    if a[..i].contains(&atom) { continue; }
                    let na = delete(atom, a, &mut aa);
                    let nl = prepend((atom.x, atom.y), l, &mut ll);
                    check_transition(x, n, &aa[..na], &ll[..nl], &mut seen[2]);
                }
                for (i, &p) in l.iter().enumerate() {
                    if l[..i].contains(&p) { continue; }
                    let nl = delete(p, l, &mut ll);
                    for q in [Rel::R, Rel::S] {
                        let na = prepend(Atom { q, x: p.0, y: p.1 }, a, &mut aa);
                        check_transition(x, n, &aa[..na], &ll[..nl], &mut seen[3]);
                    }
                }
                for u in 0..n {
                    for v in 0..n {
                        if u == v { continue; }
                        for (out, atom) in aa.iter_mut().zip(a) {
                            *out = Atom { q: atom.q,
                                x: glue(n, u, v, atom.x), y: glue(n, u, v, atom.y) };
                        }
                        for (out, &(p, q)) in ll.iter_mut().zip(l) {
                            *out = (glue(n, u, v, p), glue(n, u, v, q));
                        }
                        check_transition(x, sub(n, 1), &aa[..a.len()],
                                         &ll[..l.len()], &mut seen[4]);
                    }
                }
            }
        }
    }
    assert_eq!(states, 2_247_700);
    assert_eq!(seen, [2_247_700, 15_733_900, 6_257_160, 8_002_800, 4_495_400]);
    assert_eq!(seen.into_iter().fold(0, add), 36_736_960);
}

#[test]
fn checked_first_hit_and_mutations() {
    let mut out = [(0, 0); 3];
    let k = delete((0, 0), &[(0, 0), (1, 1), (0, 0)], &mut out);
    assert_eq!(&out[..k], &[(1, 1), (0, 0)]);

    let x = Totals { n: 2, r: 0, s: 0, l: 2 };
    let y = Totals { n: 2, r: 1, s: 0, l: 1 };
    assert!(count_step(x, y));
    assert!(!count_step(x, Totals { l: 0, ..y }));
    assert!(!count_step(x, Totals { s: 1, ..y }));
    assert!(!count_step(x, Totals { n: 1, ..y }));
    assert!(!count_step(x, x));
}
```

## Standalone Lean core artifact

```lean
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
```

## Terms and proposed retirements

- **OWE-34 — propose retirement.** Endpoint agreement holds for fixed `enc`. Commutation alone does not force event-list selection, even in a finite monotone host. The uniqueness term is run-injectivity from the encoded image, not monotonicity or equality of the initial cores.
- **OWE-35 — propose retirement.** Counting is a forward, length-preserving homomorphism with exact potential and mass. It requires neither record well-formedness nor reachability, and does not imply a lifting or reflection property for aggregate steps.
- The bounded census is separate from the universal proof. The Rust and Lean artifacts are supplied for replay, not reported as checker passes. No repository files were modified.

**statement500:** For fixed encoding, commuting translations agree at every history endpoint but can differ in list length, intermediate core, and replay core from a matching-core off-image state. Unfixed occurrence encodings can have distinct cores. Run-injectivity gives list uniqueness. Counting record totals preserves all five step kinds, potential, mass, and run length, but does not reflect steps.

```json
{
  "verdict": "ESTABLISHED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "R3 DER-14202: the three frozen commuting-translation comparisons and the all-state Step16-to-Step homomorphism with exact measures, run length, and strict coarseness. Rust census bounded to history length 4, n <= 3, coordinates <= 2, atom length <= 3, and leftover length <= 2.",
  "counterexample": null,
  "lean_theorems": [
    "R3.run_append",
    "R3.run_trHist",
    "R3.endpoint_observations",
    "R3.translation_unique",
    "R3.branchHost",
    "R3.branch_selection",
    "R3.occHost",
    "R3.occ_run",
    "R3.append_cancel",
    "R3.occ_run_injective",
    "R3.occ_unique",
    "R3.occ_distinct_cores",
    "R3.tally_del",
    "R3.tally_ones",
    "R3.length_del",
    "R3.mem_of_mem_del",
    "R3.count_partition",
    "R3.count_mapT",
    "R3.totals_empty",
    "R3.totals_potential",
    "R3.totals_mass",
    "R3.step_totals",
    "R3.reach_totals",
    "R3.decrease_needs_two",
    "R3.one_term_gap",
    "R3.reachable_one_gap",
    "R3.pairs_of_shrinking_step",
    "R3.pair_fibre_gap"
  ],
  "terms": [
    "OWE-34: fixed encoding for endpoint agreement; a finite monotone host for the countermodels; run-injectivity from the encoded image for uniqueness.",
    "OWE-35: first-hit deletion, relation-tag preservation by Atom.mapT, and length preservation by list mapping; no well-formedness or reachability premise."
  ],
  "blockers": [],
  "statement500": "For fixed encoding, commuting translations agree at every history endpoint but can differ in list length, intermediate core, and replay core from a matching-core off-image state. Unfixed occurrence encodings can have distinct cores. Run-injectivity gives list uniqueness. Counting record totals preserves all five step kinds, potential, mass, and run length, but does not reflect steps."
}
```