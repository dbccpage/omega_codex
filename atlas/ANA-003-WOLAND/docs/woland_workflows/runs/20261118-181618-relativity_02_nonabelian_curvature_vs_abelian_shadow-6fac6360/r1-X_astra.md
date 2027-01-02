**Proposed verdict: REFUTED for `claim_v1`, without narrowing.** There are two independent contradictions: the specified `swap01` is not affine, and the specified count of noncommuting ordered pairs is incorrect. Neither contradiction depends on running code.

**Exact finite statement used for refutation.** Let \(D=\mathbb Z/5\), let \(s=[1,0,2,3,4]\) be the table of `swap01` on \(D\), and let \(S\) be the group of all bijections \(D\to D\). The frozen conjunction requires, in particular,
\[
 \left(\exists a,b\in D\;\forall x\in D,\ s(x)=ax+b\right)
 \quad\land\quad
 \left|\{(K,L)\in S\times S:KL\ne LK\}\right|=13{,}200 .
\]
This is a necessary consequence being tested, not a replacement for REL2.

**Proof of refutation.** The values \(s(0)=1\) and \(s(1)=0\) force \(b=1\) and \(a=4\). But \(4\cdot2+1=4\bmod 5\), whereas \(s(2)=2\). This disproves the affine assertion even if the slope is not required to be a unit.

For the count, fix a conjugacy class \(C\) of \(S_5\) and \(K\in C\). Exactly \(|C|\,|C_{S_5}(K)|=120\) ordered commuting pairs have their first entry in \(C\), by orbit-stabilizer for conjugation. The cycle types are \(5,41,32,311,221,2111,11111\). Hence \(7\cdot120=840\) ordered pairs commute and \(14{,}400-840=\mathbf{13{,}560}\) do not. The commutator is nonidentity exactly in the latter case. This counts input pairs with multiplicity, not distinct output permutations.

**What the contradictions do not disprove.**

* **Walks and gauges.** Use signed walks: a negative traversal goes from the target to the source and uses the inverse transport. Write products in traversal order. Concatenation gives \(T(pq)=T(p)T(q)\); reversal gives \(T(\bar p)=T(p)^{-1}\). In a gauged walk the interior gauge factors cancel, giving \(g(u)^{-1}T(p)g(v)\). If every root-based loop has identity transport, choose walks \(P_v:r\to v\). The loop \(P_u e\bar P_v\) gives \(T(P_u)F(e)T(P_v)^{-1}=1\). Thus \(g(v)=T(P_v)^{-1}\) trivializes every link. The converse follows by closed-loop conjugacy. Signed walks matter: with forward-only walks, two parallel links from a root to a sink can have different transports and no nonempty closed walk.
* **Shadows and tally.** The homomorphism law into an abelian group implies \(h(1)=0\) by cancellation and \(h(K^{-1})=-h(K)\). Induction on a signed walk therefore evaluates its shadow as the sum of the induced link cochain with traversal signs; in \(\mathbb Z/2\) the signs have no effect. In particular, every such homomorphism kills \(KLK^{-1}L^{-1}\). This proof, not a parity census, gives the universal quantifier. For the tally, take one vertex with **two loop links**, so the four-letter word is composable. Each link occurs once in each direction, giving the zero cochain before passing to classes. Any class map taking the zero cochain to `zeroClass` takes this tally to `zeroClass` as well.
* **Curvature examples.** With first-step-first `trans`, \(s\) and \(p=[0,2,1,3,4]\) have commutator \([1,2,0,3,4]\). It is an even nonidentity permutation; neither transposition has to be affine for this calculation. In the coordinate-turn model \(T_{ab}(a)=b,\ T_{ab}(b)=-a\), fixing the complementary coordinates, the four successive images of \(e_1\) for the two stated planes are \(-e_0,-e_2,-e_2,-e_0\). For the turn census below, the labels are unordered pairs of orthogonal signed basis vectors, oriented by increasing coordinate index. There are six planes with four labels each, giving two copies of each of 12 maps. A turn commutes with those on its own plane and the disjoint plane. On planes sharing one coordinate, applying the two orders to the coordinate exclusive to the first plane gives different unsigned axes. Thus the model count is \(24\cdot8=192\) commuting out of \(576\).
* **Relabelling price.** Independent permutations \(s_{\rm src}=\mathrm{id},\ s_{\rm tgt}=p^{-1}\) take \(kx\,p(u)\) to \(kxu\) exactly. For a shared permutation \(\sigma\), taking the mixed difference anchored at zero removes all onsite terms and constants. To obtain the standard cost with a nonzero coefficient \(q\), one would need
  \[
     k(\sigma(x)-\sigma(0))(p(\sigma(u))-p(\sigma(0)))=qxu
     \qquad\text{for all }x,u\in D.
  \]
  The equation at \(x=u=1\) makes both factors and \(k\) nonzero there. Setting \(u=1\) now makes \(\sigma\) affine with unit slope; setting \(x=1\) makes \(p\circ\sigma\) affine. That would make \(p\) affine, but \(p(0)=0,\ p(1)=2\) force the candidate \(2x\), which fails at \(2\). This rules out shared relabelling for **this cost comparison**. It does not rule out a zero cost, and the successful independent target permutation is not affine. The affine double-coset calculation in the Rust file is separate from the shared-cost test; it is not the proof about onsite terms.

**Replay scope.** The following are proposed standalone files, not reports of execution. The Lean graph, bijection, and coordinate types are explicit local definitions. The class-map result isolates the substitution needed for Stage 5; it is not an import or audit of `GraphTallyCohomology`. Identifying the coordinate turns with `foldTurn4` requires its basis-action equations, and identifying the 576 inputs with the named `unitAxes4` census requires its label convention or a multiplicity-preserving correspondence. Neither repository identification is reported as checked. No change of status for `OWE-10707` follows from a replay of these files.

```rust
use std::collections::BTreeSet;

type P = [usize; 5];
const I: P = [0, 1, 2, 3, 4];
const S: P = [1, 0, 2, 3, 4];
const W: P = [0, 2, 1, 3, 4];

fn inc(v: &mut usize) {
    *v = v.checked_add(1).expect("count overflow");
}
fn m5(x: usize) -> usize {
    x.checked_rem(5).expect("modulus")
}
fn add5(x: usize, y: usize) -> usize {
    m5(x.checked_add(y).expect("sum overflow"))
}
fn sub5(x: usize, y: usize) -> usize {
    m5(x.checked_add(5).expect("sum overflow")
        .checked_sub(y).expect("not a residue"))
}
fn mul5(x: usize, y: usize) -> usize {
    m5(x.checked_mul(y).expect("product overflow"))
}
fn perms() -> Vec<P> {
    fn visit(p: &mut P, i: usize, out: &mut Vec<P>) {
        if i == p.len() {
            out.push(*p);
            return;
        }
        for j in i..p.len() {
            p.swap(i, j);
            visit(p, i.checked_add(1).expect("index overflow"), out);
            p.swap(i, j);
        }
    }
    let mut out = Vec::new();
    let mut p = I;
    visit(&mut p, 0, &mut out);
    out
}
fn then(p: P, q: P) -> P {
    p.map(|v| q[v])
}
fn inv(p: P) -> P {
    let mut q = I;
    for (i, v) in p.into_iter().enumerate() {
        q[v] = i;
    }
    q
}
fn comm(p: P, q: P) -> P {
    then(then(p, q), then(inv(p), inv(q)))
}
fn even(p: P) -> bool {
    let mut b = true;
    for i in I {
        for j in I {
            if i < j && p[i] > p[j] {
                b = !b;
            }
        }
    }
    b
}

#[test]
fn checked_affine_obstruction() {
    let mut fits = Vec::new();
    for a in I {
        for b in I {
            let f = |x| add5(mul5(a, x), b);
            if f(0) == S[0] && f(1) == S[1] {
                fits.push((a, b));
                assert_eq!(f(2), 4);
                assert_ne!(f(2), S[2]);
            }
        }
    }
    assert_eq!(fits, vec![(4, 1)]);
}

#[test]
fn checked_s5_census() {
    let ps = perms();
    assert_eq!(ps.len(), 120);
    assert_eq!(ps.iter().copied().collect::<BTreeSet<_>>().len(), 120);
    let a5: BTreeSet<_> = ps.iter().copied().filter(|p| even(*p)).collect();
    assert_eq!(a5.len(), 60);
    let mut image = BTreeSet::new();
    let (mut total, mut trivial, mut nontrivial) = (0, 0, 0);
    for &p in &ps {
        for &q in &ps {
            let c = comm(p, q);
            inc(&mut total);
            assert_eq!(c == I, then(p, q) == then(q, p));
            assert!(even(c));
            image.insert(c);
            if c == I { inc(&mut trivial); } else { inc(&mut nontrivial); }
        }
    }
    assert_eq!((total, trivial, nontrivial), (14_400, 840, 13_560));
    assert_ne!(nontrivial, 13_200);
    assert_eq!(image, a5);
    assert_eq!(comm(S, W), [1, 2, 0, 3, 4]);
    assert_eq!(comm(W, W), I);
    assert!(!even(S));
}

type R = [i8; 4];
const AX: R = [1, 2, 3, 4];

fn neg(x: i8) -> i8 {
    x.checked_neg().expect("sign overflow")
}
fn coord(x: i8) -> usize {
    usize::try_from(x.checked_abs().expect("magnitude overflow"))
        .expect("conversion").checked_sub(1).expect("zero axis")
}
fn act(r: R, x: i8) -> i8 {
    let v = r[coord(x)];
    if x < 0 { neg(v) } else { v }
}
fn follow(r: R, s: R) -> R {
    r.map(|x| act(s, x))
}
// Linear map defined by a -> b, b -> -a, identity off the plane.
fn turn(a: i8, b: i8) -> R {
    let i = coord(a);
    let j = coord(b);
    assert_ne!(i, j);
    let mut r = AX;
    r[i] = if a > 0 { b } else { neg(b) };
    r[j] = if b > 0 { neg(a) } else { a };
    r
}

#[test]
fn checked_turn_census() {
    let mut labels = Vec::new();
    for i in AX {
        for j in AX {
            if i < j {
                for a in [i, neg(i)] {
                    for b in [j, neg(j)] {
                        let r = turn(a, b);
                        let ri = turn(b, a);
                        assert_eq!(act(r, a), b);
                        assert_eq!(act(r, b), neg(a));
                        for k in AX {
                            if k != i && k != j { assert_eq!(act(r, k), k); }
                        }
                        assert_eq!(follow(r, ri), AX);
                        labels.push((r, ri));
                    }
                }
            }
        }
    }
    assert_eq!(labels.len(), 24);
    let distinct: BTreeSet<_> = labels.iter().map(|v| v.0).collect();
    assert_eq!(distinct.len(), 12);
    for r in distinct {
        assert_eq!(labels.iter().filter(|v| v.0 == r).count(), 2);
    }
    let (mut total, mut trivial, mut nontrivial) = (0, 0, 0);
    for &(r, ri) in &labels {
        for &(s, si) in &labels {
            let c = follow(follow(r, s), follow(ri, si));
            inc(&mut total);
            assert_eq!(c == AX, follow(r, s) == follow(s, r));
            if c == AX { inc(&mut trivial); } else { inc(&mut nontrivial); }
        }
    }
    assert_eq!((total, trivial, nontrivial), (576, 192, 384));
    let c = follow(follow(turn(1, 2), turn(1, 3)),
                   follow(turn(2, 1), turn(3, 1)));
    assert_eq!(act(c, 2), neg(1));
}

// Returns None unless the signed steps compose and close at the start.
fn loop_tally(src: [usize; 2], tgt: [usize; 2], start: usize,
              w: &[(usize, bool)]) -> Option<[i32; 2]> {
    let mut u = start;
    let mut t = [0_i32; 2];
    for &(e, forward) in w {
        let (s, v) = if forward { (src[e], tgt[e]) } else { (tgt[e], src[e]) };
        if u != s { return None; }
        u = v;
        t[e] = if forward { t[e].checked_add(1) } else { t[e].checked_sub(1) }
            .expect("tally overflow");
    }
    if u == start { Some(t) } else { None }
}

#[test]
fn checked_word() {
    let w = [(0, true), (1, true), (0, false), (1, false)];
    assert_eq!(loop_tally([0, 0], [0, 0], 0, &w), Some([0, 0]));
    assert_eq!(loop_tally([0, 0], [0, 0], 0, &w[..3]), Some([0, 1]));
    assert_eq!(loop_tally([0, 0], [1, 1], 0, &w), None);
}

fn cost(s: P, t: P, q: usize, mixed: bool) -> bool {
    I.iter().all(|&x| I.iter().all(|&u| {
        let (a, b) = if mixed {
            (sub5(s[x], s[0]), sub5(W[t[u]], W[t[0]]))
        } else {
            (s[x], W[t[u]])
        };
        mul5(a, b) == mul5(q, mul5(x, u))
    }))
}

#[test]
fn checked_double_coset_and_costs() {
    let ps = perms();
    let mut aff = BTreeSet::new();
    for a in 1..5 {
        for b in I { aff.insert(I.map(|x| add5(mul5(a, x), b))); }
    }
    assert_eq!(aff.len(), 20);
    assert!(aff.contains(&I) && !aff.contains(&W) && !aff.contains(&S));
    let mut awa = BTreeSet::new();
    for &a in &aff {
        for &b in &aff { awa.insert(then(then(a, W), b)); }
    }
    assert_eq!(awa.len(), 100);
    assert!(awa.is_disjoint(&aff));
    assert_eq!(aff.union(&awa).count(), 120);

    assert!(cost(I, inv(W), 1, false));
    assert!(!cost(I, I, 1, true));
    let (mut exact, mut mixed, mut any_unit) = (0, 0, 0);
    for &s in &ps {
        assert!(!(1..5).any(|q| cost(s, s, q, true)));
        for &t in &ps {
            if cost(s, t, 1, false) { inc(&mut exact); }
            if cost(s, t, 1, true) { inc(&mut mixed); }
            if (1..5).any(|q| cost(s, t, q, true)) { inc(&mut any_unit); }
        }
    }
    assert_eq!((exact, mixed, any_unit), (4, 100, 400));
}
```

```lean
namespace DER14701

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Bij (X : Type) where
  f : X → X
  i : X → X
  li : ∀ x, i (f x) = x
  ri : ∀ x, f (i x) = x

namespace Bij

def one {X : Type} : Bij X := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm {X : Type} (A : Bij X) : Bij X := ⟨A.i, A.f, A.ri, A.li⟩

def trans {X : Type} (A B : Bij X) : Bij X where
  f := fun x => B.f (A.f x)
  i := fun x => A.i (B.i x)
  li := by
    intro x
    change A.i (B.i (B.f (A.f x))) = x
    rw [B.li, A.li]
  ri := by
    intro x
    change B.f (A.f (A.i (B.i x))) = x
    rw [A.ri, B.ri]

end Bij

variable {X : Type}

private theorem eqB {A B : Bij X} (hf : A.f = B.f) (hi : A.i = B.i) :
    A = B := by
  cases A
  cases B
  cases hf
  cases hi
  rfl

@[simp] private theorem idL (A : Bij X) : Bij.one.trans A = A := rfl
@[simp] private theorem idR (A : Bij X) : A.trans Bij.one = A := rfl
@[simp] private theorem invId : (Bij.one : Bij X).symm = Bij.one := rfl
@[simp] private theorem invInv (A : Bij X) : A.symm.symm = A := rfl
private theorem assocB (A B C : Bij X) :
    (A.trans B).trans C = A.trans (B.trans C) := rfl

@[simp] private theorem cancelF (A : Bij X) : A.trans A.symm = Bij.one :=
  eqB (funext A.li) (funext A.li)

@[simp] private theorem cancelB (A : Bij X) : A.symm.trans A = Bij.one :=
  eqB (funext A.ri) (funext A.ri)

@[simp] private theorem cutF (A B : Bij X) :
    A.trans (A.symm.trans B) = B := by
  rw [← assocB, cancelF, idL]

structure Graph (n m : Nat) where
  src : Fin m → Fin n
  tgt : Fin m → Fin n

inductive Dir {n m : Nat} (G : Graph n m) : Fin n → Fin n → Type where
  | pos (e : Fin m) : Dir G (G.src e) (G.tgt e)
  | neg (e : Fin m) : Dir G (G.tgt e) (G.src e)

inductive Walk {n m : Nat} (G : Graph n m) : Fin n → Fin n → Type where
  | nil (u : Fin n) : Walk G u u
  | cons {u v w : Fin n} (d : Dir G u v) (t : Walk G v w) : Walk G u w

structure FrameGraph {n m : Nat} (G : Graph n m) (X : Type) where
  stepBij : Fin m → Bij X

abbrev FrameGauge (n : Nat) (X : Type) := Fin n → Bij X

variable {n m : Nat} {G : Graph n m} {u v w : Fin n}

def flipD (d : Dir G u v) : Dir G v u :=
  match d with
  | .pos e => .neg e
  | .neg e => .pos e

def appendW (p : Walk G u v) (q : Walk G v w) : Walk G u w :=
  match p with
  | .nil _ => q
  | .cons d t => .cons d (appendW t q)

def reverseW (p : Walk G u v) : Walk G v u :=
  match p with
  | .nil a => .nil a
  | .cons d t => appendW (reverseW t) (.cons (flipD d) (.nil _))

def dirBij (F : FrameGraph G X) (d : Dir G u v) : Bij X :=
  match d with
  | .pos e => F.stepBij e
  | .neg e => (F.stepBij e).symm

def walkBij (F : FrameGraph G X) (p : Walk G u v) : Bij X :=
  match p with
  | .nil _ => .one
  | .cons d t => (dirBij F d).trans (walkBij F t)

def gaugeTransform (F : FrameGraph G X) (g : FrameGauge n X) : FrameGraph G X :=
  ⟨fun e => (g (G.src e)).symm.trans ((F.stepBij e).trans (g (G.tgt e)))⟩

private theorem flipBij (F : FrameGraph G X) (d : Dir G u v) :
    dirBij F (flipD d) = (dirBij F d).symm := by cases d <;> rfl

private theorem gaugeDir (F : FrameGraph G X) (g : FrameGauge n X) (d : Dir G u v) :
    dirBij (gaugeTransform F g) d =
      (g u).symm.trans ((dirBij F d).trans (g v)) := by cases d <;> rfl

theorem walkBij_append (F : FrameGraph G X) (p : Walk G u v) (q : Walk G v w) :
    walkBij F (appendW p q) = (walkBij F p).trans (walkBij F q) := by
  induction p with
  | nil _ => simp [appendW, walkBij]
  | cons d t ih => simp [appendW, walkBij, ih, assocB]

theorem walkBij_reverse (F : FrameGraph G X) (p : Walk G u v) :
    walkBij F (reverseW p) = (walkBij F p).symm := by
  induction p with
  | nil _ => rfl
  | cons d t ih => simp [reverseW, walkBij_append, walkBij, flipBij, ih]

theorem walkBij_gauge_covariant (F : FrameGraph G X) (g : FrameGauge n X)
    (p : Walk G u v) :
    walkBij (gaugeTransform F g) p =
      (g u).symm.trans ((walkBij F p).trans (g v)) := by
  induction p with
  | nil _ => simp [walkBij]
  | cons d t ih => simp [walkBij, ih, gaugeDir, assocB]

private theorem walkOne (F : FrameGraph G X) (h : ∀ e, F.stepBij e = Bij.one)
    (p : Walk G u v) : walkBij F p = Bij.one := by
  induction p with
  | nil _ => rfl
  | cons d t ih => cases d <;> simp [walkBij, dirBij, h, ih]

private theorem pickRoutes : {k : Nat} → {T : Fin k → Type} →
    (∀ j, Nonempty (T j)) → Nonempty ((j : Fin k) → T j)
  | 0, _, _ => ⟨fun j => Fin.elim0 j⟩
  | k+1, T, h => by
    obtain ⟨a⟩ := h 0
    obtain ⟨b⟩ := pickRoutes (k := k) (T := fun j => T j.succ) (fun j => h j.succ)
    exact ⟨Fin.cases a b⟩

theorem flat_iff_closed_loops_id (F : FrameGraph G X) (r : Fin n)
    (reaches : ∀ j, Nonempty (Walk G r j)) :
    (∃ g : FrameGauge n X, ∀ e, (gaugeTransform F g).stepBij e = Bij.one) ↔
    (∀ p : Walk G r r, walkBij F p = Bij.one) := by
  constructor
  · rintro ⟨g, hg⟩ p
    have h := walkOne (gaugeTransform F g) hg p
    rw [walkBij_gauge_covariant] at h
    have t := congrArg (fun b : Bij X => (g r).trans (b.trans (g r).symm)) h
    simpa only [assocB, cancelF, idL, idR, cutF] using t
  · intro h
    obtain ⟨P⟩ := pickRoutes reaches
    refine ⟨fun j => (walkBij F (P j)).symm, ?_⟩
    intro e
    have t := h (appendW (P (G.src e))
                    (.cons (.pos e) (reverseW (P (G.tgt e)))))
    simpa only [walkBij_append, walkBij, dirBij, walkBij_reverse,
                gaugeTransform, invInv] using t

def commutatorBij (K L : Bij X) : Bij X :=
  K.trans (L.trans (K.symm.trans L.symm))

theorem abelianShadow_vanishes_on_commutator (h : Bij X → Int)
    (law : ∀ A B, h (A.trans B) = h A + h B) (K L : Bij X) :
    h (commutatorBij K L) = 0 := by
  have h0 : h Bij.one = 0 := by
    have t := law Bij.one Bij.one
    rw [idL] at t
    omega
  have hi (A : Bij X) : h A.symm = -(h A) := by
    have t := law A A.symm
    rw [cancelF, h0] at t
    omega
  simp only [commutatorBij, law, hi] <;> omega

def xor2 (a b : Bool) : Bool := if a then !b else b

theorem abelianShadowMod2_vanishes_on_commutator (h : Bij X → Bool)
    (law : ∀ A B, h (A.trans B) = xor2 (h A) (h B)) (K L : Bij X) :
    h (commutatorBij K L) = false := by
  have z : ∀ a : Bool, a = xor2 a a → a = false := by decide
  have i : ∀ a b : Bool, false = xor2 a b → b = a := by decide
  have c : ∀ a b : Bool, xor2 a (xor2 b (xor2 a b)) = false := by decide
  have h0 : h Bij.one = false := by
    have t := law Bij.one Bij.one
    rw [idL] at t
    exact z _ t
  have hi (A : Bij X) : h A.symm = h A := by
    have t := law A A.symm
    rw [cancelF, h0] at t
    exact i _ _ t
  simp only [commutatorBij, law, hi, c]

def rose : Graph 1 2 := ⟨fun _ => 0, fun _ => 0⟩
def word : Walk rose 0 0 :=
  .cons (.pos 0) (.cons (.pos 1) (.cons (.neg 0) (.cons (.neg 1) (.nil 0))))

def mark (j : Fin m) (d : Dir G u v) : Int :=
  match d with
  | .pos e => if j = e then 1 else 0
  | .neg e => if j = e then -1 else 0

def tally (j : Fin m) (p : Walk G u v) : Int :=
  match p with
  | .nil _ => 0
  | .cons d t => mark j d + tally j t

theorem commutator_plaquette_zero_tally :
    (fun j => tally j word) = (fun _ => 0) := by
  have h : ∀ j : Fin 2, tally j word = 0 := by decide
  exact funext h

theorem commutator_plaquette_class_map {Q : Type} (cl : (Fin 2 → Int) → Q)
    (zeroClass : Q) (hz : cl (fun _ => 0) = zeroClass) :
    cl (fun j => tally j word) = zeroClass :=
  (congrArg cl commutator_plaquette_zero_tally).trans hz

def swap01 (x : Fin 5) : Fin 5 := if x = 0 then 1 else if x = 1 then 0 else x
def witness (x : Fin 5) : Fin 5 := if x = 1 then 2 else if x = 2 then 1 else x
private theorem si : ∀ x : Fin 5, swap01 (swap01 x) = x := by decide
private theorem wi : ∀ x : Fin 5, witness (witness x) = x := by decide

def swap01Bij : Bij (Fin 5) := ⟨swap01, swap01, si, si⟩
def z5WitnessBij : Bij (Fin 5) := ⟨witness, witness, wi, wi⟩
def Affine5 (f : Fin 5 → Fin 5) : Prop :=
  ∃ a b : Fin 5, ∀ x : Fin 5, f x = a*x+b

theorem swap01_not_affine : ¬ Affine5 swap01Bij.f := by unfold Affine5; decide
theorem z5Witness_not_affine : ¬ Affine5 z5WitnessBij.f := by unfold Affine5; decide

theorem commutator_cycle :
    let C := commutatorBij swap01Bij z5WitnessBij
    C.f 0 = 1 ∧ C.f 1 = 2 ∧ C.f 2 = 0 ∧ C.f 3 = 3 ∧ C.f 4 = 4 := by decide

structure V4 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def fold01Bij : Bij V4 where
  f := fun v => ⟨-v.b, v.a, v.c, v.d⟩
  i := fun v => ⟨v.b, -v.a, v.c, v.d⟩
  li := by rintro ⟨a,b,c,d⟩; simp
  ri := by rintro ⟨a,b,c,d⟩; simp

def fold02Bij : Bij V4 where
  f := fun v => ⟨-v.c, v.b, v.a, v.d⟩
  i := fun v => ⟨v.c, v.b, -v.a, v.d⟩
  li := by rintro ⟨a,b,c,d⟩; simp
  ri := by rintro ⟨a,b,c,d⟩; simp

theorem coord_commutator_moves :
    let e : V4 := ⟨0,1,0,0⟩
    let v := (commutatorBij fold01Bij fold02Bij).f e
    v = ⟨-1,0,0,0⟩ ∧ v ≠ e := by decide

theorem independent_end_relabel_trivializes_z5Witness (k x u : Fin 5) :
    k*x*z5WitnessBij.f (z5WitnessBij.i u) = k*x*u := by rw [z5WitnessBij.ri]

private theorem mulOne5 : ∀ x : Fin 5, x*1 = x := by decide
private theorem oneMul5 : ∀ x : Fin 5, 1*x = x := by decide

private theorem affineFrom (f : Fin 5 → Fin 5) (j q : Fin 5) (hq : q ≠ 0)
    (h : ∀ x, (f x - f 0)*j = q*x) :
    ∃ a b : Fin 5, a ≠ 0 ∧ ∀ x, f x = a*x+b := by
  have solve : ∀ j q : Fin 5, q ≠ 0 → (∃ w : Fin 5, w*j = q) →
      ∃ a : Fin 5, a ≠ 0 ∧ ∀ x z b : Fin 5, (z-b)*j = q*x → z = a*x+b := by
    decide
  have t := h 1
  rw [mulOne5] at t
  obtain ⟨a, ha, hh⟩ := solve j q hq ⟨_, t⟩
  exact ⟨a, f 0, ha, fun x => hh x _ _ (h x)⟩

theorem shared_mixed_obstruction (s : Fin 5 → Fin 5) (k q : Fin 5) (hq : q ≠ 0) :
    ¬ (∀ x u, k*((s x - s 0)*(witness (s u) - witness (s 0))) = q*(x*u)) := by
  intro H
  let v := fun x => witness (s x)
  have R : ∀ t a b : Fin 5, t*(a*b) = a*(t*b) := by decide
  have C : ∀ t a b : Fin 5, t*(a*b) = b*(t*a) := by decide
  have row (x : Fin 5) : (s x - s 0)*(k*(v 1 - v 0)) = q*x := by
    have t := H x 1
    rw [R k (s x - s 0) (v 1 - v 0), mulOne5] at t
    exact t
  have col (u : Fin 5) : (v u - v 0)*(k*(s 1 - s 0)) = q*u := by
    have t := H 1 u
    rw [C k (s 1 - s 0) (v u - v 0), oneMul5] at t
    exact t
  obtain ⟨a,b,ha,hs⟩ := affineFrom s _ q hq row
  obtain ⟨c,d,_,hv⟩ := affineFrom v _ q hq col
  have sep : ∀ a b c d : Fin 5, a ≠ 0 →
      ¬ (∀ x : Fin 5, witness (a*x+b) = c*x+d) := by decide
  apply sep a b c d ha
  intro x
  rw [← hs x]
  exact hv x

end DER14701
```

**Terms and evidence.** The refutation uses only the frozen five-point coordinates and the ordered-pair interpretation of the census. The supporting flatness argument uses signed walks; the supporting cost obstruction uses equality up to onsite terms with a nonzero target coefficient. The turn multiplicities, class-map hypothesis, and shared versus independent permutation classes are explicit above. There was no Rust or Lean execution of these files here. Selected axioms and claim correspondence are unverified, not known to violate the requirements.

**statement500:** On Z/5, swap01 at 0 and 1 forces the affine candidate 4x+1, which fails at 2. In S5, seven conjugacy classes give 840 commuting ordered pairs, hence 13,560 nonidentity commutators counted with multiplicity, not 13,200. Each contradiction refutes v1; neither disputes cancellation under every abelian shadow.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "Frozen DER-14701 REL2 and census as a conjunction, refuted on the specified Fin 5 permutation and independently on the full ordered S5 x S5 domain.",
  "counterexample": "swap01=[1,0,2,3,4] cannot be affine: matching 0 and 1 requires 4x+1 mod 5, with value 4 rather than 2 at 2. Independently the exact noncommuting ordered-pair count is 13560.",
  "lean_theorems": [
    "DER14701.walkBij_append",
    "DER14701.walkBij_reverse",
    "DER14701.walkBij_gauge_covariant",
    "DER14701.flat_iff_closed_loops_id",
    "DER14701.abelianShadow_vanishes_on_commutator",
    "DER14701.abelianShadowMod2_vanishes_on_commutator",
    "DER14701.commutator_plaquette_zero_tally",
    "DER14701.commutator_plaquette_class_map",
    "DER14701.swap01_not_affine",
    "DER14701.z5Witness_not_affine",
    "DER14701.commutator_cycle",
    "DER14701.coord_commutator_moves",
    "DER14701.independent_end_relabel_trivializes_z5Witness",
    "DER14701.shared_mixed_obstruction"
  ],
  "terms": [
    "Affine means x maps to a*x+b in Z/5; swap01 exchanges 0 and 1 only.",
    "Count ordered input pairs with multiplicity; nonidentity commutator is equivalent to noncommuting inputs.",
    "Supporting walk results use signed traversals and inverse transport; the tally word uses two loops at one vertex.",
    "The class-map statement requires the zero cochain to map to zeroClass.",
    "The coordinate model turns a to b and b to -a and fixes the complementary coordinates; its 24 labels count 12 maps twice each.",
    "Independent ends allow arbitrary permutations. The shared obstruction compares mixed differences with nonzero target coefficient in Z/5."
  ],
  "blockers": [
    "Execution disabled: no Rust test run or Lean 4.33.0 replay for these files; dependencies of the selected declarations have not been audited.",
    "Independent claim correspondence is unverified, including the repository H1Class specialization and the foldTurn4 and unitAxes4 action and label correspondence. These are not premises of either hand refutation."
  ],
  "statement500": "On Z/5, swap01 at 0 and 1 forces the affine candidate 4x+1, which fails at 2. In S5, seven conjugacy classes give 840 commuting ordered pairs, hence 13,560 nonidentity commutators counted with multiplicity, not 13,200. Each contradiction refutes v1; neither disputes cancellation under every abelian shadow."
}
```