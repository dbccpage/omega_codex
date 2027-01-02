**Proposed verdict: REFUTED for `claim_v1`.** The required finite census is impossible. This is a negative on the frozen conjunction, not on the closure equivalence or the sign-family equivalence in isolation.

### Exact finite statement and proof

With Parts 1–3 unchanged, the census requires the following necessary condition. Write \(H_3=\{0<M<1\}\), and use Heyting negation \(\neg_H x=(x\to_H 0)\). Then
\[
\exists H,\ p\in H:\quad
(H\simeq H_3\ \lor\ H\text{ is a four-element Heyting algebra})
\quad\land\quad
\neg_H p\vee_H\neg_H\neg_H p\ne 1_H .
\]
Failure means *different from top*; it need not mean bottom. The sizes in this statement count truth values.

On \(H_3\), in the order \(0,M,1\), the negation column is \(1,0,0\), and the WLEM column is \(1,1,1\). The four-element alternative is exhaustive as well: its two elements besides bottom and top are either comparable, giving a chain, or incomparable, giving the Boolean diamond. In a chain every nonzero element has pseudocomplement zero. In the diamond negation is Boolean complementation. Hence both four-element shapes validate WLEM at every input.

There is also a size certificate independent of that classification. Put \(a=\neg p,\ b=\neg a,\ j=a\vee b\). If \(j\ne 1\), then:

- \(a\ne 0\), since \(a=0\) gives \(b=1\).
- \(b\ne 0\), since \(p\le b\), so \(b=0\) would give \(p=0\) and \(a=1\).
- \(a\wedge b=0\), so the two nonzero elements \(a,b\) are incomparable. Their join is strictly above each.

Thus \(0,a,b,j,1\) are **five distinct truth values**. The Lean target below uses the positive form of the proof: a collision among those five values yields \(j=1\). It ends with a theorem denying the requested existential on carriers labelled by `Fin 3` or `Fin 4`.

The bound is sharp. Take the upsets of three worlds, a root \(r\) below incomparable tips \(u,v\). For \(p=\{u\}\), one has \(\neg p=\{v\}\), \(\neg\neg p=\{u\}\), and their join omits \(r\). There are five upsets, not three. This is an out-of-class control, **not** a change to v1 or a witness in its census.

### Effect on the other clauses

**Schema and gauge completeness.** The abstract schema has a short constructive proof: soundness excludes a global section given a witness; conversely, if no witness is inhabited, each witness gives `False`, hence `Empty`, and the completeness field applies. The Lean block includes this derivation. Supplying the completeness field for an instance is a separate obligation.

In fact there is a second problem **if** `gaugeHolonomyInstance D` is required to be complete for every \(D\) with the *single fixed-point-free loop* witness. Use one object, an equality observable on six points arranged in three two-point blocks, and two generating permutations. The first swaps within blocks 1 and 3, the second within blocks 2 and 3. In block-mask notation the entire transport group is
\[
\{000,101,110,011\};
\]
composition is xor and every element is its own inverse. Every loop leaves at least one whole block untouched, hence fixes an ordered apart pair. But every point is moved by at least one generator. There is no pair fixed by both generators, so there is no natural section. Emptiness of the single-loop witness type is therefore insufficient **even classically** in this permutation model. The distinction is between “each loop fixes some pair” and “some pair is fixed by every loop.” This example does not refute a completeness statement with a different, routed generator-mismatch witness, and is not claimed as a checked host instantiation.

**OWE-33.** The intended transport comparison concerns three separate predicates: existence of a fixed-point-free loop, local loop-fixed pairs, and existence of a natural section. They are to be compared *across the three presentations*, not asserted equivalent to one another on a single presentation. The transport argument for a closure proof would expand free walks, restrict along the original arrows, and use `RespectsEquations` to descend transport for the related closure. In comparing existential loop witnesses one can eliminate representatives into a proposition; this does not give an equivalence of types of walk presentations. Neither the finite negative nor the schema lemma proves `owe33_closure_obstruction_iff` against the host definitions. **`OWE-33: DISCHARGED_BY DER-14502` is not confirmed.**

**OWE-28.** In the specified sign family an ordered apart Bool pair is determined by its first bit. A positive crossing preserves the bit; a negative one flips it. A nonempty walk supplies a sign witness by its first step, including when the step is reversed. Given that witness, a crossing of the other sign is impossible. A returning walk has an even number of crossings, so fixes both orientations. The empty walk does too. This gives local loop-fixed pairs without deciding \(p\).

From a global section decide equality of the endpoint bits. If they agree, a negative crossing is impossible, giving \(\neg\neg p\). If they differ, a positive crossing is impossible, giving \(\neg p\). Conversely, under \(\neg p\) choose opposite bits; under \(\neg\neg p\) choose equal bits. Each choice is natural because the only sign that could violate it is impossible. This explains both directions of the price **on sign families**. It also means that an unrestricted constructive completeness principle for the single-loop witness would already yield WLEM on this subclass.

With actual component representatives, routes, and loop-fixed root values supplied as data, the construction is different: transport the root value along each route. For an arrow, the route to its source, the arrow, and the inverse route from its target form a root loop. Fixedness under that loop gives naturality. This argument does not select a family of root values from merely truncated existence assertions. The cited DER-361 host results about routed component values and the implication from unrestricted gluing to WLEM remain distinct from a proof of WLEM sufficiency for arbitrary families. No surrogate `HSec` theorem is offered as the public host theorem. **`OWE-28: PRICED (WLEM / DER-14502)` is not confirmed as a host retirement.**

### Standalone Rust replay candidate

The shared harness uses one-record decoder restrictions, context-by-context parity assignments, and two-object Bool transport. The tables and masks are specified inputs, not identifications with the repository's `r12`, Mermin–Peres, GHZ, Specker, or named holonomy declarations. In the truth tests a section must use the **same bits at every future world**. A supplied route plan must likewise persist: either the objects remain separate or the specified crossing is available throughout. This tests more than solving a separate graph at each world.

```rust
type Mask = u16;
const B: [bool; 2] = [false, true];

fn unit(i: usize) -> Mask {
    1u16.checked_shl(u32::try_from(i).expect("shift conversion"))
        .expect("mask width")
}

fn has(m: Mask, i: usize) -> bool {
    m & unit(i) != 0
}

fn odd(m: Mask) -> bool {
    m.count_ones() & 1 != 0
}

trait LocalGlobalCheck {
    fn fine(&self) -> bool;
    fn global(&self) -> bool;
    fn obstruction(&self) -> bool;
}

fn check(d: &impl LocalGlobalCheck, fine: bool, global: bool) {
    assert_eq!(d.fine(), fine);
    assert_eq!(d.global(), global);
    assert_eq!(d.obstruction(), !global);
}

struct Report<'a> {
    alphabet: usize,
    keys: &'a [usize],
    out: Mask,
}

impl Report<'_> {
    fn fits(&self, decoder: Mask, i: usize) -> bool {
        assert!(self.keys[i] < self.alphabet);
        has(decoder, self.keys[i]) == has(self.out, i)
    }
}

impl LocalGlobalCheck for Report<'_> {
    fn fine(&self) -> bool {
        (0..self.keys.len()).all(|i| (0..unit(self.alphabet)).any(|d| self.fits(d, i)))
    }

    fn global(&self) -> bool {
        (0..unit(self.alphabet)).any(|d| (0..self.keys.len()).all(|i| self.fits(d, i)))
    }

    fn obstruction(&self) -> bool {
        (0..self.keys.len()).any(|i| {
            (0..self.keys.len()).any(|j| {
                self.keys[i] == self.keys[j] && has(self.out, i) != has(self.out, j)
            })
        })
    }
}

#[test]
fn checked_reports() {
    for n in 0..=2 {
        let mut good = 0usize;
        for k in 0..unit(n) {
            let keys: Vec<usize> = (0..n).map(|i| if has(k, i) { 1 } else { 0 }).collect();
            for out in 0..unit(n) {
                let d = Report { alphabet: 2, keys: &keys, out };
                let bad = n == 2 && matches!(k, 0 | 3) && matches!(out, 1 | 2);
                check(&d, true, !bad);
                if d.global() {
                    good = good.checked_add(1).expect("report count");
                }
            }
        }
        assert_eq!(good, [1, 4, 12][n]);
    }
    for k in [[0, 0, 1, 1], [0, 1, 0, 1]] {
        check(&Report { alphabet: 2, keys: &k, out: 6 }, true, false);
    }
    check(&Report { alphabet: 4, keys: &[0, 1, 2, 3], out: 6 }, true, true);
}

fn rank(width: usize, rows: &[Mask]) -> usize {
    let mut pivot = vec![0u16; width];
    let mut n = 0usize;
    for &r in rows {
        assert!(r < unit(width));
        let mut t = r;
        for i in (0..width).rev() {
            if has(t, i) {
                if pivot[i] == 0 {
                    pivot[i] = t;
                    n = n.checked_add(1).expect("rank count");
                    break;
                }
                t ^= pivot[i];
            }
        }
    }
    n
}

struct Cover<'a> {
    vars: usize,
    rows: &'a [Mask],
    rhs: Mask,
}

impl Cover<'_> {
    fn fits(&self, x: Mask, i: usize) -> bool {
        odd(x & self.rows[i]) == has(self.rhs, i)
    }
}

impl LocalGlobalCheck for Cover<'_> {
    fn fine(&self) -> bool {
        (0..self.rows.len()).all(|i| (0..unit(self.vars)).any(|x| self.fits(x, i)))
    }

    fn global(&self) -> bool {
        (0..unit(self.vars)).any(|x| (0..self.rows.len()).all(|i| self.fits(x, i)))
    }

    fn obstruction(&self) -> bool {
        (0..unit(self.rows.len())).any(|q| {
            let mut row = 0u16;
            for (i, &r) in self.rows.iter().enumerate() {
                if has(q, i) {
                    row ^= r;
                }
            }
            row == 0 && odd(q & self.rhs)
        })
    }
}

fn cover_case(vars: usize, rows: &[Mask], rhs: Mask, fine: bool, ok: bool, r: usize) {
    assert!(rhs < unit(rows.len()));
    let aug: Vec<_> = rows.iter().enumerate().map(|(i, &v)| {
        if has(rhs, i) { v | unit(vars) } else { v }
    }).collect();
    assert_eq!(rank(vars, rows), r);
    assert_eq!(
        rank(vars.checked_add(1).expect("augmented width"), &aug),
        if ok { r } else { r.checked_add(1).expect("augmented rank") }
    );
    check(&Cover { vars, rows, rhs }, fine, ok);
}

#[test]
fn checked_covers() {
    cover_case(0, &[], 0, true, true, 0);
    for rhs in 0..2 {
        cover_case(0, &[0], rhs, rhs == 0, rhs == 0, 0);
    }
    let grid = [7, 56, 448, 73, 146, 292];
    cover_case(9, &grid, 32, true, false, 5);
    cover_case(9, &grid, 0, true, true, 5);
    let four = [21, 41, 38, 26];
    cover_case(6, &four, 14, true, false, 3);
    cover_case(6, &four, 15, true, true, 3);
    for rhs in 0..8 {
        cover_case(3, &[3, 6, 5], rhs, true, matches!(rhs, 0 | 3 | 5 | 6), 2);
    }
    cover_case(3, &[3, 6], 3, true, true, 2);
}

// A mask selects a subset of the two possible parallel crossing signs.
struct Signs(Mask);

impl Signs {
    fn present(&self, flip: bool) -> bool {
        self.0 & (if flip { 2 } else { 1 }) != 0
    }

    fn natural(&self, x: bool, y: bool) -> bool {
        B.into_iter().all(|s| !self.present(s) || (x ^ s) == y)
    }

    // At either object every loop is a concatenation of two-step returns.
    fn fixed(&self, x: bool) -> bool {
        B.into_iter().all(|s| B.into_iter().all(|t| {
            !self.present(s) || !self.present(t) || ((x ^ s) ^ t) == x
        }))
    }

    fn loop_pairs(&self) -> bool {
        (0..2).all(|_| B.into_iter().any(|x| self.fixed(x)))
    }
}

impl LocalGlobalCheck for Signs {
    fn fine(&self) -> bool {
        (0..2).all(|_| (0..4).any(|q| has(q, 0) != has(q, 1)))
    }

    fn global(&self) -> bool {
        B.into_iter().any(|x| B.into_iter().any(|y| self.natural(x, y)))
    }

    fn obstruction(&self) -> bool {
        self.present(false) && self.present(true)
    }
}

#[derive(Clone, Copy)]
enum Plan {
    Separate,
    Via(bool),
}

const PLANS: [Plan; 3] = [Plan::Separate, Plan::Via(false), Plan::Via(true)];

impl Plan {
    fn valid(self, d: &Signs) -> bool {
        match self {
            Plan::Separate => d.0 == 0,
            Plan::Via(s) => d.present(s),
        }
    }

    fn transport(self, x: bool, y: bool) -> (bool, bool) {
        match self {
            Plan::Separate => (x, y),
            Plan::Via(s) => (x, x ^ s),
        }
    }
}

#[test]
fn checked_routes() {
    for m in 0..4u16 {
        let d = Signs(m);
        let ok = m != 3;
        check(&d, true, ok);
        assert_eq!(d.loop_pairs(), ok);
        let n = usize::try_from(m.count_ones()).expect("link count");
        let r = rank(2, &[3, 3][..n]);
        let b0 = 2usize.checked_sub(r).expect("place count");
        let b1 = n.checked_sub(r).expect("link count");
        assert_eq!((r, b0, b1), [(0, 2, 0), (1, 1, 0), (1, 1, 1)][n]);
        for plan in PLANS {
            if plan.valid(&d) {
                for x in B {
                    for y in B {
                        let (u, v) = plan.transport(x, y);
                        assert_eq!(d.natural(u, v), ok);
                    }
                }
            }
        }
    }
}

fn point_action(m: Mask, x: usize) -> usize {
    if has(m, x.checked_div(2).expect("block index")) { x ^ 1 } else { x }
}

#[test]
fn checked_single_loop_vs_common_fixedness() {
    let group = [0u16, 5, 6, 3];
    assert_eq!(5u16 ^ 6, 3);
    for g in group {
        for h in group {
            assert!(group.contains(&(g ^ h)));
        }
        assert!((0..6).any(|x| (0..6).any(|y| {
            x != y && point_action(g, x) == x && point_action(g, y) == y
        })));
    }
    assert!(!(0..6).any(|x| point_action(5, x) == x && point_action(6, x) == x));
}

fn neg(opens: &[Mask], p: Mask) -> Mask {
    let n = opens.iter().copied().filter(|&q| q & p == 0).fold(0, |s, q| s | q);
    assert!(opens.contains(&n));
    for &q in opens {
        assert_eq!(q & p == 0, q & n == q);
    }
    n
}

// future[i] includes i. Expected columns are in increasing upset-mask order.
fn truth(future: &[Mask], opens: &[Mask], negs: &[Mask], wlem: &[Mask], routes: &[Mask]) {
    let all: Vec<_> = (0..unit(future.len())).filter(|&p| {
        future.iter().enumerate().all(|(i, &f)| !has(p, i) || p & f == f)
    }).collect();
    assert_eq!(all.as_slice(), opens);
    assert_eq!((negs.len(), wlem.len(), routes.len()), (all.len(), all.len(), all.len()));
    for (k, &p) in opens.iter().enumerate() {
        let np = neg(opens, p);
        assert_eq!(np, negs[k]);
        assert_eq!(np | neg(opens, np), wlem[k]);
        let d: Vec<_> = (0..future.len()).map(|i| {
            Signs((if has(p, i) { 1 } else { 0 }) | (if has(np, i) { 2 } else { 0 }))
        }).collect();
        assert!(d.iter().all(Signs::loop_pairs));
        let mut glued = 0u16;
        let mut routed = 0u16;
        for (i, &f) in future.iter().enumerate() {
            let persists = |x, y| (0..d.len()).all(|v| !has(f, v) || d[v].natural(x, y));
            if B.into_iter().any(|x| B.into_iter().any(|y| persists(x, y))) {
                glued |= unit(i);
            }
            for plan in PLANS {
                if (0..d.len()).all(|v| !has(f, v) || plan.valid(&d[v])) {
                    routed |= unit(i);
                    for x in B {
                        for y in B {
                            let (u, v) = plan.transport(x, y);
                            assert!(persists(u, v));
                        }
                    }
                }
            }
        }
        assert_eq!(glued, wlem[k]);
        assert_eq!(routed, routes[k]);
    }
}

#[test]
fn checked_truth_and_gluing() {
    truth(&[], &[0], &[0], &[0], &[0]);
    truth(&[1], &[0, 1], &[1, 0], &[1, 1], &[1, 1]);
    truth(&[1, 3], &[0, 1, 3], &[3, 0, 0], &[3, 3, 3], &[3, 1, 3]);
    truth(&[1, 3, 7], &[0, 1, 3, 7], &[7, 0, 0, 0], &[7, 7, 7, 7], &[7, 1, 3, 7]);
    truth(&[1, 2], &[0, 1, 2, 3], &[3, 2, 1, 0], &[3, 3, 3, 3], &[3, 3, 3, 3]);
    truth(
        &[1, 2, 7], &[0, 1, 2, 3, 7], &[7, 2, 1, 0, 0],
        &[7, 3, 3, 7, 7], &[7, 3, 3, 3, 7],
    );
}
```

### Standalone core Lean candidate

`TruthTerms` assumes only identities valid in a Heyting algebra. Its `pseudo` field says precisely \(y\wedge x=0\) iff \(y\le\neg x\), expressing the order on the right by meet. Thus nonexistence even for these terms rules out the required Heyting algebras. The size theorem takes an injection, not a hypothesis naming the two middle values. The last theorem instantiates the injections; it excludes *every* allowed operation table after labelling the carrier.

```lean
namespace DER14502

structure LocalGlobalSystem where
  Idx : Type
  LocalSec : Idx → Type
  GlobalSec : Type
  restrict : ∀ i : Idx, GlobalSec → LocalSec i
  ObstructionWitness : Type
  sound_obstruction : ObstructionWitness → Nonempty GlobalSec → False

def LocalFine (D : LocalGlobalSystem) : Prop :=
  ∀ i, Nonempty (D.LocalSec i)

def GlobalExists (D : LocalGlobalSystem) : Prop :=
  Nonempty D.GlobalSec

structure CompleteLocalGlobalSystem extends LocalGlobalSystem where
  complete : (ObstructionWitness → Empty) → Nonempty GlobalSec

theorem no_global_of_obstruction (D : LocalGlobalSystem) (o : D.ObstructionWitness) :
    ¬ GlobalExists D :=
  D.sound_obstruction o

theorem global_iff_obstruction_empty (D : CompleteLocalGlobalSystem) :
    GlobalExists D.toLocalGlobalSystem ↔ ¬ Nonempty D.ObstructionWitness := by
  constructor
  · intro g h
    obtain ⟨o⟩ := h
    exact D.sound_obstruction o g
  · intro h
    exact D.complete (fun o => False.elim (h ⟨o⟩))

structure TruthTerms (A : Type) where
  bot : A
  top : A
  meet : A → A → A
  join : A → A → A
  neg : A → A
  meetComm : ∀ x y, meet x y = meet y x
  meetIdem : ∀ x, meet x x = x
  meetBot : ∀ x, meet x bot = bot
  topMeet : ∀ x, meet top x = x
  topJoin : ∀ x, join top x = top
  joinTop : ∀ x, join x top = top
  absL : ∀ x y, meet x (join x y) = x
  absR : ∀ x y, meet y (join x y) = y
  pseudo : ∀ x y, meet y x = bot ↔ meet y (neg x) = y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem collision4 : ∀ o a b j t : Fin 4,
    a = o ∨ b = o ∨ j = o ∨ o = t ∨ a = b ∨ j = a ∨ j = b ∨
    a = t ∨ b = t ∨ j = t := by decide

theorem small_wlem {A : Type} (T : TruthTerms A) (code : A → Fin 4)
    (inj : ∀ {x y : A}, code x = code y → x = y) (p : A) :
    T.join (T.neg p) (T.neg (T.neg p)) = T.top := by
  let a := T.neg p
  let b := T.neg a
  let j := T.join a b
  change j = T.top
  have n0 : T.neg T.bot = T.top :=
    (T.topMeet (T.neg T.bot)).symm.trans
      ((T.pseudo T.bot T.top).mp (T.meetBot T.top))
  have ann (q : A) : T.meet q (T.neg q) = T.bot :=
    (T.meetComm q (T.neg q)).trans
      ((T.pseudo q (T.neg q)).mpr (T.meetIdem (T.neg q)))
  have atp (h : a = T.top) : j = T.top :=
    (congrArg (fun x => T.join x b) h).trans (T.topJoin b)
  have btp (h : b = T.top) : j = T.top :=
    (congrArg (T.join a) h).trans (T.joinTop a)
  have az (h : a = T.bot) : j = T.top :=
    btp ((congrArg T.neg h).trans n0)
  have bz (h : b = T.bot) : j = T.top := by
    have pb : T.meet p b = p := (T.pseudo a p).mp (ann p)
    have pz := pb.symm.trans ((congrArg (T.meet p) h).trans (T.meetBot p))
    exact atp ((congrArg T.neg pz).trans n0)
  have ab0 : T.meet a b = T.bot := ann a
  have aj : T.meet a j = a := T.absL a b
  have bj : T.meet b j = b := T.absR a b
  rcases collision4 (code T.bot) (code a) (code b) (code j) (code T.top) with
    h | h | h | h | h | h | h | h | h | h
  · exact az (inj h)
  · exact bz (inj h)
  · exact az (aj.symm.trans ((congrArg (T.meet a) (inj h)).trans (T.meetBot a)))
  · have e : T.bot = T.top := inj h
    exact (T.topMeet j).symm.trans ((T.meetComm T.top j).trans
      ((congrArg (T.meet j) e.symm).trans ((T.meetBot j).trans e)))
  · exact az ((T.meetIdem a).symm.trans ((congrArg (T.meet a) (inj h)).trans ab0))
  · exact bz (bj.symm.trans ((congrArg (T.meet b) (inj h)).trans
      ((T.meetComm b a).trans ab0)))
  · exact az (aj.symm.trans ((congrArg (T.meet a) (inj h)).trans ab0))
  · exact atp (inj h)
  · exact btp (inj h)
  · exact inj h

theorem no_frozen_countermodel :
    ¬ ((∃ (T : TruthTerms (Fin 3)) (p : Fin 3),
          T.join (T.neg p) (T.neg (T.neg p)) ≠ T.top) ∨
       (∃ (T : TruthTerms (Fin 4)) (p : Fin 4),
          T.join (T.neg p) (T.neg (T.neg p)) ≠ T.top)) := by
  intro h
  rcases h with ⟨T, p, hp⟩ | ⟨T, p, hp⟩
  · let c : Fin 3 → Fin 4 := fun i =>
      ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩
    apply hp
    apply small_wlem T c _ p
    intro x y e
    exact Fin.ext (congrArg (fun z : Fin 4 => z.val) e)
  · exact hp (small_wlem T (fun x => x) (by intro x y e; exact e) p)

end DER14502
```

**Terms and evidence status.** The negative uses the frozen truth-value counts, pseudocomplement for negation, and join for disjunction. It needs no assumptions about closure or route choice. The host instances and their named examples have not been matched by these artifacts; the Lean file targets the abstract schema and the finite negative, not a replacement version of CH3. Neither revised file was executed here. There is no reported axiom audit, passing replay, or repository change. Separately, DER-14503 is the degree-generic alternating simplicial cochain first slice toward IMG-01; general non-abelian presheaf cohomology remains open on IMG-01.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "Frozen CH3 as a conjunction, including the required WLEM failure on the three-element Heyting chain or a four-element Heyting truth lattice. The finite negative is independent of the host closure and sign-family equivalences.",
  "counterexample": "Nonexistence certificate for the required existential: the three-chain, four-chain and four-element Boolean diamond all have constant-top WLEM. More generally a non-top WLEM value requires five distinct elements. The three-world fork has five truth values and is not used as an in-class witness.",
  "lean_theorems": [
    "DER14502.LocalGlobalSystem",
    "DER14502.LocalFine",
    "DER14502.GlobalExists",
    "DER14502.CompleteLocalGlobalSystem",
    "DER14502.no_global_of_obstruction",
    "DER14502.global_iff_obstruction_empty",
    "DER14502.TruthTerms",
    "DER14502.collision4",
    "DER14502.small_wlem",
    "DER14502.no_frozen_countermodel"
  ],
  "terms": [
    "Count truth values, not Kripke worlds; failure means a value different from top.",
    "Use Heyting pseudocomplement and lattice join.",
    "Distinguish a single fixed-point-free loop from failure of simultaneous fixedness.",
    "Distinguish supplied persistent routes and root values from unrouted sign-family gluing."
  ],
  "blockers": [
    "The prescribed finite countermodel cannot exist.",
    "Arbitrary gauge completeness with the single-loop witness also fails in the six-point permutation model; this does not address the alternative routed witness.",
    "No execution or selected-declaration axiom audit for the revised files.",
    "Host instance matching, the host closure and sign-family proofs, and both retirement records are unconfirmed."
  ],
  "statement500": "If WLEM fails at p, then 0, ¬p, ¬¬p, their join, and 1 are five distinct truth values. Thus neither the three-chain nor any four-element Heyting lattice supplies the required countermodel. A three-world fork attains the bound with five upsets. This refutes the frozen conjunction without refuting either host equivalence in isolation."
}
```