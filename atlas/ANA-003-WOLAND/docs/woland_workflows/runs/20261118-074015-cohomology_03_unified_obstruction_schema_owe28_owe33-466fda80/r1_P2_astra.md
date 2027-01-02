**Proposed verdict: REFUTED for `claim_v1`.** The finite census requires a countermodel that does not exist. This refutes the conjunction; it does not refute the sign-family equivalence.

**Exact finite statement at issue.** Keeping the three domain instantiations and the two Lean equivalences fixed as requested, a necessary clause of CH3 is
\[
\exists H,\ p\in H:\quad
(H=\{0<M<1\}\ \lor\ H\text{ is a four-element Heyting truth lattice})
\quad\land\quad
\neg_H p\ \vee_H\ \neg_H\neg_H p\ne 1_H .
\]
Here failure means that the truth value is not top, not that it must be bottom.

**Proof of the negative.** On the specified three-chain the entire calculation is
\[
\begin{array}{c|ccc}
p&0&M&1\\ \hline
\neg p&1&0&0\\
\neg\neg p&0&1&1\\
\neg p\vee\neg\neg p&1&1&1
\end{array}
\]
The four-element alternative does not repair this. Besides bottom and top there are two elements. If comparable, they give a chain, in which every nonzero element has negation zero. If incomparable, their meet is bottom and their join is top, so the lattice is Boolean. WLEM holds in both cases.

In fact **five truth values are necessary and sufficient**. Write \(a=\neg p,\ b=\neg a,\ j=a\vee b\). If \(j\ne 1\), neither \(a\) nor \(b\) is zero: \(a=0\) gives \(b=1\), and \(b=0\) gives \(p=0\) by \(p\le b\), hence \(a=1\). Since \(a\wedge b=0\), they are incomparable. Thus \(0,a,b,j,1\) are five distinct elements. For sharpness take the upsets of a root with two incomparable tips \(u,v\). For \(p=\{u\}\), the two disjuncts are \(\{v\}\) and \(\{u\}\); their union omits the root. This is a **three-world frame but a five-element truth lattice**. It is not in the frozen census class.

The distinction matters for gluing: equal Bool orientations satisfy the sign constraints under \(\neg\neg p\), and opposite orientations satisfy them under \(\neg p\). The disjunction of the two conditions has value \(j\). On the fork it can be strictly below top even though the two orientations suffice locally on the tips. There is no such truth-table failure to compare to routed gluing on either allowed lattice size.

**Replay evidence supplied, not executed here.** The common Rust harness compares local satisfiability, global search, and a separate obstruction test on bounded report, parity, and routed Bool transport inputs. The truth tests use Heyting implication for the two orientation cases and check fixed outputs, including the out-of-scope five-value control. These are bounded tests, not verifications of the three Lean domain instantiations.

```rust
fn pow2(i: usize) -> u16 {
    1u16.checked_shl(u32::try_from(i).expect("shift conversion"))
        .expect("mask width")
}

fn bit(mask: u16, i: usize) -> bool {
    mask & pow2(i) != 0
}

trait LocalGlobalCheck {
    fn local_fine(&self) -> bool;
    fn global(&self) -> bool;
    fn obstruction(&self) -> bool;
}

fn check<T: LocalGlobalCheck>(t: &T, fine: bool, global: bool) {
    assert_eq!(t.local_fine(), fine);
    assert_eq!(t.global(), global);
    assert_eq!(t.obstruction(), !global);
}

// One binary report, n records, readout restricted to 0 and 1.
// A decoder need only use these two outputs on attained reports.
struct Report {
    n: usize,
    words: u16,
    readout: u16,
}

impl Report {
    fn matches(&self, decoder: u16, i: usize) -> bool {
        let column = if bit(self.words, i) { 1 } else { 0 };
        bit(decoder, column) == bit(self.readout, i)
    }
}

impl LocalGlobalCheck for Report {
    fn local_fine(&self) -> bool {
        (0..self.n).all(|i| (0..4).any(|d| self.matches(d, i)))
    }
    fn global(&self) -> bool {
        (0..4).any(|d| (0..self.n).all(|i| self.matches(d, i)))
    }
    fn obstruction(&self) -> bool {
        (0..self.n).any(|i| (0..self.n).any(|j| {
            bit(self.words, i) == bit(self.words, j)
                && bit(self.readout, i) != bit(self.readout, j)
        }))
    }
}

#[test]
fn checked_reports() {
    for n in 0..=2 {
        let mut count = 0usize;
        for words in 0..pow2(n) {
            for readout in 0..pow2(n) {
                let t = Report { n, words, readout };
                let bad = n == 2 && matches!(words, 0 | 3)
                    && matches!(readout, 1 | 2);
                check(&t, true, !bad);
                if t.global() {
                    count = count.checked_add(1).expect("report count");
                }
            }
        }
        assert_eq!(count, [1, 4, 12][n]);
    }
}

fn odd(m: u16) -> bool {
    (0..16).fold(false, |a, i| a ^ bit(m, i))
}

struct Parity<'a> {
    vars: usize,
    rows: &'a [u16],
    rhs: u16,
}

impl Parity<'_> {
    fn matches(&self, x: u16, i: usize) -> bool {
        odd(x & self.rows[i]) == bit(self.rhs, i)
    }
}

impl LocalGlobalCheck for Parity<'_> {
    fn local_fine(&self) -> bool {
        (0..self.rows.len()).all(|i| {
            (0..pow2(self.vars)).any(|x| self.matches(x, i))
        })
    }
    fn global(&self) -> bool {
        (0..pow2(self.vars)).any(|x| {
            (0..self.rows.len()).all(|i| self.matches(x, i))
        })
    }
    fn obstruction(&self) -> bool {
        (0..pow2(self.rows.len())).any(|s| {
            let mut row = 0u16;
            for (i, &r) in self.rows.iter().enumerate() {
                if bit(s, i) {
                    row ^= r;
                }
            }
            row == 0 && odd(s & self.rhs)
        })
    }
}

fn binary_rank(vars: usize, rows: &[u16]) -> usize {
    assert!(vars <= 16);
    let mut pivots = [0u16; 16];
    let mut rank = 0usize;
    for &r in rows {
        let mut v = r;
        for i in (0..vars).rev() {
            if bit(v, i) {
                if pivots[i] == 0 {
                    pivots[i] = v;
                    rank = rank.checked_add(1).expect("rank");
                    break;
                }
                v ^= pivots[i];
            }
        }
    }
    rank
}

#[test]
fn checked_parity() {
    check(&Parity { vars: 0, rows: &[], rhs: 0 }, true, true);
    for row in 0u16..=1 {
        for rhs in 0u16..=1 {
            let ok = row != 0 || rhs == 0;
            check(&Parity { vars: 1, rows: &[row], rhs }, ok, ok);
        }
    }
    let triangle = [3, 6, 5];
    assert_eq!(binary_rank(3, &triangle), 2);
    for rhs in 0..8 {
        check(&Parity { vars: 3, rows: &triangle, rhs },
              true, matches!(rhs, 0 | 3 | 5 | 6));
    }
}

// Two objects; each parallel link carries identity or flip.
// The first link, when present, supplies the route to the second object.
struct Routed<'a>(&'a [bool]);

impl Routed<'_> {
    fn natural(&self, x: bool, y: bool) -> bool {
        self.0.iter().all(|&s| (x ^ s) == y)
    }
    fn via_route(&self, x: bool) -> bool {
        let y = self.0.first().map_or(false, |&s| x ^ s);
        self.natural(x, y)
    }
}

impl LocalGlobalCheck for Routed<'_> {
    fn local_fine(&self) -> bool {
        true // Each object admits the orientation (false, true).
    }
    fn global(&self) -> bool {
        [false, true].iter().any(|&x| {
            [false, true].iter().any(|&y| self.natural(x, y))
        })
    }
    fn obstruction(&self) -> bool {
        self.0.iter().any(|s| self.0.iter().any(|t| s != t))
    }
}

#[test]
fn checked_routed() {
    for n in 0..=2 {
        let rank = binary_rank(2, &[3, 3][..n]);
        let b0 = 2usize.checked_sub(rank).expect("object count");
        let b1 = n.checked_sub(rank).expect("link count");
        assert_eq!((rank, b0, b1), [(0, 2, 0), (1, 1, 0), (1, 1, 1)][n]);
        for mask in 0..pow2(n) {
            let signs = [bit(mask, 0), bit(mask, 1)];
            let t = Routed(&signs[..n]);
            let ok = n != 2 || matches!(mask, 0 | 3);
            check(&t, true, ok);
            for root in [false, true] {
                assert_eq!(t.via_route(root), ok);
            }
        }
    }
}

// Lattice elements are sets, encoded by masks. Implication is the
// largest open having intersection with a contained in b.
fn imp(opens: &[u16], a: u16, b: u16) -> u16 {
    let mut out = 0u16;
    for &u in opens {
        if u & a & !b == 0 {
            out |= u;
        }
    }
    assert!(opens.contains(&out));
    assert_eq!(out & a & !b, 0);
    out
}

fn truth_table(opens: &[u16], negs: &[u16], wlem: &[u16]) {
    let top = *opens.last().expect("nonempty lattice");
    assert_eq!(negs.len(), opens.len());
    assert_eq!(wlem.len(), opens.len());
    for (i, &p) in opens.iter().enumerate() {
        let np = imp(opens, p, 0);
        let nnp = imp(opens, np, 0);
        assert_eq!(np, negs[i]);
        assert_eq!(np | nnp, wlem[i]);
        let mut glued = 0u16;
        for same in [false, true] {
            let eq = if same { top } else { 0 };
            let ne = if same { 0 } else { top };
            glued |= imp(opens, p, eq) & imp(opens, np, ne);
        }
        assert_eq!(glued, wlem[i]);
    }
}

#[test]
fn checked_truth_tables() {
    truth_table(&[0], &[0], &[0]);
    truth_table(&[0, 1], &[1, 0], &[1, 1]);
    truth_table(&[0, 1, 3], &[3, 0, 0], &[3, 3, 3]);
    truth_table(&[0, 1, 3, 7], &[7, 0, 0, 0], &[7, 7, 7, 7]);
    truth_table(&[0, 1, 2, 3], &[3, 2, 1, 0], &[3, 3, 3, 3]);
    // Tips have masks 1 and 2; the upset containing the root is 7.
    truth_table(&[0, 1, 2, 3, 7], &[7, 2, 1, 0, 0], &[7, 3, 3, 7, 7]);
}
```

**Core proof term for the refutation.** `TruthTerms` uses just lattice identities and the defining pseudocomplement property; each is valid in every Heyting algebra. The size hypothesis says bottom, top and two more values cover the carrier, allowing repetitions. This covers both frozen sizes without assuming decidable equality or using a classical proof by contradiction.

```lean
namespace DER14502Census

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

theorem small_wlem {A : Type} (T : TruthTerms A) (x y : A)
    (cover : ∀ z : A, z = T.bot ∨ z = T.top ∨ z = x ∨ z = y)
    (p : A) : T.join (T.neg p) (T.neg (T.neg p)) = T.top := by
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
    (congrArg (fun t => T.join t b) h).trans (T.topJoin b)
  have btp (h : b = T.top) : j = T.top :=
    (congrArg (T.join a) h).trans (T.joinTop a)
  have az (h : a = T.bot) : j = T.top :=
    btp ((congrArg T.neg h).trans n0)
  have bz (h : b = T.bot) : j = T.top := by
    have pb : T.meet p b = p := (T.pseudo a p).mp (ann p)
    have pz : p = T.bot :=
      pb.symm.trans ((congrArg (T.meet p) h).trans (T.meetBot p))
    exact atp ((congrArg T.neg pz).trans n0)
  have ab0 : T.meet a b = T.bot := ann a
  have aj : T.meet a j = a := T.absL a b
  have bj : T.meet b j = b := T.absR a b
  have jz (h : j = T.bot) : j = T.top :=
    az (aj.symm.trans ((congrArg (T.meet a) h).trans (T.meetBot a)))
  have ja (h : j = a) : j = T.top :=
    bz (bj.symm.trans ((congrArg (T.meet b) h).trans
      ((T.meetComm b a).trans ab0)))
  have jb (h : j = b) : j = T.top :=
    az (aj.symm.trans ((congrArg (T.meet a) h).trans ab0))
  have ab (h : a = b) : j = T.top :=
    az ((T.meetIdem a).symm.trans ((congrArg (T.meet a) h).trans ab0))
  rcases cover a with ha | ha | ha
  · exact az ha
  · exact atp ha
  rcases cover b with hb | hb | hb
  · exact bz hb
  · exact btp hb
  rcases cover j with hj | hj | hj
  · exact jz hj
  · exact hj
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hj with hj | hj <;> first
    | exact ab (ha.trans hb.symm)
    | exact ja (hj.trans ha.symm)
    | exact jb (hj.trans hb.symm)

end DER14502Census
```

**Terms and retirement status.** The refutation uses the frozen number of *truth values*, Heyting negation, and join for disjunction. It needs no assumptions about routes or closure. Neither `OWE-33: DISCHARGED_BY DER-14502` nor `OWE-28: PRICED (WLEM / DER-14502)` can be confirmed by this v1 deliverable. The cited DER-361 routed result and its implication from unrestricted gluing to WLEM are distinct from the impossible census. No repository changes are proposed. Separately, DER-14503 is the degree-generic alternating simplicial cochain first slice toward IMG-01; general non-abelian presheaf cohomology remains open on IMG-01.

**statement500:** Every Heyting truth lattice with at most four elements validates WLEM. Failure at p requires five distinct values: 0, ¬p, ¬¬p, their join, and 1. The upsets of a root with two tips attain five. Thus the required three- or four-value countermodel does not exist, regardless of the closure and gluing equivalences.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "Frozen CH3 including its required finite Heyting countermodel census; the negative concerns that necessary clause, not either Lean gluing or closure equivalence in isolation.",
  "counterexample": "On the required 3-chain the WLEM column is (1,1,1). Every four-element alternative is either a chain or the Boolean diamond and also has constant-top WLEM. This rules out the entire stated countermodel class.",
  "lean_theorems": [
    "DER14502Census.TruthTerms",
    "DER14502Census.small_wlem"
  ],
  "terms": [
    "The size bound counts truth values, not worlds.",
    "Negation is Heyting pseudocomplement, disjunction is join, and failure means value different from top.",
    "The five-value fork-upset test is a sharpness control only."
  ],
  "blockers": [
    "The frozen census requires an impossible WLEM failure, so the requested retirements cannot be confirmed by claim_v1."
  ],
  "statement500": "Every Heyting truth lattice with at most four elements validates WLEM. Failure at p requires five distinct values: 0, ¬p, ¬¬p, their join, and 1. The upsets of a root with two tips attain five. Thus the required three- or four-value countermodel does not exist, regardless of the closure and gluing equivalences."
}
```