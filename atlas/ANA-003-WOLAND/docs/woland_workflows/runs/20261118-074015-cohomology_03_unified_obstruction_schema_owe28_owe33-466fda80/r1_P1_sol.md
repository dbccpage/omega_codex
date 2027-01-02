**Proposed verdict: REFUTED for `claim_v1`.** The required finite countermodel does not exist at either of the stated sizes. The sign-family equivalence itself is valid; it does not imply that either proposed truth lattice refutes WLEM.

## Exact finite statement and direct proof

A necessary part of `claim_v1` is that there is a valuation \(p\) in the three-element Heyting chain or in a four-element Heyting algebra for which \(\neg p\vee\neg\neg p\ne 1\). In fact,
\[
\forall H\text{ a Heyting algebra with }|H|\in\{3,4\},\quad
\forall x\in H,\quad (x\to0)\vee((x\to0)\to0)=1.
\]

In a chain, if \(x=0\) then \(\neg x=1\). If \(x>0\), its meet with every nonzero element is nonzero, so \(\neg x=0\) and \(\neg\neg x=1\). In a four-element lattice, the two elements other than \(0,1\) are either comparable, giving a chain, or incomparable, giving the Boolean diamond. In the diamond, negation is Boolean complementation, so WLEM again has value \(1\) everywhere. This exhausts the proposed sizes.

The smallest replacement is the **five-element** Heyting algebra of upward-closed sets of a three-world fork. Write the worlds as \(r,l,t\), with \(r<l\) and \(r<t\). With \(p=\{l\}\), one has \(\neg p=\{t\}\) and \(\neg\neg p=\{l\}\), so their join omits \(r\). In the sign-family interpretation, a pair of endpoint values at \(r\) must persist to both successors. Naturality requires equal values at \(l\) and opposite values at \(t\). Each successor has a natural section, but no pair chosen at \(r\) extends to both. This is a corrected diagnostic, not a countermodel of either size required by `claim_v1`.

## What survives constructively

For the sign family, encode an ordered apart Bool pair by its first bit. Identity preserves that bit and `negIso` flips it. Given a sign witness, all sign witnesses act alike: conflicting signs would give both \(p\) and \(\neg p\). A nonempty walk supplies such a witness. Transport along a loop is then the identity, since every step crosses to the other object and the return transport is inverse to the outbound transport. Thus `LocalLoopPairs` holds without deciding \(p\).

If a natural section exists, decide equality of its two Bool values. Equality rules out a negative sign witness, giving \(\neg\neg p\); inequality rules out a positive sign witness, giving \(\neg p\). Conversely, \(\neg p\) permits the opposite-bit section, and \(\neg\neg p\) permits the equal-bit section. Neither branch requires producing a sign witness. The Lean block proves this in Bool coordinates. It also shows that **if** gauge completeness in Part 1 is imposed on every `D` with the single-loop obstruction type, then that completeness already implies WLEM on this comparison class.

For the closure comparison, the direct transport argument is separate. A walk in the free closure expands to an original walk with the same transport. For the related closure, soundness makes transport independent of representatives; for existential witness comparisons, eliminate the quotient into a proposition rather than choosing representatives. This preserves fixedness and fixed-point-freeness. Naturality extends by composition and inversion, and restricts along the original arrows. The argument compares **inhabitation** of loop-witness types, not the types of walk presentations themselves. For routed gluing, transport a supplied loop-fixed root pair along each specified route. The loop consisting of the route to the source, the original arrow, and the inverse route from the target proves naturality. Neither argument uses WLEM.

## Bounded Rust replay file

The shared harness tests synthetic report tables, binary parity covers, and signed component transport. It checks fixed rank and Betti counts as well as negative controls. The truth-table test checks all three admissible lattice shapes and separately checks the five-element diagnostic. These are proposed replay tests, not claimed execution results or checks of the repository's named report tables.

```rust
fn bit(i: usize) -> usize {
    1usize
        .checked_shl(u32::try_from(i).expect("shift does not fit u32"))
        .expect("shift does not fit usize")
}

fn has(m: usize, i: usize) -> bool {
    m & bit(i) != 0
}

trait LocalGlobalCheck {
    fn local(&self) -> bool;
    fn global(&self) -> bool;
    fn obstruction(&self) -> bool;
}

fn check(x: &impl LocalGlobalCheck, local: bool, global: bool, obstruction: bool) {
    assert_eq!(x.local(), local);
    assert_eq!(x.global(), global);
    assert_eq!(x.obstruction(), obstruction);
    assert_eq!(global, !obstruction);
}

struct Reports<'a> {
    key_count: usize,
    key: &'a [usize],
    readout: &'a [bool],
}

impl LocalGlobalCheck for Reports<'_> {
    fn local(&self) -> bool {
        assert_eq!(self.key.len(), self.readout.len());
        assert!(self.key.iter().all(|&k| k < self.key_count));
        true
    }
    fn global(&self) -> bool {
        (0..bit(self.key_count)).any(|decoder| {
            (0..self.key.len()).all(|i| has(decoder, self.key[i]) == self.readout[i])
        })
    }
    fn obstruction(&self) -> bool {
        (0..self.key.len()).any(|i| {
            (0..self.key.len()).any(|j| {
                self.key[i] == self.key[j] && self.readout[i] != self.readout[j]
            })
        })
    }
}

#[test]
fn checked_reports() {
    for keys in 0..bit(2) {
        for values in 0..bit(2) {
            let k = [usize::from(has(keys, 0)), usize::from(has(keys, 1))];
            let v = [has(values, 0), has(values, 1)];
            let bad = k[0] == k[1] && v[0] != v[1];
            check(&Reports { key_count: 2, key: &k, readout: &v }, true, !bad, bad);
        }
    }
    let v = [false, true, true, false];
    for k in [[0, 0, 1, 1], [0, 1, 0, 1]] {
        check(&Reports { key_count: 2, key: &k, readout: &v }, true, false, true);
    }
    check(
        &Reports { key_count: 4, key: &[0, 1, 2, 3], readout: &v },
        true, true, false,
    );
}

fn rank(rows: impl IntoIterator<Item = usize>, width: usize) -> usize {
    let mut pivots = vec![0usize; width];
    let mut r = 0usize;
    for mut row in rows {
        assert!(row < bit(width));
        for i in (0..width).rev() {
            if has(row, i) {
                if pivots[i] == 0 {
                    pivots[i] = row;
                    r = r.checked_add(1).expect("rank overflow");
                    break;
                }
                row ^= pivots[i];
            }
        }
    }
    r
}

struct Parity<'a> {
    vars: usize,
    rows: &'a [(usize, bool)],
}

impl LocalGlobalCheck for Parity<'_> {
    fn local(&self) -> bool {
        self.rows.iter().all(|&(m, b)| m != 0 || !b)
    }
    fn global(&self) -> bool {
        (0..bit(self.vars)).any(|s| {
            self.rows.iter().all(|&(m, b)| ((m & s).count_ones() & 1 != 0) == b)
        })
    }
    fn obstruction(&self) -> bool {
        (0..bit(self.rows.len())).any(|q| {
            let mut sum = (0usize, false);
            for (i, &(m, b)) in self.rows.iter().enumerate() {
                if has(q, i) {
                    sum = (sum.0 ^ m, sum.1 ^ b);
                }
            }
            sum == (0, true)
        })
    }
}

#[test]
fn checked_parity() {
    for a in 0..bit(1) {
        for b in 0..bit(1) {
            for rhs in 0..bit(2) {
                let u = has(rhs, 0);
                let v = has(rhs, 1);
                let rows = [(a, u), (b, v)];
                let local = (a != 0 || !u) && (b != 0 || !v);
                let global = local && (a != b || u == v);
                check(&Parity { vars: 1, rows: &rows }, local, global, !global);
            }
        }
    }

    let fixtures: [(usize, &[usize], usize, usize); 3] = [
        (9, &[7, 56, 448, 73, 146, 292], 5, 6),
        (6, &[21, 41, 38, 26], 3, 4),
        (3, &[3, 6, 5], 2, 3),
    ];
    for (n, masks, r, r_aug) in fixtures {
        let good: Vec<_> = masks.iter().map(|&m| (m, false)).collect();
        let mut bad = good.clone();
        bad.last_mut().expect("nonempty cover").1 = true;
        assert_eq!(rank(masks.iter().copied(), n), r);
        assert_eq!(
            rank(
                bad.iter().map(|&(m, b)| if b { m | bit(n) } else { m }),
                n.checked_add(1).expect("augmented width overflow")
            ),
            r_aug
        );
        check(&Parity { vars: n, rows: &good }, true, true, false);
        check(&Parity { vars: n, rows: &bad }, true, false, true);
    }
    check(&Parity { vars: 3, rows: &[(3, true), (6, true)] }, true, true, false);
}

struct Routed<'a> {
    n: usize,
    links: &'a [(usize, usize, bool)],
}

impl Routed<'_> {
    fn agrees(&self, s: usize) -> bool {
        self.links.iter().all(|&(u, v, flip)| (has(s, u) ^ has(s, v)) == flip)
    }

    fn reachable(&self, root: usize) -> Vec<[bool; 2]> {
        let mut r = vec![[false; 2]; self.n];
        r[root][0] = true;
        let bound = self.n.checked_mul(2).expect("lift size overflow");
        for _ in 0..=bound {
            let mut next = r.clone();
            for &(u, v, flip) in self.links {
                for i in 0usize..2 {
                    let j = i ^ usize::from(flip);
                    next[v][j] |= r[u][i];
                    next[u][j] |= r[v][i];
                }
            }
            if next == r {
                return r;
            }
            r = next;
        }
        panic!("lift closure did not stabilize");
    }

    fn glue_routes(&self) -> Option<usize> {
        let mut seen = vec![false; self.n];
        let mut s = 0usize;
        for root in 0..self.n {
            if !seen[root] {
                let r = self.reachable(root);
                for (v, [even, odd]) in r.into_iter().enumerate() {
                    if even && odd {
                        return None;
                    }
                    if even || odd {
                        seen[v] = true;
                        if odd {
                            s |= bit(v);
                        }
                    }
                }
            }
        }
        assert!(self.agrees(s));
        Some(s)
    }

    fn betti(&self) -> (usize, usize) {
        let r = rank(self.links.iter().map(|&(u, v, _)| bit(u) ^ bit(v)), self.n);
        (
            self.n.checked_sub(r).expect("rank exceeds vertices"),
            self.links.len().checked_sub(r).expect("rank exceeds links"),
        )
    }
}

impl LocalGlobalCheck for Routed<'_> {
    fn local(&self) -> bool {
        self.links.iter().all(|&(u, v, _)| u < self.n && v < self.n)
    }
    fn global(&self) -> bool {
        (0..bit(self.n)).any(|s| self.agrees(s))
    }
    fn obstruction(&self) -> bool {
        (0..self.n).any(|a| self.reachable(a)[a][1])
    }
}

fn check_routed(d: &Routed<'_>, global: bool, betti: (usize, usize)) {
    check(d, true, global, !global);
    assert_eq!(d.glue_routes().is_some(), global);
    assert_eq!(d.betti(), betti);
}

#[test]
fn checked_routed() {
    for mask in 0..bit(2) {
        let mut links = Vec::new();
        if has(mask, 0) {
            links.push((0, 0, false));
        }
        if has(mask, 1) {
            links.push((0, 0, true));
        }
        check_routed(&Routed { n: 1, links: &links }, !has(mask, 1), (1, links.len()));
    }
    check_routed(&Routed { n: 2, links: &[(0, 1, false)] }, true, (1, 0));
    check_routed(&Routed { n: 2, links: &[(0, 1, true)] }, true, (1, 0));
    check_routed(
        &Routed { n: 2, links: &[(0, 1, false), (0, 1, true)] },
        false, (1, 1),
    );
    for last in [false, true] {
        let links = [(0, 1, false), (1, 2, false), (2, 3, false), (3, 0, last)];
        check_routed(&Routed { n: 4, links: &links }, !last, (1, 1));
    }
}

fn neg(elements: &[usize], p: usize) -> usize {
    let n = elements.iter().copied().filter(|&q| p & q == 0).fold(0, |a, q| a | q);
    assert!(elements.contains(&n));
    for &q in elements {
        assert_eq!(p & q == 0, q & n == q);
    }
    n
}

fn check_truth(elements: &[usize], future: &[usize], expected: &[usize]) {
    let top = bit(future.len()).checked_sub(1).expect("top mask underflow");
    assert_eq!(elements.len(), expected.len());
    assert!(elements.contains(&0) && elements.contains(&top));
    for &p in elements {
        assert_eq!(p & top, p);
        for &q in elements {
            assert!(elements.contains(&(p & q)));
            assert!(elements.contains(&(p | q)));
        }
        for (i, &f) in future.iter().enumerate() {
            assert!(!has(p, i) || p & f == f);
        }
    }
    for (&p, &want) in elements.iter().zip(expected.iter()) {
        let np = neg(elements, p);
        let nn = neg(elements, np);
        assert_eq!(np | nn, want);
        let mut gluing = 0usize;
        for (i, &f) in future.iter().enumerate() {
            let mut present = Vec::new();
            if has(p, i) {
                present.push((0, 1, false));
            }
            if has(np, i) {
                present.push((0, 1, true));
            }
            let b1 = if present.is_empty() { 2 } else { 1 };
            check_routed(&Routed { n: 2, links: &present }, true, (b1, 0));
            let section = (0..bit(2)).any(|s| {
                let same = has(s, 0) == has(s, 1);
                (f & p == 0 || same) && (f & np == 0 || !same)
            });
            if section {
                gluing |= bit(i);
            }
        }
        assert_eq!(gluing, want);
    }
}

#[test]
fn checked_heyting_sizes_and_sign_gluing() {
    check_truth(&[0, 2, 3], &[3, 2], &[3, 3, 3]);
    check_truth(&[0, 4, 6, 7], &[7, 6, 4], &[7, 7, 7, 7]);
    check_truth(&[0, 1, 2, 3], &[1, 2], &[3, 3, 3, 3]);
    check_truth(&[0, 2, 4, 6, 7], &[7, 2, 4], &[7, 6, 6, 7, 7]);
}
```

## Core Lean replay file

The first namespace checks the finite truth tables. The second presents the sign family in pair coordinates, including formal walks and the exact WLEM equivalence. It does not stand in for an audit against the repository's `HFamily` or closure declarations.

```lean
namespace DER14502Finite

inductive C3 where
  | zero | mid | top

def c3Neg : C3 → C3
  | .zero => .top
  | _ => .zero

def c3Join : C3 → C3 → C3
  | .top, _ => .top
  | _, .top => .top
  | .mid, _ => .mid
  | _, .mid => .mid
  | .zero, .zero => .zero

theorem chain3_wlem (p : C3) :
    c3Join (c3Neg p) (c3Neg (c3Neg p)) = .top := by
  cases p <;> rfl

inductive C4 where
  | zero | lo | hi | top

def c4Neg : C4 → C4
  | .zero => .top
  | _ => .zero

def c4Join : C4 → C4 → C4
  | .top, _ => .top
  | _, .top => .top
  | .hi, _ => .hi
  | _, .hi => .hi
  | .lo, _ => .lo
  | _, .lo => .lo
  | .zero, .zero => .zero

theorem chain4_wlem (p : C4) :
    c4Join (c4Neg p) (c4Neg (c4Neg p)) = .top := by
  cases p <;> rfl

def diamondNeg (p : Bool × Bool) : Bool × Bool :=
  (!p.1, !p.2)

def diamondJoin (p q : Bool × Bool) : Bool × Bool :=
  (p.1 || q.1, p.2 || q.2)

theorem diamond4_wlem (p : Bool × Bool) :
    diamondJoin (diamondNeg p) (diamondNeg (diamondNeg p)) = (true, true) := by
  cases p with
  | mk x y => cases x <;> cases y <;> rfl

inductive Fork5 where
  | zero | left | right | both | top

def forkNeg : Fork5 → Fork5
  | .zero => .top
  | .left => .right
  | .right => .left
  | .both => .zero
  | .top => .zero

def forkJoin : Fork5 → Fork5 → Fork5
  | .top, _ => .top
  | _, .top => .top
  | .zero, y => y
  | x, .zero => x
  | .left, .left => .left
  | .right, .right => .right
  | _, _ => .both

theorem fork5_wlem_fails :
    forkJoin (forkNeg .left) (forkNeg (forkNeg .left)) = .both ∧
      forkJoin (forkNeg .left) (forkNeg (forkNeg .left)) ≠ .top := by
  constructor
  · rfl
  · intro h
    cases h

end DER14502Finite

namespace DER14502Sign

private theorem bit_ne_neg (x : Bool) : x ≠ !x := by
  cases x <;> intro h <;> cases h

abbrev ApartPair := {q : Bool × Bool // q.1 ≠ q.2}

def pairOf (x : Bool) : ApartPair := ⟨(x, !x), bit_ne_neg x⟩

theorem pairOf_first (q : ApartPair) : pairOf q.val.1 = q := by
  apply Subtype.ext
  cases q with
  | mk q h =>
    cases q with
    | mk x y =>
      cases x <;> cases y
      · exact False.elim (h rfl)
      · rfl
      · rfl
      · exact False.elim (h rfl)

inductive SignWitness (p : Prop) : Type where
  | pos : p → SignWitness p
  | neg : (¬ p) → SignWitness p

def act {p : Prop} (q : SignWitness p) (x : Bool) : Bool :=
  match q with
  | .pos _ => x
  | .neg _ => !x

private theorem act_invol {p : Prop} (q : SignWitness p) (x : Bool) :
    act q (act q x) = x := by
  cases q <;> cases x <;> rfl

private theorem act_eq {p : Prop} (q r : SignWitness p) (x : Bool) :
    act q x = act r x := by
  cases q with
  | pos hp =>
    cases r with
    | pos hr => rfl
    | neg hn => exact False.elim (hn hp)
  | neg hn =>
    cases r with
    | pos hp => exact False.elim (hn hp)
    | neg hr => rfl

abbrev HSec := Bool → Bool

def HIsNatural {p : Prop} (s : HSec) : Prop :=
  ∀ q : SignWitness p, s true = act q (s false)

inductive Walk (p : Prop) : Bool → Bool → Type where
  | nil (a : Bool) : Walk p a a
  | fwd {b : Bool} : SignWitness p → Walk p true b → Walk p false b
  | rev {b : Bool} : SignWitness p → Walk p false b → Walk p true b

def walkAct {p : Prop} {a b : Bool} (w : Walk p a b) (x : Bool) : Bool :=
  match w with
  | .nil _ => x
  | .fwd q t => walkAct t (act q x)
  | .rev q t => walkAct t (act q x)

theorem natural_walk {p : Prop} {s : HSec} (h : HIsNatural (p := p) s)
    {a b : Bool} (w : Walk p a b) : walkAct w (s a) = s b := by
  induction w with
  | nil a => rfl
  | fwd q t ih =>
    exact (congrArg (walkAct t) (h q).symm).trans ih
  | rev q t ih =>
    have hq : act q (s true) = s false :=
      (congrArg (act q) (h q)).trans (act_invol q (s false))
    exact (congrArg (walkAct t) hq).trans ih

def fromFalse {p : Prop} (q : SignWitness p) (x : Bool) : HSec
  | false => x
  | true => act q x

private theorem fromFalse_natural {p : Prop} (q : SignWitness p) (x : Bool) :
    HIsNatural (fromFalse q x) :=
  fun r => act_eq q r x

theorem loop_transport {p : Prop} {a : Bool} (w : Walk p a a) (x : Bool) :
    walkAct w x = x := by
  cases w with
  | nil => rfl
  | fwd q t =>
    exact natural_walk (fromFalse_natural q x) (.fwd q t)
  | rev q t =>
    have h := natural_walk (fromFalse_natural q (act q x)) (Walk.rev q t)
    change walkAct (Walk.rev q t) (act q (act q x)) = act q (act q x) at h
    rw [act_invol q x] at h
    exact h

def LocalLoopPairs (p : Prop) : Prop :=
  ∀ a : Bool, ∃ x : Bool, ∀ w : Walk p a a, walkAct w x = x

theorem signPropFamily_localLoopPairs (p : Prop) : LocalLoopPairs p :=
  fun _ => ⟨false, fun w => loop_transport w false⟩

def SignGluing : Prop :=
  ∀ p : Prop, LocalLoopPairs p → ∃ s : HSec, HIsNatural (p := p) s

def WLEM : Prop := ∀ p : Prop, ¬ p ∨ ¬ ¬ p

theorem unrestrictedGluing_on_signFamilies_iff_wlem : SignGluing ↔ WLEM := by
  constructor
  · intro glue p
    obtain ⟨s, hn⟩ := glue p (signPropFamily_localLoopPairs p)
    cases (inferInstance : Decidable (s true = s false)) with
    | isTrue he =>
      exact Or.inr (fun np => bit_ne_neg (s false) (he.symm.trans (hn (.neg np))))
    | isFalse he =>
      exact Or.inl (fun hp => he (hn (.pos hp)))
  · intro wlem p _
    cases wlem p with
    | inl np =>
      refine ⟨fun a => a, ?_⟩
      intro q
      cases q with
      | pos hp => exact False.elim (np hp)
      | neg h => rfl
    | inr nnp =>
      refine ⟨fun _ => false, ?_⟩
      intro q
      cases q with
      | pos h => rfl
      | neg np => exact False.elim (nnp np)

def LoopObstruction (p : Prop) : Type :=
  Σ a : Bool, {w : Walk p a a // ∀ x : Bool, walkAct w x ≠ x}

theorem sign_loop_obstruction_absurd (p : Prop) (o : LoopObstruction p) : False :=
  o.2.property false (loop_transport o.2.val false)

theorem sign_loop_completeness_implies_wlem
    (complete : ∀ p : Prop, (LoopObstruction p → Empty) →
      ∃ s : HSec, HIsNatural (p := p) s) : WLEM :=
  unrestrictedGluing_on_signFamilies_iff_wlem.mp
    (fun p _ => complete p (fun o => False.elim (sign_loop_obstruction_absurd p o)))

end DER14502Sign
```

**Terms and retirement status.** The refutation holds for genuine Heyting truth lattices at the frozen sizes. The proposed `PRICED` result is exact for **unrouted sign families**, not for unrestricted gluing on arbitrary `HFamily` inputs. The closure transport argument supports the intended `OWE-33` equivalence on witness inhabitation, but this run does not confirm `DISCHARGED_BY DER-14502` against the host declarations. No repository retirement or file change is asserted. `DER-14503` is the degree-generic alternating simplicial cochain first slice toward `IMG-01`; general non-abelian presheaf cohomology remains open there.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "The frozen finite census requires a WLEM failure in the three-element Heyting chain or a four-element Heyting truth lattice. Every eligible lattice validates WLEM. The sign-family equivalence is proved separately in Bool pair coordinates.",
  "counterexample": "The entire prescribed rival class is ruled out: the three-element chain, four-element chain, and four-element Boolean diamond all give WLEM value 1 at every input. A five-element fork gives WLEM value {l,t} below the top {r,l,t}, but is outside the frozen census.",
  "lean_theorems": [
    "DER14502Finite.chain3_wlem",
    "DER14502Finite.chain4_wlem",
    "DER14502Finite.diamond4_wlem",
    "DER14502Finite.fork5_wlem_fails",
    "DER14502Sign.pairOf_first",
    "DER14502Sign.natural_walk",
    "DER14502Sign.loop_transport",
    "DER14502Sign.signPropFamily_localLoopPairs",
    "DER14502Sign.unrestrictedGluing_on_signFamilies_iff_wlem",
    "DER14502Sign.sign_loop_obstruction_absurd",
    "DER14502Sign.sign_loop_completeness_implies_wlem"
  ],
  "terms": [
    "Heyting pseudocomplement with the specified finite cardinalities",
    "Identity and negation on the two ordered apart Bool pairs",
    "Sound closure transport, with comparison of witness inhabitation rather than walk presentations",
    "Routed transport with supplied component routes and loop-fixed root pairs"
  ],
  "blockers": [
    "The frozen small-lattice countermodel requirement is false.",
    "Rust and Lean replay were not executed in this run.",
    "Repository declaration matching and OWE-33 retirement were not audited."
  ],
  "statement500": "Every three- or four-element Heyting algebra validates WLEM, so the required finite countermodels do not exist. The five-element fork refutes WLEM and exhibits the sign gluing failure. Constructively, unrouted gluing on the two-object sign families is equivalent to WLEM; transport along supplied component routes uses no WLEM."
}
```