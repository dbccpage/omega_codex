**Exact finite statement.** For every finite transcript \(T\) of Boolean answers on pairs of naturals and every \(n\), agreement of all consistent actors on equality below \(n\) is equivalent to sharpness of the stated `closureEval` for every consistent actor. It is also equivalent to existence of a common sharp evaluator. On the separate rung, for every well-formed regime whose form arities are all one, and all naturals \(i,j\), the unary test is true exactly when a well-formed context separates \(i,j\), and false exactly when every well-formed context gives equivalent derivability. These statements include the two transcript controls and the two rung controls in `claim_v1`.

I propose **UNKNOWN for the full frozen deliverable**, not a refutation. The direct proof establishes the mathematical statements above. The supplied text does not define the host label, demand, first-index, or replay predicates. The standalone proof therefore states the transport terms explicitly rather than assigning reconstructed meanings to those host identifiers. Neither code block was executed in this run.

### Direct proof

**Transcript.** When processing a positive answer \((u,v)\), put \(a=\mathrm{cls}(\mathrm{rest},u)\) and \(b=\mathrm{cls}(\mathrm{rest},v)\). The merge sends \(b\) to \(a\) and fixes every other representative. Two outputs agree precisely when their inputs already agree or the two inputs are \(a,b\) in either order. This characterization works even when \(a=b\).

Induction on the transcript now proves that equal representatives imply an `EqvSame` proof: in the two new cases, concatenate two tail equivalences with the new positive step, in the appropriate direction. Conversely, equality of representatives contains every positive step and is reflexive, symmetric, and transitive. Thus it contains `EqvSame`.

Every consistent actor respects every positive step and hence respects `EqvSame`. This gives `consistent_factors_cls`. The representative itself answers every positive query correctly. If it identified the endpoints of a negative query, factorization through any supplied consistent actor would contradict that actor's negative answer. Hence the representative is consistent whenever the transcript has a consistent actor. Apply `Fixes` to this representative and the given actor to get sharpness. In the other direction, compare the two actors through the common evaluator's Boolean value. On inconsistent transcripts both universal statements are vacuous; no actor is selected.

The chain links all three vertices, but lookup alone does not report \((0,2)\). The bridge links \(0\) and \(1\) via \(2\); filtering to endpoints below two deletes both steps.

**Rung.** A well-formed context has slot-list length equal to its form's arity and contains `none`. At arity one its list must therefore be `[none]`. Conversely, every in-range unary form gives such a context. Plugging yields exactly the instances inspected by the Boolean test. Decidability of instance derivability identifies Boolean disagreement with a negated equivalence. The false case follows pointwise: any context whose derivability propositions were not equivalent would give a true test. This uses no conversion of an arbitrary double negation into an existential.

A single binary instance \((0,[0,0])\) separates \(0,1\) in the context with two holes, but yields no unary hit. A lone malformed instance \((0,[0])\) yields a unary hit but cannot be produced by any well-formed binary context.

### Exact census targets

- Of the 27 transcripts, **24** have consistent actors and **14** determine a unique partition. The literal `Fixes` count is **17**, including the three inconsistent transcripts. Sharpness holds for all 14 nonvacuous fixing transcripts and universally for all 17 literal fixing transcripts. Among consistent transcripts there are **3** nontransitive lookups, all two-step positive chains. Across *all* transcripts there are **6**: the other three have a contradictory negative answer.
- For exactly two queries, three of the four answer patterns determine a partition: `TT`, `TF`, and `FT`. With three queries, precisely the five partition tables work. With fewer than two queries no partition is determined. On four vertices, of the 20 three-step subsets, exactly the four triangles omit a vertex; the other **16** are spanning trees.
- The uniform-rule census has **16** one-form regimes and **128** two-form regimes, with zero separation discrepancies. The Rust file also checks both existential aggregates on every subset of the three ordered requirements \(i<j\). For binary forms, fix an unordered pair \(i,j\). Nonseparation is equivalent to equality of rows \(i,j\) and equality of columns \(i,j\). These equalities leave a free \(2\times2\) table, giving 16 nonseparating tables and 496 separating tables. All unary tests are false, so there are **1,488 unordered** or **2,976 ordered** regime-pair discrepancies.

```rust
// rustc --edition 2021 --test stage8_problem2.rs
fn add(a: usize, b: usize) -> usize {
    a.checked_add(b).expect("addition overflow")
}
fn mul(a: usize, b: usize) -> usize {
    a.checked_mul(b).expect("multiplication overflow")
}
fn sub(a: usize, b: usize) -> usize {
    a.checked_sub(b).expect("subtraction underflow")
}
fn div(a: usize, b: usize) -> usize {
    a.checked_div(b).expect("division refused")
}
fn rem(a: usize, b: usize) -> usize {
    a.checked_rem(b).expect("remainder refused")
}
fn pow(a: usize, n: usize) -> usize {
    (0..n).fold(1, |p, _| mul(p, a))
}
fn bit(mask: usize, k: usize) -> bool {
    let s = u32::try_from(k).expect("shift conversion refused");
    let b = 1usize.checked_shl(s).expect("shift refused");
    mask & b != 0
}
fn bump(x: &mut usize) {
    *x = add(*x, 1);
}
fn pairs(n: usize) -> Vec<(usize, usize)> {
    (0..n).flat_map(|i| (add(i, 1)..n).map(move |j| (i, j))).collect()
}

type Probe = (usize, usize, bool);

fn cls(t: &[Probe], x: usize) -> usize {
    match t.split_first() {
        None => x,
        Some((&(u, v, yes), tail)) => {
            let a = cls(tail, x);
            if yes && a == cls(tail, v) { cls(tail, u) } else { a }
        }
    }
}
fn closure(t: &[Probe], x: usize, y: usize) -> bool {
    cls(t, x) == cls(t, y)
}
fn lookup(t: &[Probe], x: usize, y: usize) -> bool {
    x == y || t.iter().any(|&(u, v, yes)| {
        yes && ((x == u && y == v) || (x == v && y == u))
    })
}
fn partitions(n: usize) -> Vec<Vec<usize>> {
    let mut ps = vec![Vec::new()];
    for _ in 0..n {
        let mut next = Vec::new();
        for p in ps {
            let fresh = p.iter().copied().max().map_or(0, |m| add(m, 1));
            for k in 0..=fresh {
                let mut q = p.clone();
                q.push(k);
                next.push(q);
            }
        }
        ps = next;
    }
    ps
}
fn consistent(t: &[Probe], p: &[usize]) -> bool {
    t.iter().all(|&(u, v, yes)| (p[u] == p[v]) == yes)
}
fn all_pairs(n: usize, f: impl Fn(usize, usize) -> bool) -> bool {
    (0..n).all(|i| (0..n).all(|j| f(i, j)))
}
fn probe_census_row(t: &[Probe], ps: &[Vec<usize>], n: usize)
    -> (usize, bool, bool, bool)
{
    let ok: Vec<_> = ps.iter().filter(|p| consistent(t, p)).collect();
    let fixes = ok.first().map_or(true, |p| {
        ok.iter().all(|q| all_pairs(n, |i, j| (p[i] == p[j]) == (q[i] == q[j])))
    });
    let sharp = ok.iter().all(|p| all_pairs(n, |i, j| closure(t, i, j) == (p[i] == p[j])));
    let lookup_sharp = ok.iter().all(|p| all_pairs(n, |i, j| lookup(t, i, j) == (p[i] == p[j])));
    (ok.len(), fixes, sharp, lookup_sharp)
}
fn nontransitive(t: &[Probe], n: usize) -> bool {
    (0..n).any(|x| (0..n).any(|y| (0..n).any(|z| {
        lookup(t, x, y) && lookup(t, y, z) && !lookup(t, x, z)
    })))
}

#[test]
fn checked_probe_census() {
    let ps = partitions(3);
    assert_eq!(ps.len(), 5);
    let mut satisfiable = 0;
    let mut literal_fixes = 0;
    let mut literal_sharp = 0;
    let mut unique = 0;
    let mut lookup_failures = 0;
    let mut raw_nontransitive = 0;
    let mut consistent_nontransitive = 0;
    for mut code in 0..pow(3, 3) {
        let mut t = Vec::new();
        for (u, v) in pairs(3) {
            match rem(code, 3) {
                0 => (),
                1 => t.push((u, v, true)),
                2 => t.push((u, v, false)),
                _ => unreachable!(),
            }
            code = div(code, 3);
        }
        let (m, fixes, sharp, lookup_sharp) = probe_census_row(&t, &ps, 3);
        assert_eq!(fixes, sharp);
        assert_eq!(fixes, m <= 1);
        if m != 0 { bump(&mut satisfiable); }
        if fixes { bump(&mut literal_fixes); }
        if sharp { bump(&mut literal_sharp); }
        if m == 1 {
            bump(&mut unique);
            if !lookup_sharp {
                assert_eq!(t.len(), 2);
                assert!(t.iter().all(|e| e.2));
                bump(&mut lookup_failures);
            }
        }
        if nontransitive(&t, 3) {
            bump(&mut raw_nontransitive);
            if m != 0 { bump(&mut consistent_nontransitive); }
        }
    }
    assert_eq!((satisfiable, literal_fixes, literal_sharp, unique), (24, 17, 17, 14));
    assert_eq!((lookup_failures, raw_nontransitive, consistent_nontransitive), (3, 6, 3));

    let chain = [(0, 1, true), (1, 2, true)];
    assert!(chain.len() < 3);
    assert_eq!(probe_census_row(&chain, &ps, 3), (1, true, true, false));
    assert!(!lookup(&chain, 0, 2));
    let bridge = [(0, 2, true), (1, 2, true)];
    assert_eq!(probe_census_row(&bridge, &ps, 2), (1, true, true, false));
    let restricted: Vec<_> = bridge.iter().copied().filter(|e| e.0 < 2 && e.1 < 2).collect();
    assert!(closure(&bridge, 0, 1));
    assert!(!closure(&restricted, 0, 1));

    let ps = partitions(4);
    assert_eq!(ps.len(), 15);
    let pp = pairs(4);
    let mut triples = 0;
    let mut trees = 0;
    for mask in 0..pow(2, pp.len()) {
        let t: Vec<_> = pp.iter().enumerate().filter(|(k, _)| bit(mask, *k))
            .map(|(_, &(u, v))| (u, v, true)).collect();
        if t.len() != 3 { continue; }
        bump(&mut triples);
        let tree = (0..4).all(|x| t.iter().any(|e| e.0 == x || e.1 == x));
        let (m, fixes, sharp, lookup_sharp) = probe_census_row(&t, &ps, 4);
        assert_eq!((fixes, sharp, lookup_sharp), (tree, tree, false));
        assert_eq!(m, if tree { 1 } else { 2 });
        if tree { bump(&mut trees); }
    }
    assert_eq!((triples, trees), (20, 16));
}

struct Regime {
    data: usize,
    forms: Vec<usize>,
    insts: Vec<(usize, Vec<usize>)>,
    rules: Vec<usize>,
}
fn wf(r: &Regime) -> bool {
    r.forms.iter().all(|&a| a >= 1)
        && r.rules.iter().all(|&f| f < r.forms.len())
        && r.insts.iter().all(|(f, xs)| {
            r.forms.get(*f) == Some(&xs.len()) && xs.iter().all(|&x| x < r.data)
        })
}
fn derives(r: &Regime, f: usize, xs: &[usize]) -> bool {
    r.rules.contains(&f) || r.insts.iter().any(|(g, ys)| *g == f && ys.as_slice() == xs)
}
fn unary(r: &Regime, i: usize, j: usize) -> bool {
    (0..r.forms.len()).any(|f| derives(r, f, &[i]) != derives(r, f, &[j]))
}
fn dec_slots(mut code: usize, radix: usize, len: usize) -> Vec<Option<usize>> {
    (0..len).map(|_| {
        let digit = rem(code, radix);
        code = div(code, radix);
        if digit == 0 { None } else { Some(sub(digit, 1)) }
    }).collect()
}
fn separable(r: &Regime, i: usize, j: usize) -> bool {
    let radix = add(r.data, 1);
    r.forms.iter().enumerate().any(|(f, &a)| {
        (0..pow(radix, a)).any(|code| {
            let slots = dec_slots(code, radix, a);
            if !slots.contains(&None) { return false; }
            let x: Vec<_> = slots.iter().map(|s| s.unwrap_or(i)).collect();
            let y: Vec<_> = slots.iter().map(|s| s.unwrap_or(j)).collect();
            derives(r, f, &x) != derives(r, f, &y)
        })
    })
}
fn subset(xs: &[(usize, Vec<usize>)], mask: usize) -> Vec<(usize, Vec<usize>)> {
    xs.iter().enumerate().filter(|(k, _)| bit(mask, *k))
        .map(|(_, x)| (*x).clone()).collect()
}

#[test]
fn checked_rung_census() {
    let reqs = pairs(3);
    for (forms, expected) in [(1, 16), (2, 128)] {
        let universe: Vec<_> = (0..forms)
            .flat_map(|f| (0..3).map(move |d| (f, vec![d]))).collect();
        let mut regimes = 0;
        let mut discrepancy = 0;
        let mut aggregate_discrepancy = 0;
        for mask in 0..pow(2, universe.len()) {
            for uniform in [false, true] {
                let r = Regime {
                    data: 3, forms: vec![1; forms], insts: subset(&universe, mask),
                    rules: if uniform { (0..forms).collect() } else { vec![] },
                };
                assert!(wf(&r));
                bump(&mut regimes);
                for i in 0..3 {
                    for j in 0..3 {
                        if unary(&r, i, j) != separable(&r, i, j) { bump(&mut discrepancy); }
                    }
                }
                let u: Vec<_> = reqs.iter().map(|&(i, j)| unary(&r, i, j)).collect();
                let s: Vec<_> = reqs.iter().map(|&(i, j)| separable(&r, i, j)).collect();
                for rm in 0..pow(2, reqs.len()) {
                    for wanted in [false, true] {
                        let aggregate = |v: &[bool]| {
                            v.iter().enumerate().any(|(k, &b)| bit(rm, k) && b == wanted)
                        };
                        if aggregate(&u) != aggregate(&s) { bump(&mut aggregate_discrepancy); }
                    }
                }
            }
        }
        assert_eq!((regimes, discrepancy, aggregate_discrepancy), (expected, 0, 0));
    }

    let universe: Vec<_> = (0..3)
        .flat_map(|i| (0..3).map(move |j| (0, vec![i, j]))).collect();
    assert_eq!(pow(2, universe.len()), 512);
    let mut unordered = 0;
    let mut ordered = 0;
    let mut by_pair = vec![0; reqs.len()];
    for mask in 0..pow(2, universe.len()) {
        let r = Regime { data: 3, forms: vec![2], insts: subset(&universe, mask), rules: vec![] };
        assert!(wf(&r));
        for i in 0..3 {
            for j in 0..3 {
                assert!(!unary(&r, i, j));
                if separable(&r, i, j) { bump(&mut ordered); }
            }
        }
        for (k, &(i, j)) in reqs.iter().enumerate() {
            if separable(&r, i, j) {
                bump(&mut unordered);
                bump(&mut by_pair[k]);
            }
        }
    }
    assert_eq!(by_pair, [496, 496, 496]);
    assert_eq!((unordered, ordered), (1488, 2976));

    let binary = Regime { data: 2, forms: vec![2], insts: vec![(0, vec![0, 0])], rules: vec![] };
    assert!(wf(&binary) && separable(&binary, 0, 1) && !unary(&binary, 0, 1));
    let malformed = Regime { data: 2, forms: vec![2], insts: vec![(0, vec![0])], rules: vec![] };
    assert!(!wf(&malformed) && unary(&malformed, 0, 1) && !separable(&malformed, 0, 1));
}
```

The standalone Lean file gives the direct proof and three explicit transport results. The latter cover a label represented by either polarity of the unary bit, an existential list aggregate, and the first hit of a stagewise equivalent predicate. They do not purport to define the host replay acceptance condition.

```lean
namespace RG2
namespace Probe

abbrev Tr := List (Nat × Nat × Bool)
abbrev Eval := Nat → Nat → Bool

def isPair (e : Nat × Nat × Bool) (x y : Nat) : Bool :=
  (decide (e.1 = x) && decide (e.2.1 = y)) ||
  (decide (e.1 = y) && decide (e.2.1 = x))

def sameT (T : Tr) (x y : Nat) : Bool :=
  decide (x = y) || T.any (fun e => isPair e x y && e.2.2)

def Sharp (n : Nat) (E : Eval) (p : Nat → Nat) : Prop :=
  ∀ x, x < n → ∀ y, y < n → (E x y = true ↔ p x = p y)

def Consistent (T : Tr) (p : Nat → Nat) : Prop :=
  ∀ e ∈ T, decide (p e.1 = p e.2.1) = e.2.2

def Fixes (n : Nat) (T : Tr) : Prop :=
  ∀ p q, Consistent T p → Consistent T q →
    ∀ x, x < n → ∀ y, y < n → (p x = p y ↔ q x = q y)

def merge (u v a : Nat) : Nat := if a = v then u else a

theorem merge_eq_iff (u v a b : Nat) :
    merge u v a = merge u v b ↔
      a = b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  constructor
  · intro h
    by_cases ha : a = v
    · by_cases hb : b = v
      · exact Or.inl (ha.trans hb.symm)
      · exact Or.inr (Or.inr ⟨ha, by simpa [merge, ha, hb] using h.symm⟩)
    · by_cases hb : b = v
      · exact Or.inr (Or.inl ⟨by simpa [merge, ha, hb] using h, hb⟩)
      · exact Or.inl (by simpa [merge, ha, hb] using h)
  · rintro (h | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [h]
    · subst a
      subst b
      by_cases h : u = v <;> simp [merge, h]
    · subst a
      subst b
      by_cases h : u = v <;> simp [merge, h]

def cls : Tr → Nat → Nat
  | [], z => z
  | (u, v, true) :: t, z => merge (cls t u) (cls t v) (cls t z)
  | (_, _, false) :: t, z => cls t z

def closureEval (T : Tr) : Eval := fun x y => decide (cls T x = cls T y)

inductive EqvSame (T : Tr) : Nat → Nat → Prop where
  | refl (x : Nat) : EqvSame T x x
  | step {u v : Nat} : (u, v, true) ∈ T → EqvSame T u v
  | symm {u v : Nat} : EqvSame T u v → EqvSame T v u
  | trans {u v w : Nat} : EqvSame T u v → EqvSame T v w → EqvSame T u w

theorem eqv_mono {T U : Tr} {x y : Nat}
    (hm : ∀ e ∈ T, e ∈ U) (h : EqvSame T x y) : EqvSame U x y := by
  induction h with
  | refl x => exact .refl x
  | step he => exact .step (hm _ he)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem cls_eq_cons {e : Nat × Nat × Bool} {t : Tr} {x y : Nat}
    (h : cls t x = cls t y) : cls (e :: t) x = cls (e :: t) y := by
  rcases e with ⟨u, v, b⟩
  cases b with
  | false => simpa only [cls] using h
  | true => exact (merge_eq_iff _ _ _ _).2 (Or.inl h)

theorem cls_eq_of_positive {T : Tr} {u v : Nat} (h : (u, v, true) ∈ T) :
    cls T u = cls T v := by
  induction T with
  | nil => simp at h
  | cons e t ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst e
      exact (merge_eq_iff _ _ _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact cls_eq_cons (ih ht)

theorem cls_eq_of_eqvSame {T : Tr} {x y : Nat} (h : EqvSame T x y) :
    cls T x = cls T y := by
  induction h with
  | refl _ => rfl
  | step he => exact cls_eq_of_positive he
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem eqvSame_of_cls_eq {T : Tr} {x y : Nat} (h : cls T x = cls T y) :
    EqvSame T x y := by
  induction T generalizing x y with
  | nil =>
    change x = y at h
    subst y
    exact .refl x
  | cons e t ih =>
    rcases e with ⟨u, v, b⟩
    cases b with
    | false =>
      simp only [cls] at h
      exact eqv_mono (fun _ hm => List.mem_cons_of_mem _ hm) (ih h)
    | true =>
      have lift (a b : Nat) (he : cls t a = cls t b) :
          EqvSame ((u, v, true) :: t) a b :=
        eqv_mono (fun _ hm => List.mem_cons_of_mem _ hm) (ih he)
      have huv : EqvSame ((u, v, true) :: t) u v := .step (by simp)
      simp only [cls] at h
      rcases (merge_eq_iff _ _ _ _).1 h with hxy | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact lift x y hxy
      · exact .trans (lift x u hx) (.trans huv (lift v y hy.symm))
      · exact .trans (lift x v hx) (.trans (.symm huv) (lift u y hy.symm))

theorem eqvSame_iff_closureEval (T : Tr) (x y : Nat) :
    EqvSame T x y ↔ closureEval T x y = true := by
  constructor
  · intro h
    simpa [closureEval] using cls_eq_of_eqvSame h
  · intro h
    exact eqvSame_of_cls_eq (by simpa [closureEval] using h)

theorem eqvSame_respected {T : Tr} {p : Nat → Nat} {x y : Nat}
    (hp : Consistent T p) (h : EqvSame T x y) : p x = p y := by
  induction h with
  | refl _ => rfl
  | step he => exact of_decide_eq_true (hp _ he)
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem consistent_factors_cls {T : Tr} {p : Nat → Nat} {x y : Nat}
    (hp : Consistent T p) (h : cls T x = cls T y) : p x = p y :=
  eqvSame_respected hp (eqvSame_of_cls_eq h)

theorem consistent_cls_of_consistent {T : Tr} {p : Nat → Nat}
    (hp : Consistent T p) : Consistent T (cls T) := by
  intro e he
  rcases e with ⟨u, v, b⟩
  cases b with
  | true =>
    change decide (cls T u = cls T v) = true
    simpa using cls_eq_of_positive he
  | false =>
    have hn : p u ≠ p v := by
      intro h
      have hq := hp (u, v, false) he
      change decide (p u = p v) = false at hq
      simp [h] at hq
    have hc : cls T u ≠ cls T v := fun h => hn (consistent_factors_cls hp h)
    change decide (cls T u = cls T v) = false
    simp [hc]

theorem acquires_implies_fixes {n : Nat} {T : Tr} {E : Eval}
    (h : ∀ p, Consistent T p → Sharp n E p) : Fixes n T := by
  intro p q hp hq x hx y hy
  exact (h p hp x hx y hy).symm.trans (h q hq x hx y hy)

theorem fixes_implies_closureEval_acquires (n : Nat) (T : Tr)
    (hf : Fixes n T) (p : Nat → Nat) (hp : Consistent T p) :
    Sharp n (closureEval T) p := by
  intro x hx y hy
  simpa [closureEval] using hf (cls T) p (consistent_cls_of_consistent hp) hp x hx y hy

theorem fixes_iff_closureEval_acquires (n : Nat) (T : Tr) :
    Fixes n T ↔ (∀ p, Consistent T p → Sharp n (closureEval T) p) :=
  ⟨fixes_implies_closureEval_acquires n T, acquires_implies_fixes⟩

theorem fixes_iff_exists_sharp_eval (n : Nat) (T : Tr) :
    Fixes n T ↔ (∃ E : Eval, ∀ p, Consistent T p → Sharp n E p) := by
  constructor
  · intro hf
    exact ⟨closureEval T, fixes_implies_closureEval_acquires n T hf⟩
  · rintro ⟨E, hE⟩
    exact acquires_implies_fixes hE

theorem fixes_of_cls_total {n : Nat} {T : Tr}
    (h : ∀ x, x < n → ∀ y, y < n → cls T x = cls T y) : Fixes n T := by
  intro p q hp hq x hx y hy
  exact ⟨fun _ => consistent_factors_cls hq (h x hx y hy),
         fun _ => consistent_factors_cls hp (h x hx y hy)⟩

def T_chain : Tr := [(0, 1, true), (1, 2, true)]
def T_bridge : Tr := [(0, 2, true), (1, 2, true)]

theorem chain_length : T_chain.length = 2 ∧ T_chain.length < 3 := by decide

theorem chain_fixes : Fixes 3 T_chain := by
  apply fixes_of_cls_total
  intro x hx y hy
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy' : y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hx' with h | h | h <;> subst x <;>
    rcases hy' with h | h | h <;> subst y <;> decide

theorem chain_sharp : Sharp 3 (closureEval T_chain) (fun _ => 0) := by
  apply fixes_implies_closureEval_acquires 3 T_chain chain_fixes
  intro e he
  have h : e = (0, 1, true) ∨ e = (1, 2, true) := by
    simpa [T_chain] using he
  rcases h with h | h <;> subst e <;> decide

theorem chain_lookup_miss : sameT T_chain 0 2 = false := by decide

theorem chain_sameT_not_sharp : ¬ Sharp 3 (sameT T_chain) (fun _ => 0) := by
  intro h
  have ht := (h 0 (by decide) 2 (by decide)).2 rfl
  rw [chain_lookup_miss] at ht
  cases ht

theorem bridge_fixes : Fixes 2 T_bridge := by
  apply fixes_of_cls_total
  intro x hx y hy
  have hx' : x = 0 ∨ x = 1 := by omega
  have hy' : y = 0 ∨ y = 1 := by omega
  rcases hx' with h | h <;> subst x <;>
    rcases hy' with h | h <;> subst y <;> decide

def restrict (n : Nat) (T : Tr) : Tr :=
  T.filter (fun e => decide (e.1 < n) && decide (e.2.1 < n))

theorem bridge_hit : closureEval T_bridge 0 1 = true := by decide
theorem bridge_restricted_miss : closureEval (restrict 2 T_bridge) 0 1 = false := by decide

end Probe

namespace Rung

structure RungRegime where
  data : Nat
  forms : List Nat
  insts : List (Nat × List Nat)
  rules : List Nat
  reqs : List (Nat × Nat)

structure RungCtx where
  form : Nat
  slots : List (Option Nat)

def plugCtx (c : RungCtx) (d : Nat) : Nat × List Nat :=
  (c.form, c.slots.map (fun s => s.getD d))

def derivableRung (r : RungRegime) (i : Nat × List Nat) : Prop :=
  i ∈ r.insts ∨ i.1 ∈ r.rules

instance (r : RungRegime) (i : Nat × List Nat) : Decidable (derivableRung r i) :=
  inferInstanceAs (Decidable (i ∈ r.insts ∨ i.1 ∈ r.rules))

def wf (r : RungRegime) : Prop :=
  (∀ i ∈ r.insts, i.1 < r.forms.length ∧ i.2.length = r.forms.getD i.1 0 ∧
    ∀ d ∈ i.2, d < r.data) ∧
  (∀ f ∈ r.rules, f < r.forms.length) ∧
  (∀ q ∈ r.reqs, q.1 < q.2 ∧ q.2 < r.data) ∧
  (∀ a ∈ r.forms, 1 ≤ a)

def slotOk (d : Nat) : Option Nat → Prop
  | none => True
  | some x => x < d

def wfCtx (r : RungRegime) (c : RungCtx) : Prop :=
  c.form < r.forms.length ∧ c.slots.length = r.forms.getD c.form 0 ∧
    none ∈ c.slots ∧ ∀ s ∈ c.slots, slotOk r.data s

def separable (r : RungRegime) (i j : Nat) : Prop :=
  ∃ c, wfCtx r c ∧ ¬ (derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j))

def collapsed (r : RungRegime) (i j : Nat) : Prop :=
  ∀ c, wfCtx r c → (derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j))

def unarySeparatedBool (r : RungRegime) (i j : Nat) : Bool :=
  (List.range r.forms.length).any
    (fun f => decide (derivableRung r (f, [i])) != decide (derivableRung r (f, [j])))

def AllArityOne (r : RungRegime) : Prop := ∀ a ∈ r.forms, a = 1

theorem getD_mem {xs : List Nat} {f : Nat} (hf : f < xs.length) :
    xs.getD f 0 ∈ xs := by
  induction xs generalizing f with
  | nil => simp at hf
  | cons a xs ih =>
    cases f with
    | zero => simp [List.getD]
    | succ f =>
      have h : f < xs.length := by omega
      apply List.mem_cons_of_mem
      simpa [List.getD] using ih h

theorem wfCtx_arity_one_slots {r : RungRegime} {c : RungCtx}
    (ha : AllArityOne r) (hc : wfCtx r c) : c.slots = [none] := by
  obtain ⟨hf, hl, hn, _⟩ := hc
  rw [ha _ (getD_mem hf)] at hl
  cases hs : c.slots with
  | nil => simp [hs] at hl
  | cons s t =>
    cases t with
    | nil =>
      have h : none = s := by simpa [hs] using hn
      exact congrArg (fun x => [x]) h.symm
    | cons s' t' => simp [hs] at hl

theorem plugCtx_arity_one {r : RungRegime} {c : RungCtx}
    (ha : AllArityOne r) (hc : wfCtx r c) (d : Nat) :
    plugCtx c d = (c.form, [d]) := by
  simp [plugCtx, wfCtx_arity_one_slots ha hc]

theorem unary_ctx_wf {r : RungRegime} {f : Nat} (ha : AllArityOne r)
    (hf : f < r.forms.length) : wfCtx r ⟨f, [none]⟩ := by
  refine ⟨hf, ?_, by simp, ?_⟩
  · exact (ha _ (getD_mem hf)).symm
  · intro s hs
    have h : s = none := by simpa using hs
    subst s
    trivial

theorem decide_disagreement (P Q : Prop) [Decidable P] [Decidable Q] :
    (decide P != decide Q) = true ↔ ¬ (P ↔ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem unarySeparatedBool_iff_separable_of_arity_one {r : RungRegime} {i j : Nat}
    (_hw : wf r) (ha : AllArityOne r) :
    unarySeparatedBool r i j = true ↔ separable r i j := by
  unfold unarySeparatedBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f, hf, h⟩
    have hc : wfCtx r ⟨f, [none]⟩ := unary_ctx_wf ha (List.mem_range.mp hf)
    refine ⟨⟨f, [none]⟩, hc, ?_⟩
    rw [plugCtx_arity_one ha hc i, plugCtx_arity_one ha hc j]
    exact (decide_disagreement _ _).mp h
  · rintro ⟨c, hc, h⟩
    refine ⟨c.form, List.mem_range.mpr hc.1, ?_⟩
    rw [plugCtx_arity_one ha hc i, plugCtx_arity_one ha hc j] at h
    exact (decide_disagreement _ _).mpr h

theorem not_unarySeparatedBool_iff_collapsed_of_arity_one {r : RungRegime} {i j : Nat}
    (hw : wf r) (ha : AllArityOne r) :
    unarySeparatedBool r i j = false ↔ collapsed r i j := by
  have he := unarySeparatedBool_iff_separable_of_arity_one (i := i) (j := j) hw ha
  constructor
  · intro hb c hc
    by_cases h : derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j)
    · exact h
    · have ht := he.mpr ⟨c, hc, h⟩
      simp [hb] at ht
  · intro hc
    cases hb : unarySeparatedBool r i j with
    | false => rfl
    | true =>
      rcases he.mp hb with ⟨c, hctx, hn⟩
      exact False.elim (hn (hc c hctx))

theorem unary_label_transport {r : RungRegime} {i j : Nat}
    (hw : wf r) (ha : AllArityOne r) (label : Bool) :
    unarySeparatedBool r i j = label ↔
      (if label then separable r i j else collapsed r i j) := by
  cases label with
  | false => exact not_unarySeparatedBool_iff_collapsed_of_arity_one hw ha
  | true => exact unarySeparatedBool_iff_separable_of_arity_one hw ha

theorem any_transport {α : Type} (b : α → Bool) (P : α → Prop)
    (xs : List α) (h : ∀ x ∈ xs, b x = true ↔ P x) :
    xs.any b = true ↔ ∃ x, x ∈ xs ∧ P x := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hb⟩
    exact ⟨x, hx, (h x hx).mp hb⟩
  · rintro ⟨x, hx, hp⟩
    exact ⟨x, hx, (h x hx).mpr hp⟩

def firstTrue {α : Type} (b : α → Bool) : List α → Option Nat
  | [] => none
  | x :: xs => if b x then some 0 else (firstTrue b xs).map Nat.succ

def FirstAt {α : Type} (P : α → Prop) : List α → Nat → Prop
  | [], _ => False
  | x :: _, 0 => P x
  | x :: xs, k + 1 => ¬ P x ∧ FirstAt P xs k

theorem firstTrue_iff {α : Type} (b : α → Bool) (P : α → Prop)
    (xs : List α) (k : Nat) (h : ∀ x ∈ xs, b x = true ↔ P x) :
    firstTrue b xs = some k ↔ FirstAt P xs k := by
  induction xs generalizing k with
  | nil =>
    cases k <;> simp [firstTrue, FirstAt]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh : ∀ y ∈ xs, b y = true ↔ P y :=
      fun y hy => h y (List.mem_cons_of_mem x hy)
    cases hb : b x with
    | true =>
      have hp : P x := hx.mp hb
      cases k <;> simp [firstTrue, FirstAt, hb, hp]
    | false =>
      have hn : ¬ P x := by
        intro hp
        have ht := hx.mpr hp
        simp [hb] at ht
      cases k with
      | zero =>
        cases ht : firstTrue b xs <;> simp [firstTrue, FirstAt, hb, hn, ht]
      | succ k =>
        have hi := ih (k := k) hh
        cases ht : firstTrue b xs <;>
          simpa [firstTrue, FirstAt, hb, hn, ht] using hi

def binaryForm : RungRegime :=
  ⟨2, [2], [(0, [0, 0])], [], []⟩

def unaryOnBinary : RungRegime :=
  ⟨2, [2], [(0, [0])], [], []⟩

theorem binaryForm_wf : wf binaryForm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have h : i = (0, [0, 0]) := by simpa [binaryForm] using hi
    subst i
    refine ⟨by decide, by decide, ?_⟩
    intro d hd
    have h : d = 0 := by simpa using hd
    subst d
    decide
  · simp [binaryForm]
  · simp [binaryForm]
  · intro a ha
    have h : a = 2 := by simpa [binaryForm] using ha
    subst a
    decide

theorem binaryForm_separable : separable binaryForm 0 1 := by
  refine ⟨⟨0, [none, none]⟩, ?_, ?_⟩
  · refine ⟨by decide, by decide, by simp, ?_⟩
    intro s hs
    have h : s = none := by simpa using hs
    subst s
    trivial
  · change ¬ (derivableRung binaryForm (0, [0, 0]) ↔
              derivableRung binaryForm (0, [1, 1]))
    decide

theorem binaryForm_unary_false : unarySeparatedBool binaryForm 0 1 = false := by decide

theorem unaryOnBinary_not_wf : ¬ wf unaryOnBinary := by
  intro h
  have hl := (h.1 (0, [0]) (by decide)).2.1
  change 1 = 2 at hl
  cases hl

theorem unaryOnBinary_unary_true : unarySeparatedBool unaryOnBinary 0 1 = true := by decide

theorem unaryOnBinary_not_separable : ¬ separable unaryOnBinary 0 1 := by
  rintro ⟨c, hc, hn⟩
  have hf : c.form < 1 := hc.1
  have hz : c.form = 0 := by omega
  have hl : c.slots.length = 2 := by
    simpa [unaryOnBinary, hz, List.getD] using hc.2.1
  have hnot (d : Nat) : ¬ derivableRung unaryOnBinary (plugCtx c d) := by
    intro hd
    rcases hd with hm | hm
    · have he : plugCtx c d = (0, [0]) := by simpa [unaryOnBinary] using hm
      have hh : c.slots.length = 1 := by
        simpa [plugCtx] using congrArg (fun q : Nat × List Nat => q.2.length) he
      omega
    · simpa [unaryOnBinary] using hm
  exact hn ⟨fun h => False.elim (hnot 0 h), fun h => False.elim (hnot 1 h)⟩

end Rung
end RG2
```

**Terms.** The transcript proof uses a consistent actor only as a hypothesis for canonical consistency; the evaluator itself depends only on the transcript. The bound \(n\) limits the comparisons, not the vertices allowed in their derivations. The rung proof uses the one-hole requirement and arity one, with no bound on the plugged naturals. To count the transport results as the exact host alignment, one must identify the host label clauses, demand aggregation, and accepted replay stages with the corresponding pointwise and list terms. The Rust checks cover the explicit finite scans, not that identification or the unrestricted Lean statements.

**statement500:** Transcript merging computes positive equivalence closure and is sharp for all consistent actors exactly when their equality below n is fixed. On arity-one regimes, each well-formed context has one hole, so unary disagreement exactly detects separation and its absence detects collapse. Exact host demand and replay alignment remains unaudited.

```json
{
  "verdict": "UNKNOWN",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "All finite transcripts on Nat and all comparison bounds; all well-formed arity-one regimes and all Nat pairs; specified finite controls and census targets. Exact host stake, demand, and accepted replay alignment remains open in this submission.",
  "counterexample": null,
  "lean_theorems": [
    "RG2.Probe.merge_eq_iff",
    "RG2.Probe.eqv_mono",
    "RG2.Probe.cls_eq_cons",
    "RG2.Probe.cls_eq_of_positive",
    "RG2.Probe.cls_eq_of_eqvSame",
    "RG2.Probe.eqvSame_of_cls_eq",
    "RG2.Probe.eqvSame_iff_closureEval",
    "RG2.Probe.eqvSame_respected",
    "RG2.Probe.consistent_factors_cls",
    "RG2.Probe.consistent_cls_of_consistent",
    "RG2.Probe.acquires_implies_fixes",
    "RG2.Probe.fixes_implies_closureEval_acquires",
    "RG2.Probe.fixes_iff_closureEval_acquires",
    "RG2.Probe.fixes_iff_exists_sharp_eval",
    "RG2.Probe.fixes_of_cls_total",
    "RG2.Probe.chain_length",
    "RG2.Probe.chain_fixes",
    "RG2.Probe.chain_sharp",
    "RG2.Probe.chain_lookup_miss",
    "RG2.Probe.chain_sameT_not_sharp",
    "RG2.Probe.bridge_fixes",
    "RG2.Probe.bridge_hit",
    "RG2.Probe.bridge_restricted_miss",
    "RG2.Rung.getD_mem",
    "RG2.Rung.wfCtx_arity_one_slots",
    "RG2.Rung.plugCtx_arity_one",
    "RG2.Rung.unary_ctx_wf",
    "RG2.Rung.decide_disagreement",
    "RG2.Rung.unarySeparatedBool_iff_separable_of_arity_one",
    "RG2.Rung.not_unarySeparatedBool_iff_collapsed_of_arity_one",
    "RG2.Rung.unary_label_transport",
    "RG2.Rung.any_transport",
    "RG2.Rung.firstTrue_iff",
    "RG2.Rung.binaryForm_wf",
    "RG2.Rung.binaryForm_separable",
    "RG2.Rung.binaryForm_unary_false",
    "RG2.Rung.unaryOnBinary_not_wf",
    "RG2.Rung.unaryOnBinary_unary_true",
    "RG2.Rung.unaryOnBinary_not_separable"
  ],
  "terms": [
    "The transcript evaluator is computed solely from T and merges positive questions on all Nat vertices.",
    "Canonical consistency is conditional on a consistent actor; literal Fixes includes vacuous inconsistent cases.",
    "The unary converse uses the arity-one and well-formed context terms.",
    "List aggregate and first-index transport require pointwise equivalence on the inspected list or stages."
  ],
  "blockers": [
    "The frozen text does not give the host definitions needed to specialize the transport lemmas to the three named stake, demand, and replay declarations or to certify the exact HasDemand census.",
    "Lean 4.33.0 elaboration, axiom output, and Rust test execution were not replayed in this run."
  ],
  "statement500": "Transcript merging computes positive equivalence closure and is sharp for all consistent actors exactly when their equality below n is fixed. On arity-one regimes, each well-formed context has one hole, so unary disagreement exactly detects separation and its absence detects collapse. Exact host demand and replay alignment remains unaudited."
}
```