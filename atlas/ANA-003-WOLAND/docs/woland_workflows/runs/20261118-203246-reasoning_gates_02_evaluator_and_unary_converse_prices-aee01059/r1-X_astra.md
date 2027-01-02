**Proposed verdict: REFUTED for the unfiltered transcript census in v1, not for either universal converse.** There are three distinct nontransitive `sameT` matrices, but **six transcripts** in the specified scan have such a matrix. The distinction matters even if one filters by `Fixes`: all six satisfy `Fixes 3 T`. Filtering by *consistency* removes three of them.

**Statement under review.** I retain the conjunction in `claim_v1`: for every \(n,T\), `cls` respects the stated factorization and conditional consistency laws, `closureEval` computes `EqvSame`, and `Fixes` is equivalent to each of the two common-sharpness statements; independently, for every well-formed all-arity-one \(r\) and all naturals \(i,j\), the context rigidity, plug, separation, collapse, and named host label/demand/accepted-replay alignments hold. The conjunction includes the specified fixtures, finite censuses, and core proof terms. In the census of nontransitivity I count transcripts among **all 27**, testing whether there exist \(x,y,z<3\) with `sameT T x y` and `sameT T y z` true and `sameT T x z` false. I do not replace this predicate by failure of sharpness witnessed by a consistent actor.

### Proof

Fix the pair \(\{0,2\}\) as the missing positive link. The following are **different entries of the scan**:

| answer on \(\{0,1\}\) | answer on \(\{0,2\}\) | answer on \(\{1,2\}\) | `sameT` at \((0,1),(1,2),(0,2)\) |
|---|---|---|---|
| true | unasked | true | true, true, false |
| true | false | true | true, true, false |

The second transcript is a counterexample to the enumeration of all failures by the three length-two chains. Its inconsistency does not change any `sameT` value. There are three choices of missing positive link and two choices for its entry. These exhaust the failures: a nontransitivity witness must use three different vertices, two positive links, and no positive link on the third pair. Thus the unfiltered count is \(3\cdot2=6\), not 3. This is a finite counting proof, independent of program execution.

The following nearby counts describe precisely where **three** is correct.

* The three inconsistent transcripts are exactly the second kind above. Of the 24 consistent transcripts, 14 fix a partition: four fix the single-class partition, nine fix a partition of type \(2+1\), and one fixes the three-class partition. For type \(2+1\), the internal link must be positive and a nonempty subset of the other two links must be negative.
* The literal `Fixes` count is \(14+3=17\). The three inconsistent cases contribute vacuously both to `Fixes` and to universal sharpness.
* There are three consistent transcripts with nontransitive lookup, and three fixing transcripts with a **witnessed** lookup sharpness failure. Both counts select the first kind in the table. If the census was intended to ask only for witnessed failures, that count is correct; the counterexample is to the raw transcript count, not to that alternative.

**R4.** Let \(x\sim_T y\) denote the equivalence closure of the positive probes. Old representative equalities survive prepending a probe because the update is a function of the old representative. A new positive probe \((u,v)\) identifies its own endpoints. Hence \(x\sim_T y\) implies equal representatives. For the reverse implication, inductively prove \(x\sim_T\mathrm{cls}(T,x)\). In the redirecting case with tail representatives \(c\), follow the tail relation from \(x\) to \(c(x)=c(v)\), back to \(v\), across the new link to \(u\), and from \(u\) to \(c(u)\). Two vertices with the same final representative are therefore related.

A consistent actor equates related vertices by induction on the relation. Consequently a negative probe cannot have equal representatives in the presence of a consistent actor. This proves both factorization and conditional consistency. Applying `Fixes` to `cls T` and the actor gives sharpness; conversely, composing the sharpness equivalences for two actors through a common evaluator gives `Fixes`. There is no selection of an actor. The comparison bound applies **after** computing the representatives, so the bridge through vertex 2 works even at cutoff 2.

**R7.** At any valid form index the arity is one. A valid slot list of that length containing `none` must be `[none]`. Conversely each index in the Boolean scan supplies exactly that context. Thus the test compares the same two decidable propositions as the context at that form. Boolean disagreement gives separation, and a separating context gives Boolean disagreement. For the false case, at each given context one may decide equivalence of its two derivability propositions; the negative branch would give a true test. This does not require deciding an unbounded existential over contexts.

These pointwise results do not identify the host demand or replay checks. In particular, scanning two equal vectors with the same aggregate cannot validate the host's requirement selection, label polarity, state at a tested index, or indexing convention. I do **not** count such a surrogate test as a demand census, or rename a generic first-hit lemma as a host theorem. The supplied definitions do not suffice here to certify the three named host alignments. They are not needed for the negative census result.

**Other finite counts.** Of the 20 three-link positive subsets on four vertices, the four triangles omit one vertex; the other 16 are trees. For the binary census without a rule, fix \(i\ne j\). Nonseparation requires equality of their rows and equality of their columns, by the contexts with one fixed slot. Those equalities also ensure agreement for the context with both slots holes. The table then descends to two row classes and two column classes, so exactly \(2^4=16\) tables do not separate the pair. All unary tests are false. The discrepancy count is \(512-16=496\) per distinct pair, hence 1,488 unordered or 2,976 ordered occurrences.

The Rust file below checks the probe counts, including `Fixes` for the bridge by comparing partitions **restricted to the cutoff**. On the rung side it checks separation directly by slot enumeration, including both the uniform-rule cases and the individual form-rule subsets. Its requirement lists range over subsets of the three valid increasing pairs. It makes no assertion about an unspecified host demand function.

```rust
// rustc --edition 2021 --test stage8.rs
type Probe = (usize, usize, bool);

fn inc(x: usize) -> usize {
    x.checked_add(1).expect("increment overflow")
}
fn pow(b: usize, e: usize) -> usize {
    b.checked_pow(u32::try_from(e).expect("exponent out of range"))
        .expect("power overflow")
}
fn digit(m: usize, b: usize, k: usize) -> usize {
    m.checked_div(pow(b, k)).expect("division refused")
        .checked_rem(b).expect("remainder refused")
}
fn bit(m: usize, k: usize) -> bool {
    digit(m, 2, k) == 1
}
fn pairs(n: usize) -> Vec<(usize, usize)> {
    (0..n).flat_map(|i| (inc(i)..n).map(move |j| (i, j))).collect()
}
fn parts(n: usize) -> Vec<Vec<usize>> {
    fn go(n: usize, p: &mut Vec<usize>, fresh: usize, out: &mut Vec<Vec<usize>>) {
        if p.len() == n {
            out.push(p.clone());
            return;
        }
        for a in 0..=fresh {
            p.push(a);
            go(n, p, fresh.max(inc(a)), out);
            p.pop();
        }
    }
    let mut out = Vec::new();
    go(n, &mut Vec::new(), 0, &mut out);
    out
}
fn reps(t: &[Probe], extent: usize) -> Vec<usize> {
    let mut c: Vec<_> = (0..extent).collect();
    for &(u, v, yes) in t.iter().rev() {
        if yes {
            let (a, b) = (c[u], c[v]);
            for z in &mut c {
                if *z == b { *z = a; }
            }
        }
    }
    c
}
fn consistent(t: &[Probe], p: &[usize]) -> bool {
    t.iter().all(|&(u, v, yes)| (p[u] == p[v]) == yes)
}
fn lookup(t: &[Probe], x: usize, y: usize) -> bool {
    x == y || t.iter().any(|&(u, v, yes)| {
        yes && ((u, v) == (x, y) || (u, v) == (y, x))
    })
}
fn nt(t: &[Probe], n: usize) -> bool {
    (0..n).any(|x| (0..n).any(|y| (0..n).any(|z|
        lookup(t, x, y) && lookup(t, y, z) && !lookup(t, x, z))))
}
fn sharp(p: &[usize], n: usize, e: impl Fn(usize, usize) -> bool) -> bool {
    (0..n).all(|x| (0..n).all(|y| (p[x] == p[y]) == e(x, y)))
}
// extent includes all query endpoints; n limits only the actor comparisons.
fn row(t: &[Probe], ps: &[Vec<usize>], extent: usize, n: usize)
    -> (usize, bool, bool, bool)
{
    let c = reps(t, extent);
    let ok: Vec<_> = ps.iter().filter(|p| consistent(t, p)).collect();
    assert!(ok.is_empty() || consistent(t, &c));
    let fixes = ok.iter().all(|p| ok.iter().all(|q| sharp(p, n, |x,y| q[x] == q[y])));
    let closes = ok.iter().all(|p| sharp(p, n, |x,y| c[x] == c[y]));
    let direct = ok.iter().all(|p| sharp(p, n, |x,y| lookup(t, x, y)));
    (ok.len(), fixes, closes, direct)
}
fn census(n: usize) -> [usize; 8] {
    let ps = parts(n);
    let ij = pairs(n);
    let mut ans = [0usize; 8];
    for code in 0..pow(3, ij.len()) {
        let mut t = Vec::new();
        for (k, &(u, v)) in ij.iter().enumerate() {
            match digit(code, 3, k) {
                0 => (),
                1 => t.push((u, v, true)),
                2 => t.push((u, v, false)),
                _ => unreachable!(),
            }
        }
        let (m, fixes, closes, direct) = row(&t, &ps, n, n);
        assert_eq!(fixes, m <= 1);
        assert_eq!(fixes, closes);
        let raw = nt(&t, n);
        let flags = [true, m != 0, m == 1, fixes, closes, raw,
                     raw && m != 0, fixes && !direct];
        for (k, flag) in flags.into_iter().enumerate() {
            if flag { ans[k] = inc(ans[k]); }
        }
    }
    ans
}

#[test]
fn checked_ternary_census() {
    assert_eq!(census(0), [1,1,1,1,1,0,0,0]);
    assert_eq!(census(1), [1,1,1,1,1,0,0,0]);
    assert_eq!(census(2), [3,3,2,2,2,0,0,0]);
    assert_eq!(parts(3).len(), 5);
    assert_eq!(census(3), [27,24,14,17,17,6,3,3]);

    let t = [(0,1,true), (1,2,true)];
    let bad = [(0,1,true), (0,2,false), (1,2,true)];
    let ps = parts(3);
    assert!(t.len() < 3);
    assert_eq!(row(&t, &ps, 3, 3), (1,true,true,false));
    assert_eq!(row(&bad, &ps, 3, 3), (0,true,true,true));
    assert!(nt(&t, 3) && nt(&bad, 3));
    for x in 0..3 {
        for y in 0..3 { assert_eq!(lookup(&t,x,y), lookup(&bad,x,y)); }
    }
    assert!(!lookup(&t,0,2));
}

#[test]
fn checked_bridge_and_trees() {
    let t = [(0,2,true), (1,2,true)];
    assert_eq!(row(&t, &parts(3), 3, 2), (1,true,true,false));
    let cut: Vec<_> = t.iter().copied().filter(|e| e.0 < 2 && e.1 < 2).collect();
    let c = reps(&t, 3);
    let d = reps(&cut, 2);
    assert_eq!(c[0], c[1]);
    assert_ne!(d[0], d[1]);

    let ps = parts(4);
    assert_eq!(ps.len(), 15);
    let ij = pairs(4);
    let (mut triples, mut trees) = (0, 0);
    for mask in 0..pow(2, ij.len()) {
        let s: Vec<_> = ij.iter().enumerate().filter(|(k,_)| bit(mask,*k))
            .map(|(_, &(i,j))| (i,j,true)).collect();
        if s.len() != 3 { continue; }
        triples = inc(triples);
        let covers = (0..4).all(|x| s.iter().any(|e| e.0 == x || e.1 == x));
        let (m, fixes, closes, direct) = row(&s, &ps, 4, 4);
        assert_eq!(m, if covers { 1 } else { 2 });
        assert_eq!((fixes, closes, direct), (covers, covers, false));
        if covers { trees = inc(trees); }
    }
    assert_eq!((triples, trees), (20,16));
}

struct R {
    data: usize,
    forms: Vec<usize>,
    inst: Vec<(usize,Vec<usize>)>,
    rules: Vec<usize>,
    reqs: Vec<(usize,usize)>,
}
impl R {
    fn wf(&self) -> bool {
        self.forms.iter().all(|&a| a >= 1)
            && self.rules.iter().all(|&f| f < self.forms.len())
            && self.reqs.iter().all(|&(i,j)| i < j && j < self.data)
            && self.inst.iter().all(|(f,args)| {
                self.forms.get(*f) == Some(&args.len()) &&
                    args.iter().all(|&x| x < self.data)
            })
    }
    fn read(&self, f: usize, args: &[usize]) -> bool {
        self.rules.contains(&f) ||
            self.inst.iter().any(|(g,a)| *g == f && a.as_slice() == args)
    }
    fn unary(&self, i: usize, j: usize) -> bool {
        (0..self.forms.len()).any(|f| self.read(f,&[i]) != self.read(f,&[j]))
    }
    fn sep(&self, i: usize, j: usize) -> bool {
        let radix = inc(self.data);
        self.forms.iter().enumerate().any(|(f,&a)| {
            (0..pow(radix,a)).any(|code| {
                let s: Vec<_> = (0..a).map(|k| digit(code,radix,k)).collect();
                if !s.contains(&self.data) { return false; }
                let plug = |x| -> Vec<_> {
                    s.iter().map(|&z| if z == self.data { x } else { z }).collect()
                };
                self.read(f,&plug(i)) != self.read(f,&plug(j))
            })
        })
    }
}
fn table(forms: &[usize], mask: usize, rule_mask: usize) -> R {
    let mut inst = Vec::new();
    let mut k = 0;
    for (f,&a) in forms.iter().enumerate() {
        for word in 0..pow(3,a) {
            if bit(mask,k) {
                inst.push((f,(0..a).map(|pos| digit(word,3,pos)).collect()));
            }
            k = inc(k);
        }
    }
    R {
        data: 3, forms: forms.to_vec(), inst,
        rules: (0..forms.len()).filter(|&f| bit(rule_mask,f)).collect(),
        reqs: Vec::new(),
    }
}

#[test]
fn checked_unary_census() {
    let qs = pairs(3);
    for (fs, all_expected, uniform_expected) in [(1usize,16,16),(2,256,128)] {
        let forms = vec![1;fs];
        let bits = fs.checked_mul(3).expect("table size overflow");
        let (mut all, mut uniform, mut diffs) = (0,0,0);
        for m in 0..pow(2,bits) {
            for rules in 0..pow(2,fs) {
                let mut r = table(&forms,m,rules);
                all = inc(all);
                if r.rules.is_empty() || r.rules.len() == fs { uniform = inc(uniform); }
                for marked in 0..pow(2,qs.len()) {
                    r.reqs = qs.iter().enumerate().filter(|(k,_)| bit(marked,*k))
                        .map(|(_,q)| *q).collect();
                    assert!(r.wf());
                    for i in 0..3 {
                        for j in 0..3 {
                            if r.unary(i,j) != r.sep(i,j) { diffs = inc(diffs); }
                        }
                    }
                }
            }
        }
        assert_eq!((all,uniform,diffs), (all_expected,uniform_expected,0));
    }
}

#[test]
fn checked_binary_census() {
    let mut each = [0usize;3];
    let (mut ordered, mut unordered) = (0,0);
    for m in 0..512 {
        let r = table(&[2],m,0);
        assert!(r.wf());
        for i in 0..3 {
            for j in 0..3 {
                assert!(!r.unary(i,j));
                if r.sep(i,j) { ordered = inc(ordered); }
            }
        }
        for (k,(i,j)) in pairs(3).into_iter().enumerate() {
            if r.sep(i,j) {
                each[k] = inc(each[k]);
                unordered = inc(unordered);
            }
        }
    }
    assert_eq!(each, [496;3]);
    assert_eq!((unordered,ordered), (1488,2976));

    let mut r = table(&[2],1,0);
    assert!(r.wf() && r.sep(0,1) && !r.unary(0,1));
    r.inst = vec![(0,vec![0])];
    assert!(!r.wf() && !r.sep(0,1) && r.unary(0,1));
}
```

The standalone Lean candidate includes a separate count theorem: its input list has length 27, has no repetitions, and its filter by bounded nontransitivity has length 6. This keeps the negative claim auditable separately from both universal proofs.

```lean
namespace RG2

abbrev Tr := List (Nat × Nat × Bool)
abbrev Eval := Nat → Nat → Bool

def isPair (e : Nat × Nat × Bool) (x y : Nat) : Bool :=
  (decide (e.1 = x) && decide (e.2.1 = y)) ||
  (decide (e.1 = y) && decide (e.2.1 = x))

def sameT (t : Tr) (x y : Nat) : Bool :=
  decide (x = y) || t.any (fun e => isPair e x y && e.2.2)

def entries (u v : Nat) : List Tr := [[], [(u,v,true)], [(u,v,false)]]

def scan3 : List Tr :=
  (entries 0 1).flatMap fun a =>
    (entries 0 2).flatMap fun b =>
      (entries 1 2).map fun c => a ++ b ++ c

def raw (t : Tr) : Bool :=
  (List.range 3).any fun x => (List.range 3).any fun y =>
    (List.range 3).any fun z => sameT t x y && sameT t y z && !(sameT t x z)

theorem raw_iff (t : Tr) : raw t = true ↔
    ∃ x < 3, ∃ y < 3, ∃ z < 3,
      sameT t x y = true ∧ sameT t y z = true ∧ sameT t x z = false := by
  simp [raw, List.any_eq_true, and_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem raw_count :
    scan3.length = 27 ∧ scan3.Nodup ∧
    (scan3.filter raw).length = 6 ∧ (scan3.filter raw).length ≠ 3 := by
  decide

def Sharp (n : Nat) (E : Eval) (p : Nat → Nat) : Prop :=
  ∀ x, x < n → ∀ y, y < n → (E x y = true ↔ p x = p y)

def Consistent (t : Tr) (p : Nat → Nat) : Prop :=
  ∀ e ∈ t, decide (p e.1 = p e.2.1) = e.2.2

def Fixes (n : Nat) (t : Tr) : Prop :=
  ∀ p q, Consistent t p → Consistent t q →
    ∀ x, x < n → ∀ y, y < n → (p x = p y ↔ q x = q y)

def extra : Tr := [(0,1,true),(0,2,false),(1,2,true)]

theorem extra_fixture :
    extra ∈ scan3 ∧ extra.length = 3 ∧ raw extra = true ∧
    ∀ p, ¬ Consistent extra p := by
  refine ⟨by decide, rfl, by decide, ?_⟩
  intro p hp
  have a : p 0 = p 1 := of_decide_eq_true (hp (0,1,true) (by decide))
  have b : p 1 = p 2 := of_decide_eq_true (hp (1,2,true) (by decide))
  have no := hp (0,2,false) (by decide)
  change decide (p 0 = p 2) = false at no
  simp [a.trans b] at no

def cls : Tr → Nat → Nat
  | [], z => z
  | (u,v,true)::t, z =>
    let c := cls t
    if c z = c v then c u else c z
  | (_,_,false)::t, z => cls t z

def closureEval (t : Tr) : Eval := fun x y => decide (cls t x = cls t y)

inductive EqvSame (t : Tr) : Nat → Nat → Prop where
  | refl (x) : EqvSame t x x
  | pos {x y} : (x,y,true) ∈ t → EqvSame t x y
  | symm {x y} : EqvSame t x y → EqvSame t y x
  | trans {x y z} : EqvSame t x y → EqvSame t y z → EqvSame t x z

private theorem up {t : Tr} {a : Nat × Nat × Bool} {x y}
    (h : EqvSame t x y) : EqvSame (a::t) x y := by
  induction h with
  | refl => exact .refl _
  | pos hm => exact .pos (List.mem_cons_of_mem _ hm)
  | symm _ ih => exact .symm ih
  | trans _ _ ih ik => exact .trans ih ik

private theorem posEq {t : Tr} {x y : Nat} (h : (x,y,true) ∈ t) :
    cls t x = cls t y := by
  induction t with
  | nil => simp at h
  | cons e t ih =>
    rcases List.mem_cons.mp h with head | tail
    · subst e
      simp [cls]
    · have he := ih tail
      rcases e with ⟨u,v,b⟩
      cases b <;> simp [cls, he]

private theorem relEq {t : Tr} {x y} (h : EqvSame t x y) :
    cls t x = cls t y := by
  induction h with
  | refl => rfl
  | pos hm => exact posEq hm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

private theorem toRep (t : Tr) (x : Nat) : EqvSame t x (cls t x) := by
  induction t generalizing x with
  | nil => exact .refl _
  | cons e t ih =>
    rcases e with ⟨u,v,b⟩
    cases b with
    | false => exact up (ih x)
    | true =>
      change EqvSame ((u,v,true)::t) x
        (if cls t x = cls t v then cls t u else cls t x)
      split
      next he =>
        have hx : EqvSame ((u,v,true)::t) x (cls t x) := up (ih x)
        rw [he] at hx
        have huv : EqvSame ((u,v,true)::t) u v := .pos (by simp)
        exact .trans (.trans hx (.symm (up (ih v))))
          (.trans (.symm huv) (up (ih u)))
      next _ => exact up (ih x)

private theorem eqRel {t : Tr} {x y} (h : cls t x = cls t y) :
    EqvSame t x y := by
  have hx := toRep t x
  rw [h] at hx
  exact .trans hx (.symm (toRep t y))

theorem eqvSame_iff_closureEval {t : Tr} {x y} :
    EqvSame t x y ↔ closureEval t x y = true := by
  simpa [closureEval] using (Iff.intro (@relEq t x y) (@eqRel t x y))

private theorem respects {t : Tr} {p : Nat → Nat} {x y}
    (hp : Consistent t p) (h : EqvSame t x y) : p x = p y := by
  induction h with
  | refl => rfl
  | pos hm => exact of_decide_eq_true (hp _ hm)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem consistent_factors_cls {t : Tr} {p : Nat → Nat} {x y}
    (hp : Consistent t p) (h : cls t x = cls t y) : p x = p y :=
  respects hp (eqRel h)

theorem consistent_cls_of_consistent {t : Tr} {p : Nat → Nat}
    (hp : Consistent t p) : Consistent t (cls t) := by
  intro e hm
  rcases e with ⟨u,v,b⟩
  cases b with
  | true =>
    change decide (cls t u = cls t v) = true
    simp [posEq hm]
  | false =>
    have h := hp _ hm
    change decide (p u = p v) = false at h
    have no : cls t u ≠ cls t v := by
      intro eq
      simp [consistent_factors_cls hp eq] at h
    change decide (cls t u = cls t v) = false
    simp [no]

theorem fixes_implies_closureEval_acquires (n : Nat) (t : Tr) (hf : Fixes n t) :
    ∀ p, Consistent t p → Sharp n (closureEval t) p := by
  intro p hp x hx y hy
  simpa [closureEval] using hf (cls t) p (consistent_cls_of_consistent hp) hp x hx y hy

theorem acquires_implies_fixes {n : Nat} {t : Tr} {E : Eval}
    (h : ∀ p, Consistent t p → Sharp n E p) : Fixes n t := by
  intro p q hp hq x hx y hy
  exact (h p hp x hx y hy).symm.trans (h q hq x hx y hy)

theorem fixes_iff_closureEval_acquires (n : Nat) (t : Tr) :
    Fixes n t ↔ ∀ p, Consistent t p → Sharp n (closureEval t) p :=
  ⟨fixes_implies_closureEval_acquires n t, acquires_implies_fixes⟩

theorem fixes_iff_exists_sharp_eval (n : Nat) (t : Tr) :
    Fixes n t ↔ ∃ E : Eval, ∀ p, Consistent t p → Sharp n E p :=
  ⟨fun h => ⟨closureEval t, fixes_implies_closureEval_acquires n t h⟩,
   fun ⟨_,h⟩ => acquires_implies_fixes h⟩

def T_chain : Tr := [(0,1,true),(1,2,true)]
def T_bridge : Tr := [(0,2,true),(1,2,true)]

private theorem flatFix {n : Nat} {t : Tr}
    (h : ∀ x, x < n → cls t x = cls t 0) : Fixes n t := by
  intro p q hp hq x hx y hy
  have eq := (h x hx).trans (h y hy).symm
  exact ⟨fun _ => consistent_factors_cls hq eq, fun _ => consistent_factors_cls hp eq⟩

theorem chain_fixture :
    T_chain.length = 2 ∧ T_chain.length < 3 ∧ Fixes 3 T_chain ∧
    Sharp 3 (closureEval T_chain) (fun _ => 0) ∧
    sameT T_chain 0 2 = false ∧ ¬ Sharp 3 (sameT T_chain) (fun _ => 0) := by
  have flat (x : Nat) (hx : x < 3) : cls T_chain x = cls T_chain 0 := by
    have hs : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hs with e | e | e <;> subst x <;> decide
  refine ⟨rfl, by decide, flatFix flat, ?_, by decide, ?_⟩
  · intro x hx y hy
    simp [closureEval, (flat x hx).trans (flat y hy).symm]
  · intro h
    have bad := (h 0 (by decide) 2 (by decide)).mpr rfl
    change false = true at bad
    cases bad

theorem bridge_fixture :
    Fixes 2 T_bridge ∧ closureEval T_bridge 0 1 = true ∧
    closureEval (T_bridge.filter (fun e => decide (e.1 < 2 ∧ e.2.1 < 2))) 0 1 = false := by
  refine ⟨flatFix ?_, by decide, by decide⟩
  intro x hx
  have hs : x = 0 ∨ x = 1 := by omega
  rcases hs with e | e <;> subst x <;> decide

structure RungRegime where
  data : Nat
  forms : List Nat
  insts : List (Nat × List Nat)
  rules : List Nat
  reqs : List (Nat × Nat)

structure RungCtx where
  form : Nat
  slots : List (Option Nat)

def plugCtx (c : RungCtx) (d : Nat) := (c.form, c.slots.map (fun s => s.getD d))

def derivableRung (r : RungRegime) (p : Nat × List Nat) : Prop :=
  p ∈ r.insts ∨ p.1 ∈ r.rules

instance (r : RungRegime) (p : Nat × List Nat) : Decidable (derivableRung r p) := by
  unfold derivableRung
  infer_instance

def wf (r : RungRegime) : Prop :=
  (∀ p ∈ r.insts, p.1 < r.forms.length ∧ p.2.length = r.forms.getD p.1 0 ∧
    ∀ d ∈ p.2, d < r.data) ∧
  (∀ f ∈ r.rules, f < r.forms.length) ∧
  (∀ p ∈ r.reqs, p.1 < p.2 ∧ p.2 < r.data) ∧
  (∀ a ∈ r.forms, 1 ≤ a)

def slotOk (n : Nat) : Option Nat → Prop
  | none => True
  | some d => d < n

def wfCtx (r : RungRegime) (c : RungCtx) : Prop :=
  c.form < r.forms.length ∧ c.slots.length = r.forms.getD c.form 0 ∧
  none ∈ c.slots ∧ ∀ s ∈ c.slots, slotOk r.data s

def separable (r : RungRegime) (i j : Nat) : Prop :=
  ∃ c, wfCtx r c ∧ ¬ (derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j))

def collapsed (r : RungRegime) (i j : Nat) : Prop :=
  ∀ c, wfCtx r c → (derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j))

def unarySeparatedBool (r : RungRegime) (i j : Nat) : Bool :=
  (List.range r.forms.length).any (fun f =>
    decide (derivableRung r (f,[i])) != decide (derivableRung r (f,[j])))

def AllArityOne (r : RungRegime) : Prop := ∀ a ∈ r.forms, a = 1

private theorem oneAt : ∀ (l : List Nat) (f : Nat),
    (∀ a ∈ l, a = 1) → f < l.length → l.getD f 0 = 1
  | [], _, _, hf => by simp at hf
  | a::_, 0, h, _ => h a (by simp)
  | a::l, f+1, h, hf =>
    oneAt l f (fun z hz => h z (List.mem_cons_of_mem a hz)) (by simpa using hf)

private theorem singletonHole (ss : List (Option Nat)) (hl : ss.length = 1)
    (hm : none ∈ ss) : ss = [none] := by
  cases ss with
  | nil => simp at hm
  | cons s tail =>
    cases tail with
    | nil =>
      have h : none = s := by simpa using hm
      exact congrArg (fun z => [z]) h.symm
    | cons v vs => simp at hl

theorem wfCtx_arity_one_slots {r : RungRegime} {c : RungCtx}
    (ha : AllArityOne r) (hc : wfCtx r c) : c.slots = [none] :=
  singletonHole _ (hc.2.1.trans (oneAt _ _ ha hc.1)) hc.2.2.1

theorem plugCtx_arity_one {r : RungRegime} {c : RungCtx}
    (ha : AllArityOne r) (hc : wfCtx r c) (d : Nat) :
    plugCtx c d = (c.form,[d]) := by
  simp [plugCtx, wfCtx_arity_one_slots ha hc]

private theorem diff (P Q : Prop) [Decidable P] [Decidable Q] :
    (decide P != decide Q) = true ↔ ¬ (P ↔ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

theorem unarySeparatedBool_iff_separable_of_arity_one {r : RungRegime}
    (_hw : wf r) (ha : AllArityOne r) (i j : Nat) :
    unarySeparatedBool r i j = true ↔ separable r i j := by
  unfold unarySeparatedBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f,hf,hd⟩
    have b := List.mem_range.mp hf
    refine ⟨⟨f,[none]⟩, ?_, (diff _ _).mp hd⟩
    refine ⟨b, (oneAt _ _ ha b).symm, by simp, ?_⟩
    intro s hs
    have h : s = none := by simpa using hs
    subst s
    trivial
  · rintro ⟨c,hc,hn⟩
    rw [plugCtx_arity_one ha hc i, plugCtx_arity_one ha hc j] at hn
    exact ⟨c.form, List.mem_range.mpr hc.1, (diff _ _).mpr hn⟩

theorem not_unarySeparatedBool_iff_collapsed_of_arity_one {r : RungRegime}
    (hw : wf r) (ha : AllArityOne r) (i j : Nat) :
    unarySeparatedBool r i j = false ↔ collapsed r i j := by
  have pos := unarySeparatedBool_iff_separable_of_arity_one hw ha i j
  constructor
  · intro hb c hc
    if eq : derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j) then
      exact eq
    else
      have ht := pos.mpr ⟨c,hc,eq⟩
      simp [hb] at ht
  · intro h
    cases hb : unarySeparatedBool r i j with
    | false => rfl
    | true =>
      obtain ⟨c,hc,hn⟩ := pos.mp hb
      exact False.elim (hn (h c hc))

def binaryForm : RungRegime := ⟨3,[2],[(0,[0,0])],[],[]⟩
def unaryOnBinary : RungRegime := ⟨3,[2],[(0,[0])],[],[]⟩

theorem binary_fixture :
    wf binaryForm ∧ separable binaryForm 0 1 ∧ unarySeparatedBool binaryForm 0 1 = false := by
  refine ⟨?_, ?_, by decide⟩
  · simp [wf,binaryForm,List.getD]
  · refine ⟨⟨0,[none,none]⟩, ?_, ?_⟩
    · simp [wfCtx,binaryForm,slotOk,List.getD]
    · change ¬ (derivableRung binaryForm (0,[0,0]) ↔ derivableRung binaryForm (0,[1,1]))
      decide

theorem malformed_fixture :
    ¬ wf unaryOnBinary ∧ unarySeparatedBool unaryOnBinary 0 1 = true ∧
    ¬ separable unaryOnBinary 0 1 := by
  refine ⟨?_, by decide, ?_⟩
  · intro hw
    have h := (hw.1 (0,[0]) (by decide)).2.1
    change 1 = 2 at h
    cases h
  · rintro ⟨c,hc,hn⟩
    have hf : c.form < 1 := hc.1
    have hz : c.form = 0 := by omega
    have hl := hc.2.1
    rw [hz] at hl
    change c.slots.length = 2 at hl
    have no (d : Nat) : ¬ derivableRung unaryOnBinary (plugCtx c d) := by
      intro hd
      rcases hd with m | m
      · have e : plugCtx c d = (0,[0]) := by simpa [unaryOnBinary] using m
        have len := congrArg (fun p : Nat × List Nat => p.2.length) e
        simp [plugCtx,hl] at len
      · simp [unaryOnBinary] at m
    exact hn ⟨fun h => False.elim (no 0 h), fun h => False.elim (no 1 h)⟩

end RG2
```

**Terms and run status.** The refuting count uses one scan entry per ternary assignment, not one per distinct lookup matrix, and no satisfiability prefilter. The universal proof arguments are separate from that count. Neither revised file was executed here; there is no new Rust result, Lean elaboration result, axiom output, or host correspondence check. No repository change or retirement of either obligation is proposed.

**statement500:** Among all 27 ternary transcripts on three pairs, six have nontransitive lookup: choose the missing positive link in three ways and leave it unasked or answer false. Only three are consistent. Thus three is correct for witnessed lookup failures on fixing transcripts, not for raw transcript nontransitivity. This discrepancy does not refute either converse.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "Full v1 conjunction, refuted only in its census of sameT nontransitivity counted per transcript over all 27 ternary assignments, without a consistency filter. Neither universal converse nor the count of witnessed sharpness failures is refuted.",
  "counterexample": "[(0,1,true),(0,2,false),(1,2,true)] is an additional in-domain transcript beyond the three length-two chains. Its lookup at (0,1),(1,2),(0,2) is true,true,false. Each of the three missing positive links gives one such additional transcript, for six in all.",
  "lean_theorems": [
    "RG2.raw_iff",
    "RG2.raw_count",
    "RG2.extra_fixture",
    "RG2.eqvSame_iff_closureEval",
    "RG2.consistent_factors_cls",
    "RG2.consistent_cls_of_consistent",
    "RG2.fixes_implies_closureEval_acquires",
    "RG2.acquires_implies_fixes",
    "RG2.fixes_iff_closureEval_acquires",
    "RG2.fixes_iff_exists_sharp_eval",
    "RG2.chain_fixture",
    "RG2.bridge_fixture",
    "RG2.wfCtx_arity_one_slots",
    "RG2.plugCtx_arity_one",
    "RG2.unarySeparatedBool_iff_separable_of_arity_one",
    "RG2.not_unarySeparatedBool_iff_collapsed_of_arity_one",
    "RG2.binary_fixture",
    "RG2.malformed_fixture"
  ],
  "terms": [
    "Scan entries distinguish false from unasked; sameT ignores that distinction.",
    "Raw nontransitivity needs three vertices witnessing Boolean nontransitivity, not a consistent actor.",
    "There are six raw transcript occurrences, three distinct nontransitive matrices, and three consistent occurrences.",
    "Closure is formed on all query endpoints before applying the comparison cutoff.",
    "Arity one and hole membership give singleton-hole contexts; the plugged naturals need not be in range."
  ],
  "blockers": [
    "If the intended census counts only witnessed failures, the negative result does not apply to that reading.",
    "The exact host label, demand, first-index and accepted-replay definitions are not matched here. No substitute demand census is claimed.",
    "Revised Rust and Lean files were not run; Lean 4.33.0 elaboration, selected axiom sets, and host correspondence remain unaudited."
  ],
  "statement500": "Among all 27 ternary transcripts on three pairs, six have nontransitive lookup: choose the missing positive link in three ways and leave it unasked or answer false. Only three are consistent. Thus three is correct for witnessed lookup failures on fixing transcripts, not for raw transcript nontransitivity. This discrepancy does not refute either converse."
}
```