There are two different counts for `sameT`. Nontransitivity is a property of a Boolean matrix; failure of acquisition requires a consistent actor witnessing failure of sharpness. For example, consider
\[
[(0,1,\mathrm{true}),\ (1,2,\mathrm{true}),\ (0,2,\mathrm{false})].
\]
Its `sameT` matrix is nontransitive. It satisfies `Fixes 3 T`, but there is **no** actor witnessing failure of sharpness. Thus the count of three works for witnessed failures on fixing transcripts, **not** for raw nontransitivity on the 27 transcripts.

**Statement targeted.** For each finite transcript \(T\) and cutoff \(n\), `Fixes n T` is equivalent both to acquisition by `closureEval T` and to existence of a common sharp evaluator, with the quantifier over *all* actors consistent with \(T\). The matrix of `closureEval T` is the equivalence closure of the true answers, without cutting the transcript at \(n\). Independently, for each well-formed \(r\) with every form of arity one, and every \(i,j:\mathbb N\), the true and false fibres of `unarySeparatedBool` are respectively `separable` and `collapsed`. The additional alignment requested in v1 is for the **existing** stake, demand, and accepted-replay checks, not just for a newly implemented list search.

**Proof for the two converses.** Write \(x\sim y\) for the least equivalence relation containing the positive probes. Inducting on the transcript gives two invariants:

* Each positive probe has equal final representatives. An old equality survives a merge because the update is a function of the old representative; for the new positive probe both representatives become the old representative of its first endpoint.
* \(x\sim\mathrm{cls}(T,x)\). In the only case where the update redirects \(x\), let the new probe be \((u,v,\mathrm{true})\), and let \(c\) be the old representative function. Follow the old relation from \(x\) to \(c(x)=c(v)\), back to \(v\), across to \(u\), then to \(c(u)\).

These imply equivalence between relatedness and representative equality. Each consistent actor equates related vertices, by induction on relatedness. In particular it factors in the equality sense requested in the question. If such an actor exists, no negative probe can have equal representatives, since the actor would equate its endpoints. This proves consistency of the representatives *under the stated antecedent*. Now apply `Fixes` to the representatives and the given actor. The reverse implication through any sharp evaluator follows by composing two sharpness equivalences. This proof neither picks a consistent actor nor tests whether one exists.

For the second converse, a valid context has length one by looking up its form, and contains `none`. Hence it is exactly the unary test of that form. Conversely each index in the range gives the valid context with that index and slots `[none]`. A difference of the two decision bits is exactly the negation of the equivalence of the two decidable derivability propositions. For the false fibre one can case-split on the equivalence at a given context; no general double-negation elimination is needed. Neither argument needs bounds on \(i,j\).

**Census predictions.** On three vertices, a contradiction requires two true answers and one false answer, giving \(24\) consistent transcripts and \(3\) inconsistent ones. Of the consistent ones, \(4\) fix the indiscrete partition, \(9\) fix a partition of shape \(2+1\), and \(1\) fixes the discrete partition. Hence there are \(14+3=17\) `Fixes` transcripts, all \(17\) acquiring by closure. The three witnessed `sameT` failures are the length-two paths with the last pair unasked. Changing unasked to false gives the other three nontransitive matrices.

For a binary relation table on three data, failure to distinguish a particular distinct pair by *any* context is equivalent to equality of the two rows and equality of the two columns. These conditions also make the double-hole context agree. The table then has only four independently assignable bits, so \(512-16=496\) tables separate the pair. This is \(1488\) unordered distinct pair occurrences or \(2976\) ordered pair occurrences. The count is for **no uniform rule**; with the uniform rule it is zero.

Here is my Rust replay file (not executed here). For demand aggregation it tests both polarities of existential scanning over marked pairs.

```rust
type T = Vec<(usize, usize, bool)>;

fn inc(x: usize) -> usize { x.checked_add(1).expect("increment overflow") }
fn pow(b: usize, n: usize) -> usize {
    b.checked_pow(u32::try_from(n).expect("exponent overflow")).expect("power overflow")
}
fn digit(m: usize, b: usize, k: usize) -> usize {
    m.checked_div(pow(b,k)).unwrap().checked_rem(b).unwrap()
}
fn bit(m: usize, k: usize) -> bool { digit(m,2,k) != 0 }
fn pairs(n: usize) -> Vec<(usize,usize)> {
    (0..n).flat_map(|i| (inc(i)..n).map(move |j| (i,j))).collect()
}
fn parts(n: usize) -> Vec<Vec<usize>> {
    fn go(n: usize, p: &mut Vec<usize>, fresh: usize, out: &mut Vec<Vec<usize>>) {
        if p.len() == n { out.push(p.clone()); return }
        for a in 0..=fresh {
            p.push(a);
            go(n,p,fresh.max(inc(a)),out);
            p.pop();
        }
    }
    let mut out = vec![];
    go(n,&mut vec![],0,&mut out);
    out
}
fn consistent(t: &T, p: &[usize]) -> bool {
    t.iter().all(|&(u,v,b)| (p[u] == p[v]) == b)
}
fn cls(t: &T, extent: usize) -> Vec<usize> {
    let mut c: Vec<_> = (0..extent).collect();
    for &(u,v,b) in t.iter().rev() {
        if b {
            let (into,from) = (c[u],c[v]);
            for r in &mut c { if *r == from { *r = into; } }
        }
    }
    c
}
fn direct(t: &T, i: usize, j: usize) -> bool {
    i == j || t.iter().any(|&(u,v,b)| b && ((u,v)==(i,j) || (u,v)==(j,i)))
}
fn sharp(n: usize, p: &[usize], test: impl Fn(usize,usize)->bool) -> bool {
    (0..n).all(|i| (0..n).all(|j| test(i,j) == (p[i]==p[j])))
}
fn census(n: usize) -> [usize;7] {
    let ps = parts(n);
    let ij = pairs(n);
    let mut counts = [0usize;7];
    for code in 0..pow(3,ij.len()) {
        let mut t = vec![];
        for (k,&(i,j)) in ij.iter().enumerate() {
            match digit(code,3,k) {
                0 => (), a => t.push((i,j,a==1)),
            }
        }
        let ms: Vec<_> = ps.iter().filter(|p| consistent(&t,p)).collect();
        let c = cls(&t,n);
        let fix = ms.iter().all(|p| ms.iter().all(|q| sharp(n,p,|i,j| q[i]==q[j])));
        let acq = ms.iter().all(|p| sharp(n,p,|i,j| c[i]==c[j]));
        let bad = ms.iter().any(|p| !sharp(n,p,|i,j| direct(&t,i,j)));
        let nt = (0..n).any(|i| (0..n).any(|j| (0..n).any(|k|
            direct(&t,i,j) && direct(&t,j,k) && !direct(&t,i,k))));
        assert_eq!(fix,acq);
        assert!(ms.is_empty() || consistent(&t,&c));
        for (z,b) in counts.iter_mut().zip(
            [true,!ms.is_empty(),fix,acq,fix && bad,nt,nt && !ms.is_empty()]) {
            if b { *z = inc(*z); }
        }
    }
    counts
}
#[test]
fn transcript_counts() {
    assert_eq!(census(0),[1,1,1,1,0,0,0]);
    assert_eq!(census(1),[1,1,1,1,0,0,0]);
    assert_eq!(census(2),[3,3,2,2,0,0,0]);
    assert_eq!(parts(3).len(),5);
    assert_eq!(census(3),[27,24,17,17,3,6,3]);
}
#[test]
fn bridge_and_trees() {
    let t = vec![(0,2,true),(1,2,true)];
    let c = cls(&t,3);
    assert_eq!(c[0],c[1]);
    let cut: T = t.iter().copied().filter(|&(i,j,_)| i<2 && j<2).collect();
    let cc = cls(&cut,2);
    assert_ne!(cc[0],cc[1]);
    let all = parts(4);
    assert_eq!(all.len(),15);
    let ij = pairs(4);
    let mut trees = 0;
    for code in 0..pow(2,ij.len()) {
        let s: T = ij.iter().enumerate().filter(|(k,_)| bit(code,*k))
            .map(|(_,&(i,j))| (i,j,true)).collect();
        if s.len()!=3 { continue }
        let ms: Vec<_> = all.iter().filter(|p| consistent(&s,p)).collect();
        let c4 = cls(&s,4);
        let connected = ms.len()==1;
        assert_eq!(connected,c4.iter().all(|&x| x==c4[0]));
        if connected {
            trees = inc(trees);
            assert!(sharp(4,ms[0],|i,j| c4[i]==c4[j]));
            assert!(!sharp(4,ms[0],|i,j| direct(&s,i,j)));
        }
    }
    assert_eq!(trees,16);
}

struct R {
    forms: Vec<usize>,
    inst: Vec<(usize,Vec<usize>)>,
    rules: usize,
}
impl R {
    fn read(&self, f: usize, args: &[usize]) -> bool {
        bit(self.rules,f) || self.inst.iter().any(|(g,a)| *g==f && a==args)
    }
    fn unary(&self, i: usize, j: usize) -> bool {
        (0..self.forms.len()).any(|f| self.read(f,&[i]) != self.read(f,&[j]))
    }
    fn ctx_sep(&self, i: usize, j: usize) -> bool {
        self.forms.iter().enumerate().any(|(f,&a)| {
            (0..pow(4,a)).any(|code| {
                let slots: Vec<_> = (0..a).map(|k| digit(code,4,k)).collect();
                if !slots.contains(&3) { return false }
                let plug = |x: usize| -> Vec<usize> {
                    slots.iter().map(|&s| if s==3 {x} else {s}).collect()
                };
                self.read(f,&plug(i)) != self.read(f,&plug(j))
            })
        })
    }
}
fn table(forms: &[usize], mask: usize, rules: usize) -> R {
    let mut inst = vec![];
    let mut k = 0;
    for (f,&a) in forms.iter().enumerate() {
        for word in 0..pow(3,a) {
            if bit(mask,k) {
                inst.push((f,(0..a).map(|pos| digit(word,3,pos)).collect()));
            }
            k = inc(k);
        }
    }
    R { forms: forms.to_vec(), inst, rules }
}
#[test]
fn unary_census() {
    for (fs,regimes) in [(1usize,16usize),(2,256)] {
        let forms = vec![1;fs];
        let mut seen = 0;
        let mut diffs = 0;
        let mut demand_diffs = 0;
        let ordered: Vec<_> = (0..3).flat_map(|i| (0..3).map(move |j| (i,j))).collect();
        for m in 0..pow(2,fs.checked_mul(3).unwrap()) {
            for rules in 0..pow(2,fs) {
                seen = inc(seen);
                let r = table(&forms,m,rules);
                let u: Vec<_> = ordered.iter().map(|&(i,j)| r.unary(i,j)).collect();
                let s: Vec<_> = ordered.iter().map(|&(i,j)| r.ctx_sep(i,j)).collect();
                for (&a,&b) in u.iter().zip(&s) { if a!=b { diffs=inc(diffs); } }
                for marked in 0..pow(2,ordered.len()) {
                    for polarity in [true,false] {
                        let scan = |v: &[bool]| (0..ordered.len()).any(|k|
                            bit(marked,k) && v[k]==polarity);
                        if scan(&u)!=scan(&s) { demand_diffs=inc(demand_diffs); }
                    }
                }
            }
        }
        assert_eq!((seen,diffs,demand_diffs),(regimes,0,0));
    }
}
#[test]
fn binary_census() {
    let mut per_pair = [0usize;3];
    let mut ordered_count = 0usize;
    for m in 0..512 {
        let r = table(&[2],m,0);
        for i in 0..3 {
            for j in 0..3 {
                assert!(!r.unary(i,j));
                if r.ctx_sep(i,j) { ordered_count=inc(ordered_count); }
            }
        }
        for (k,(i,j)) in pairs(3).into_iter().enumerate() {
            if r.ctx_sep(i,j) { per_pair[k]=inc(per_pair[k]); }
        }
    }
    assert_eq!(per_pair,[496;3]);
    assert_eq!(ordered_count,2976);
    let malformed = R { forms: vec![2], inst: vec![(0,vec![0])], rules: 0 };
    assert!(malformed.unary(0,1));
    assert!(!malformed.ctx_sep(0,1));
}
```

Here is my standalone Lean file for the core converses, fixtures, and two aggregation terms. The aggregation terms have explicit search specifications; I am not identifying them by fiat with declarations from the unavailable replay code.

```lean
namespace RG2

abbrev Tr := List (Nat × Nat × Bool)
abbrev Eval := Nat → Nat → Bool

def isPair (e : Nat × Nat × Bool) (x y : Nat) : Bool :=
  (decide (e.1 = x) && decide (e.2.1 = y)) ||
  (decide (e.1 = y) && decide (e.2.1 = x))

def sameT (t : Tr) (x y : Nat) : Bool :=
  decide (x = y) || t.any (fun e => isPair e x y && e.2.2)

def Sharp (n : Nat) (E : Eval) (p : Nat → Nat) :=
  ∀ x, x < n → ∀ y, y < n → (E x y = true ↔ p x = p y)

def Consistent (t : Tr) (p : Nat → Nat) :=
  ∀ e ∈ t, decide (p e.1 = p e.2.1) = e.2.2

def Fixes (n : Nat) (t : Tr) :=
  ∀ p q, Consistent t p → Consistent t q →
    ∀ x, x < n → ∀ y, y < n → (p x = p y ↔ q x = q y)

def merge (c : Nat → Nat) (u v z : Nat) :=
  if c z = c v then c u else c z

def cls : Tr → Nat → Nat
  | [], z => z
  | (u,v,true)::t, z => merge (cls t) u v z
  | (_,_,false)::t, z => cls t z

def closureEval (t : Tr) : Eval := fun x y => decide (cls t x = cls t y)

inductive EqvSame (t : Tr) : Nat → Nat → Prop where
  | idn (x) : EqvSame t x x
  | pos {x y} : (x,y,true) ∈ t → EqvSame t x y
  | rev {x y} : EqvSame t x y → EqvSame t y x
  | seq {x y z} : EqvSame t x y → EqvSame t y z → EqvSame t x z

private theorem liftRel {t : Tr} {x y} {a : Nat × Nat × Bool}
    (h : EqvSame t x y) : EqvSame (a::t) x y := by
  induction h with
  | idn => exact .idn _
  | pos hm => exact .pos (List.mem_cons_of_mem _ hm)
  | rev _ ih => exact .rev ih
  | seq _ _ ih ik => exact .seq ih ik

private theorem posEq (t : Tr) (x y : Nat) :
    (x,y,true) ∈ t → cls t x = cls t y := by
  induction t with
  | nil => simp
  | cons a t ih =>
    rcases a with ⟨u,v,b⟩
    intro h
    rcases List.mem_cons.mp h with head | tail
    · cases head
      simp [cls, merge]
    · have eq := ih tail
      cases b <;> simp [cls, merge, eq]

private theorem relEq {t : Tr} {x y} (h : EqvSame t x y) :
    cls t x = cls t y := by
  induction h with
  | idn => rfl
  | pos hm => exact posEq _ _ _ hm
  | rev _ ih => exact ih.symm
  | seq _ _ ih ik => exact ih.trans ik

private theorem toRep (t : Tr) (x : Nat) : EqvSame t x (cls t x) := by
  induction t generalizing x with
  | nil => exact .idn _
  | cons a t ih =>
    rcases a with ⟨u,v,b⟩
    cases b with
    | false => exact liftRel (ih x)
    | true =>
      change EqvSame _ x (merge (cls t) u v x)
      unfold merge
      split
      next he =>
        have hx : EqvSame ((u,v,true)::t) x (cls t x) := liftRel (ih x)
        rw [he] at hx
        have huv : EqvSame ((u,v,true)::t) u v := .pos (by simp)
        exact .seq (.seq hx (.rev (liftRel (ih v))))
          (.seq (.rev huv) (liftRel (ih u)))
      next _ => exact liftRel (ih x)

private theorem eqRel {t : Tr} {x y} (h : cls t x = cls t y) :
    EqvSame t x y := by
  have hx := toRep t x
  rw [h] at hx
  exact .seq hx (.rev (toRep t y))

theorem eqvSame_iff_closureEval {t : Tr} {x y} :
    EqvSame t x y ↔ closureEval t x y = true := by
  simpa [closureEval] using
    (Iff.intro (@relEq t x y) (@eqRel t x y))

theorem consistent_factors_cls {t : Tr} {p : Nat → Nat} {x y}
    (hc : Consistent t p) (he : cls t x = cls t y) : p x = p y := by
  have path := eqRel he
  clear he
  induction path with
  | idn => rfl
  | pos hm => exact of_decide_eq_true (hc _ hm)
  | rev _ ih => exact ih.symm
  | seq _ _ ih ik => exact ih.trans ik

theorem consistent_cls_of_consistent {t : Tr} {p : Nat → Nat}
    (hc : Consistent t p) : Consistent t (cls t) := by
  intro e hm
  rcases e with ⟨u,v,b⟩
  cases b with
  | true =>
    change decide (cls t u = cls t v) = true
    simp [posEq t u v hm]
  | false =>
    have hp := hc _ hm
    change decide (p u = p v) = false at hp
    have hn : cls t u ≠ cls t v := by
      intro he
      simp [consistent_factors_cls hc he] at hp
    change decide (cls t u = cls t v) = false
    simp [hn]

theorem fixes_implies_closureEval_acquires (n : Nat) (t : Tr) (hf : Fixes n t) :
    ∀ p, Consistent t p → Sharp n (closureEval t) p := by
  intro p hp x hx y hy
  simpa [closureEval] using
    (hf (cls t) p (consistent_cls_of_consistent hp) hp x hx y hy)

theorem acquires_implies_fixes {n : Nat} {t : Tr} {E : Eval}
    (h : ∀ p, Consistent t p → Sharp n E p) : Fixes n t := by
  intro p q hp hq x hx y hy
  exact (h p hp x hx y hy).symm.trans (h q hq x hx y hy)

theorem fixes_iff_closureEval_acquires {n : Nat} {t : Tr} :
    Fixes n t ↔ ∀ p, Consistent t p → Sharp n (closureEval t) p :=
  ⟨fixes_implies_closureEval_acquires n t, acquires_implies_fixes⟩

theorem fixes_iff_exists_sharp_eval {n : Nat} {t : Tr} :
    Fixes n t ↔ ∃ E : Eval, ∀ p, Consistent t p → Sharp n E p :=
  ⟨fun h => ⟨_, fixes_implies_closureEval_acquires n t h⟩,
   fun ⟨_,h⟩ => acquires_implies_fixes h⟩

def T_chain : Tr := [(0,1,true),(1,2,true)]
def T_bridge : Tr := [(0,2,true),(1,2,true)]

private theorem flatFix {n : Nat} {t : Tr}
    (h : ∀ x, x < n → cls t x = cls t 0) : Fixes n t := by
  intro p q hp hq x hx y hy
  have eq := (h x hx).trans (h y hy).symm
  exact ⟨fun _ => consistent_factors_cls hq eq,
    fun _ => consistent_factors_cls hp eq⟩

theorem chain_fixture :
    T_chain.length = 2 ∧ T_chain.length < 3 ∧ Fixes 3 T_chain ∧
    Sharp 3 (closureEval T_chain) (fun _ => 0) ∧
    sameT T_chain 0 2 = false ∧ ¬ Sharp 3 (sameT T_chain) (fun _ => 0) := by
  have flat (x : Nat) (hx : x < 3) : cls T_chain x = cls T_chain 0 := by
    have hs : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hs with h|h|h <;> subst x <;> decide
  refine ⟨rfl, by decide, flatFix flat, ?_, by decide, ?_⟩
  · intro x hx y hy
    simp [closureEval, (flat x hx).trans (flat y hy).symm]
  · intro h
    have bad := (h 0 (by decide) 2 (by decide)).mpr rfl
    exact Bool.noConfusion bad

theorem bridge_fixture :
    Fixes 2 T_bridge ∧ closureEval T_bridge 0 1 = true ∧
    closureEval (T_bridge.filter (fun e => decide (e.1 < 2 ∧ e.2.1 < 2))) 0 1 = false := by
  refine ⟨flatFix ?_, by decide, by decide⟩
  intro x hx
  have hs : x = 0 ∨ x = 1 := by omega
  rcases hs with h|h <;> subst x <;> decide

structure RungRegime where
  data : Nat
  forms : List Nat
  insts : List (Nat × List Nat)
  rules : List Nat
  reqs : List (Nat × Nat)

structure RungCtx where
  form : Nat
  slots : List (Option Nat)

def plugCtx (c : RungCtx) (d : Nat) :=
  (c.form, c.slots.map (fun s => s.getD d))

def derivableRung (r : RungRegime) (p : Nat × List Nat) : Prop :=
  p ∈ r.insts ∨ p.1 ∈ r.rules

instance (r : RungRegime) (p : Nat × List Nat) : Decidable (derivableRung r p) := by
  unfold derivableRung
  infer_instance

def wf (r : RungRegime) : Prop :=
  (∀ a ∈ r.forms, 1 ≤ a) ∧
  (∀ p ∈ r.insts, p.1 < r.forms.length ∧
     p.2.length = r.forms.getD p.1 0 ∧ ∀ d ∈ p.2, d < r.data) ∧
  (∀ f ∈ r.rules, f < r.forms.length) ∧
  (∀ p ∈ r.reqs, p.1 < p.2 ∧ p.2 < r.data)

def slotOk (n : Nat) : Option Nat → Prop
  | none => True
  | some i => i < n

def wfCtx (r : RungRegime) (c : RungCtx) : Prop :=
  c.form < r.forms.length ∧ c.slots.length = r.forms.getD c.form 0 ∧
    none ∈ c.slots ∧ ∀ s ∈ c.slots, slotOk r.data s

def separable (r : RungRegime) (i j : Nat) : Prop :=
  ∃ c, wfCtx r c ∧ ¬ (derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j))

def collapsed (r : RungRegime) (i j : Nat) : Prop :=
  ∀ c, wfCtx r c → (derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j))

def unarySeparatedBool (r : RungRegime) (i j : Nat) :=
  (List.range r.forms.length).any (fun f =>
    decide (derivableRung r (f,[i])) != decide (derivableRung r (f,[j])))

def AllArityOne (r : RungRegime) := ∀ a ∈ r.forms, a = 1

private theorem oneAt : ∀ (l : List Nat) (f : Nat),
    (∀ a ∈ l, a = 1) → f < l.length → l.getD f 0 = 1
  | [], _, _, hf => by simp at hf
  | a::_, 0, h, _ => h a (by simp)
  | _::l, f+1, h, hf =>
    oneAt l f (fun a ha => h a (by simp [ha])) (by simpa using hf)

theorem wfCtx_arity_one_slots {r : RungRegime} {c : RungCtx}
    (ha : AllArityOne r) (hc : wfCtx r c) : c.slots = [none] := by
  have hl := hc.2.1.trans (oneAt _ _ ha hc.1)
  have hm := hc.2.2.1
  cases he : c.slots with
  | nil => simp [he] at hl
  | cons s ss =>
    cases ss with
    | nil =>
      have hs : (none : Option Nat) = s := by simpa [he] using hm
      rw [← hs]
    | cons v vs => simp [he] at hl

theorem plugCtx_arity_one {r : RungRegime} {c : RungCtx}
    (ha : AllArityOne r) (hc : wfCtx r c) (d : Nat) :
    plugCtx c d = (c.form,[d]) := by
  simp [plugCtx, wfCtx_arity_one_slots ha hc]

private theorem bitDiff (P Q : Prop) [Decidable P] [Decidable Q] :
    (decide P != decide Q) = true ↔ ¬ (P ↔ Q) := by
  by_cases p : P <;> by_cases q : Q <;> simp [p,q]

theorem unarySeparatedBool_iff_separable_of_arity_one {r : RungRegime}
    (_hw : wf r) (ha : AllArityOne r) (i j : Nat) :
    unarySeparatedBool r i j = true ↔ separable r i j := by
  unfold unarySeparatedBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f,hf,hd⟩
    have b := List.mem_range.mp hf
    refine ⟨⟨f,[none]⟩, ?_, (bitDiff _ _).mp hd⟩
    exact ⟨b, (oneAt _ _ ha b).symm, by simp, by simp [slotOk]⟩
  · rintro ⟨c,hc,hn⟩
    simp only [plugCtx_arity_one ha hc] at hn
    exact ⟨c.form, List.mem_range.mpr hc.1, (bitDiff _ _).mpr hn⟩

theorem not_unarySeparatedBool_iff_collapsed_of_arity_one {r : RungRegime}
    (hw : wf r) (ha : AllArityOne r) (i j : Nat) :
    unarySeparatedBool r i j = false ↔ collapsed r i j := by
  have pos := unarySeparatedBool_iff_separable_of_arity_one hw ha i j
  constructor
  · intro h c hc
    by_cases eq : derivableRung r (plugCtx c i) ↔ derivableRung r (plugCtx c j)
    · exact eq
    · have e := pos.mpr ⟨c,hc,eq⟩
      simp [h] at e
  · intro h
    cases he : unarySeparatedBool r i j with
    | false => rfl
    | true =>
      obtain ⟨c,hc,hn⟩ := pos.mp he
      exact False.elim (hn (h c hc))

def binaryForm : RungRegime := ⟨3,[2],[(0,[0,0])],[],[]⟩
def unaryOnBinary : RungRegime := ⟨3,[2],[(0,[0])],[],[]⟩

theorem binary_fixture :
    wf binaryForm ∧ separable binaryForm 0 1 ∧ unarySeparatedBool binaryForm 0 1 = false := by
  refine ⟨?_, ?_, by decide⟩
  · simp [wf, binaryForm, List.getD]
  · refine ⟨⟨0,[none,none]⟩, ?_, ?_⟩
    · simp [wfCtx,binaryForm,slotOk,List.getD]
    · decide

theorem malformed_fixture :
    ¬ wf unaryOnBinary ∧ unarySeparatedBool unaryOnBinary 0 1 = true ∧
    ¬ separable unaryOnBinary 0 1 := by
  refine ⟨?_, by decide, ?_⟩
  · intro hw
    have h := (hw.2.1 (0,[0]) (by decide)).2.1
    exact (by decide : ([0] : List Nat).length ≠ 2) h
  · rintro ⟨c,hc,hn⟩
    have hf := hc.1
    change c.form < 1 at hf
    have f : c.form = 0 := by omega
    have hl := hc.2.1
    rw [f] at hl
    change c.slots.length = 2 at hl
    have no (d : Nat) : ¬ derivableRung unaryOnBinary (plugCtx c d) := by
      intro h
      rcases h with m|m
      · have e : plugCtx c d = (0,[0]) := by simpa [unaryOnBinary] using m
        have len := congrArg (fun p : Nat × List Nat => p.2.length) e
        simp [plugCtx, hl] at len
      · exact List.not_mem_nil m
    exact hn ⟨fun h => False.elim (no 0 h), fun h => False.elim (no 1 h)⟩

theorem any_missed_pair {r : RungRegime} (hw : wf r) (ha : AllArityOne r)
    (qs : List (Nat × Nat)) :
    qs.any (fun q => !unarySeparatedBool r q.1 q.2) = true ↔
      ∃ q ∈ qs, collapsed r q.1 q.2 := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨q,hm,h⟩
    exact ⟨q,hm,(not_unarySeparatedBool_iff_collapsed_of_arity_one hw ha _ _).mp
      (by simpa using h)⟩
  · rintro ⟨q,hm,h⟩
    refine ⟨q,hm,?_⟩
    simp [(not_unarySeparatedBool_iff_collapsed_of_arity_one hw ha _ _).mpr h]

def first? {α : Type} (b : α → Bool) : List α → Option Nat
  | [] => none
  | x::xs => if b x then some 0 else (first? b xs).map Nat.succ

def FirstAt {α : Type} (P : α → Prop) : List α → Nat → Prop
  | [], _ => False
  | x::_, 0 => P x
  | x::xs, k+1 => ¬ P x ∧ FirstAt P xs k

theorem first_scan {α : Type} (b : α → Bool) (P : α → Prop) (xs : List α)
    (h : ∀ x ∈ xs, b x = true ↔ P x) (k : Nat) :
    first? b xs = some k ↔ FirstAt P xs k := by
  induction xs generalizing k with
  | nil => simp [first?, FirstAt]
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    cases he : b x with
    | true =>
      have hp := head.mp he
      cases k <;> simp [first?, FirstAt, he, hp]
    | false =>
      have hn : ¬ P x := fun hp => Bool.noConfusion (he.symm.trans (head.mpr hp))
      cases k with
      | zero =>
        cases e : first? b xs <;> simp [first?, FirstAt, he, hn, e]
      | succ k =>
        have recIff := tail k
        cases e : first? b xs <;>
          simpa [first?, FirstAt, he, hn, e] using recIff

end RG2
```

**Terms and remaining gap.** The two pointwise matrices align before aggregation, so a scan for a marked collapsed pair and a first-hit scan with a pointwise specification can be justified constructively. The supplied text does not give the definitions of `honoursLabelBool`, `honour`, `hasDemandBool`, `HasDemand`, `firstDemandIndexOpt`, `IsFirstDemandIndex`, or the accepted-replay predicate. In particular, agreeing on a scan over `r.reqs` does not by itself identify the replay positions, the state tested at a position, or its index convention. I have not completed that exact declaration match or run the Lean file. I would not record all of RG2 as established on the strength of the two core proofs.

**statement500:** Full-transcript merging computes the least equivalence containing all positive probes. Given any consistent actor, the representatives are consistent, so fixing is equivalent to common sharpness by closure. With all form arities one, valid contexts are exactly indexed unary tests. The census gives 17 fixing transcripts, 3 witnessed lookup failures and 6 raw nontransitive matrices. Exact replay alignment remains unchecked.

```json
{"verdict":"UNKNOWN","claim_version":"v1","narrowing":null,"scope":"RG2 in full, including exact named stake/demand/replay alignment and the finite census","counterexample":null,"lean_theorems":["RG2.eqvSame_iff_closureEval","RG2.consistent_factors_cls","RG2.consistent_cls_of_consistent","RG2.fixes_implies_closureEval_acquires","RG2.acquires_implies_fixes","RG2.fixes_iff_closureEval_acquires","RG2.fixes_iff_exists_sharp_eval","RG2.chain_fixture","RG2.bridge_fixture","RG2.wfCtx_arity_one_slots","RG2.plugCtx_arity_one","RG2.unarySeparatedBool_iff_separable_of_arity_one","RG2.not_unarySeparatedBool_iff_collapsed_of_arity_one","RG2.binary_fixture","RG2.malformed_fixture","RG2.any_missed_pair","RG2.first_scan"],"terms":["Close over all transcript endpoints before applying the cutoff.","Fixes and common sharpness quantify over consistent actors, also when there are none.","The count three requires witnessed lookup failure; raw nontransitivity has count six.","The unary context equivalence uses valid form index, singleton arity, and hole membership.","Search lifting needs positionwise alignment on exactly the accepted states and the same index convention."],"blockers":["Exact stake, demand, and replay definitions not supplied or matched; generic search terms are not the three requested named alignment terms.","Standalone programs not replayed and axiom output not inspected."],"statement500":"Full-transcript merging computes the least equivalence containing all positive probes. Given any consistent actor, the representatives are consistent, so fixing is equivalent to common sharpness by closure. With all form arities one, valid contexts are exactly indexed unary tests. The census gives 17 fixing transcripts, 3 witnessed lookup failures and 6 raw nontransitive matrices. Exact replay alignment remains unchecked."}
```