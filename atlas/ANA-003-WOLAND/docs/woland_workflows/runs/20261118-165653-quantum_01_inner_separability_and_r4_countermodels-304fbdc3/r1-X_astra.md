**Proposed verdict: REFUTED for `claim_v1`.** QM1.2 asserts an implication from a law about one report list to a law about the reports of two different states. Counting only distinct origins satisfies the list law. It does not constrain which origins are present at the mixed state.

**Exact statement and scope.** Keep \(P=\mathbb Z^2\), \(M(m,n)=(m+n,m-n)\), and all three parts of QM1 as a conjunction, including the census on \([-4,4]^3\). The decisive counterstatement to part 2 is this: for a fixed lineage and probe there exist a count of distinct matching origins \(W\) and a report assignment \(L:P\to\mathrm{List}(\mathrm{Report})\) such that
\[
\begin{aligned}
W(r::r::t)&=W(r::t) &&\text{for every }r,t,\\
W(L(z))&=q_{\rm Coupled}(z) &&\text{for every }z,\\
W(L(Mz))&=2W(L(z)) &&\text{for every }z.
\end{aligned}
\]
Counts in the last two equalities are included in \(\mathbb Z\). In particular the readout at \((1,0)\) is 1. This contradicts even failure of *global* mixing, not just failure at that state. No narrowing of v1 is needed for this refutation: it uses the quantifier “any count-once readout invariant under duplicating a witness.” It is not a refutation of a different implication with additional terms restricting \(L\).

### Proof

**The report assignment.** Issue one matching report with origin \(i\) for each \(0\le i<q_{\rm Coupled}(z)\), and count each matching origin once. At \((1,0)\) the origin list is \([0]\); at \(M(1,0)=(1,1)\) it is \([1,0]\). Duplicating the first report gives \([0,0]\), not \([1,0]\). The construction works at every integer state by the nonnegativity and mixing identity proved below. More generally it works for *any* list counter \(W\) supplied with lists \(I(n)\) satisfying \(W(I(n))=n\): take \(L(z)=I(q_{\rm Coupled}(z))\). This latter proof does not inspect an implementation of `witnessCount`.

A carrier-level term \(f(2z)=f(z)\) would give a different result. Since \(M^2z=2z\), if both mixing equations at \(z\) and \(Mz\) hold, then \(f(z)=4f(z)\). Thus for \(f(z)\ne0\) **at least one of those two equations** must fail. Even with that extra term the equation need not fail at \(z\): counting the nonzero slots is invariant under carrier doubling and goes from 1 to 2 in the step \((1,0)\mapsto(1,1)\).

**Coupled form and slots.** Expansion gives \(4q_{\rm Coupled}(m,n)=(2m-n)^2+7n^2\). This is nonnegative, and vanishing requires first \(n=0\), then \(m=0\). For the general census form \(Q=Am^2+Dmn+Cn^2\), the exact residual is
\[
Q(Mz)-2Q(z)=(C+D-A)(m^2-2mn-n^2).
\]
This proves sufficiency of \(C=A-D\) on *all* integer states; the axis unit proves necessity. In particular the coupled form mixes. For outer mixing, adding \(Q(a+b)\) and \(Q(a-b)\) cancels every term linear in a coordinate from each of \(a,b\), leaving \(2Q(a)+2Q(b)\). The sector sum is swap-invariant and additive on disjoint sectors because \(Q(0)=0\). The coupled form takes the axis unit values 1 and 2, so it has no nonunit common value divisor and is not one weight times \(m^2+n^2\). Its value at \((1,1)\) is 2, not the split sum 3.

For an arbitrary \(f:P\to\mathbb Z\), applying slot-disjoint additivity to two zero inputs gives \(f(0)=0\); applying it to \((m,0),(0,n)\) gives `Split`. Conversely, expand by `Split`. In each slot at least one input coordinate is zero, so the contribution from that slot is the sum of the two separate contributions, using \(f(0)=0\).

**Pair cost.** Componentwise operations obey the integer additive group and scaling identities. The sum of the two absolute values is nonnegative, invariant under negation, and doubles under doubling. At \(u=(1,0),w=(0,1)\) the capacity sides are \(2^2+2^2=8\) and \(2(1^2+1^2)=4\). With \(v=(1,-1)\) and \(q>0\), the cost at \(qu+pv\) is \(|q+p|+|-p|\ge(q+p)-p=q\), proving the forward squared inequality for every integer \(p\). In reverse the cost is \(|q+p|+q\); the squared inequality fails exactly when \(-2q<p<0\). This gives the witness \((p,q)=(-1,1)\) with sides 1 and 4, and **48** reverse failures on \(1\le q\le8,\ -8\le p\le8\). The count is \(1+3+5+7+8+8+8+8\).

**Finite census.** Put \(H=4AC-D^2\). PSD is equivalent to \(A,C\ge0,\ H\ge0\); strict positive definiteness is equivalent to \(A,C>0,\ H>0\). Indeed, for \(A>0\), \(4AQ=(2Am+Dn)^2+Hn^2\), and \((-D,2A)\) tests the sign of \(H\). The axis units test \(A,C\). For \(A=0,\ D\ne0\) take \(n=1,\ m=-(|C|+1)D\) to obtain a negative value. The common value divisors are exactly the common divisors of \(A,D,C\), by the values at the two axis units and their sum. `Split` is equivalent to \(D=0\). Thus the finite counts are sums of explicit integer flags, not classifications inferred from a sample of states.

| Flag on the 729 triples | Count |
|---|---:|
| PSD | 137 |
| Strictly positive definite | 120 |
| Inner mixing | 61 |
| Coprime value set | 578 |
| Split | 81 |
| PSD and mixing | 17 |
| Strictly positive definite and mixing | 16 |
| Strictly positive definite, mixing, coprime | 11 |
| All of the preceding three terms and split | 1 |

Of the 11 in the penultimate row, \((1,-1,2)\) is one of the 10 nonsplit forms. The following file specifies the exact finite tests, including the singleton coefficient box, the discriminant boundary, and the open endpoints of the reverse-failure interval.

```rust
type Z = i64;
type Pair = (Z, Z);

fn add(a: Z, b: Z) -> Z { a.checked_add(b).expect("add overflow") }
fn sub(a: Z, b: Z) -> Z { a.checked_sub(b).expect("sub overflow") }
fn mul(a: Z, b: Z) -> Z { a.checked_mul(b).expect("mul overflow") }
fn neg(a: Z) -> Z { a.checked_neg().expect("neg overflow") }
fn mag(a: Z) -> Z { a.checked_abs().expect("abs overflow") }
fn sq(a: Z) -> Z { mul(a, a) }

fn gcd(x: Z, y: Z) -> Z {
    let (mut a, mut b) = (mag(x), mag(y));
    while b != 0 {
        let r = a.checked_rem(b).expect("remainder refused");
        a = b;
        b = r;
    }
    a
}

fn form(a: Z, d: Z, c: Z, (m, n): Pair) -> Z {
    add(add(mul(a, sq(m)), mul(d, mul(m, n))), mul(c, sq(n)))
}

fn flags(a: Z, d: Z, c: Z) -> [bool; 10] {
    let h = sub(mul(4, mul(a, c)), sq(d));
    let psd = a >= 0 && c >= 0 && h >= 0;
    let pd = a > 0 && c > 0 && h > 0;
    let mix = c == sub(a, d);
    let cop = gcd(gcd(a, c), d) == 1;
    let split = d == 0;
    [true, psd, pd, mix, cop, split, psd && mix, pd && mix,
     pd && mix && cop, pd && mix && cop && split]
}

fn census(r: Z) -> [Z; 10] {
    let mut counts = [0; 10];
    for a in neg(r)..=r {
        for d in neg(r)..=r {
            for c in neg(r)..=r {
                for (v, yes) in counts.iter_mut().zip(flags(a, d, c)) {
                    if yes { *v = add(*v, 1); }
                }
            }
        }
    }
    counts
}

#[test]
fn checked_census() {
    assert_eq!(census(0), [1,1,0,1,0,1,1,0,0,0]);
    assert_eq!(census(4), [729,137,120,61,578,81,17,16,11,1]);
    assert_eq!(flags(1,neg(1),2),
               [true,true,true,true,true,false,true,true,true,false]);
    assert!(!flags(1,3,1)[1]);
    assert!(flags(1,2,1)[1]);
    assert!(!flags(1,2,1)[2]);
    assert!(!flags(2,0,2)[4]);
    assert!(!flags(0,1,1)[1]);
}

fn mixed((m, n): Pair) -> Pair { (add(m,n), sub(m,n)) }
fn qc(z: Pair) -> Z { form(1,neg(1),2,z) }
fn reports(z: Pair) -> Vec<Z> { (0..qc(z)).rev().collect() }
fn count(ids: &[Z]) -> Z {
    let origins: std::collections::BTreeSet<Z> = ids.iter().copied().collect();
    Z::try_from(origins.len()).expect("count overflow")
}

#[test]
fn checked_count_once() {
    assert_eq!(count(&reports((0,0))), 0);
    assert_eq!(reports((1,0)), vec![0]);
    assert_eq!(reports((1,1)), vec![1,0]);
    assert_eq!(count(&[0,0]), 1);
    assert_eq!(add(qc((1,0)), qc((0,1))), 3);
    for m in neg(4)..=4 {
        for n in neg(4)..=4 {
            let z = (m,n);
            let ids = reports(z);
            let w = count(&ids);
            assert_eq!(w, qc(z));
            assert_eq!(w == 0, z == (0,0));
            assert_eq!(mul(4,w), add(sq(sub(mul(2,m),n)), mul(7,sq(n))));
            if let Some(&r) = ids.first() {
                let mut dup = vec![r];
                dup.extend_from_slice(&ids);
                assert_eq!(count(&dup), w);
            }
            assert_eq!(count(&reports(mixed(z))), mul(2,w));
        }
    }
}

fn plus(u: Pair, v: Pair) -> Pair { (add(u.0,v.0), add(u.1,v.1)) }
fn scale(k: Z, u: Pair) -> Pair { (mul(k,u.0), mul(k,u.1)) }
fn norm(u: Pair) -> Z { sq(add(mag(u.0), mag(u.1))) }
fn probe(u: Pair, v: Pair, p: Z, q: Z) -> (Z,Z) {
    (norm(plus(scale(q,u), scale(p,v))), mul(sq(q), norm(u)))
}

#[test]
fn checked_pair_cost() {
    let u = (1,0);
    let w = (0,1);
    let v = (1,neg(1));
    assert_eq!(add(norm(plus(u,w)), norm(plus(u,scale(neg(1),w)))), 8);
    assert_eq!(mul(2,add(norm(u),norm(w))), 4);
    let mut fails = 0;
    for q in 1..=8 {
        for p in neg(8)..=8 {
            let (x,y) = probe(u,v,p,q);
            assert!(x >= y);
            let (x,y) = probe(v,u,p,q);
            assert_eq!(x < y, neg(mul(2,q)) < p && p < 0);
            if x < y { fails = add(fails,1); }
        }
    }
    assert_eq!(fails, 48);
    assert_eq!(probe(v,u,neg(1),1), (1,4));
    assert_eq!(probe(v,u,neg(2),1), (4,4));
    assert_eq!(probe(v,u,0,1), (4,4));
}
```

**Core file and correspondence.** `mix_of_supply` accepts an arbitrary counter rather than assuming a particular report type. `pair_image_failures` accepts arbitrary carrier operations and transfers both negative results along a map preserving the operations and cost. Thus the calculation needed for a transport is explicit. `ComparisonTerms` below packages the displayed base laws for the standalone example; its field count is **not** evidence that it is the declaration in `DER-80..85`. Neither that upstream declaration nor the source signature of `DER-13001` is supplied here for a declaration-by-declaration check.

```lean
namespace DER14600

abbrev P := Int × Int
def padd (x y : P) : P := (x.1 + y.1, x.2 + y.2)
def psub (x y : P) : P := (x.1 - y.1, x.2 - y.2)
def pneg (x : P) : P := (-x.1, -x.2)
def psmul (k : Int) (x : P) : P := (k*x.1, k*x.2)
def M (z : P) : P := (z.1 + z.2, z.1 - z.2)

def MixLaw (f : P → Int) (p k : Int) : Prop :=
  ∀ z, k * f (M z) = p * f z
def Keeps (f g : P × P → Int) (p k : Int) : Prop :=
  ∀ a b, k * g (padd a b, psub a b) = p * f (a,b)
def Split (f : P → Int) : Prop :=
  ∀ m n, f (m,n) = f (m,0) + f (0,n)
def CoprimeCount (f : P → Int) : Prop :=
  ∀ d : Int, (∀ z, d ∣ f z) → d ∣ (1 : Int)
def disj {U : Type} (o : U) (x y : U × U) : Prop :=
  (x.1 = o ∨ y.1 = o) ∧ (x.2 = o ∨ y.2 = o)
def SlotDisjointAdd (f : P → Int) : Prop :=
  ∀ x y, disj 0 x y → f (padd x y) = f x + f y

namespace UnitCalibration
def E (z : P) : Int := z.1*z.1 + z.2*z.2
end UnitCalibration

def qCoupled (z : P) : Int := z.1*z.1 - z.1*z.2 + 2*(z.2*z.2)
def rCoupled (z : P × P) : Int := qCoupled z.1 + qCoupled z.2

private theorem twoMul (x : Int) : 2*x = x+x := by omega

theorem four_mul_qCoupled_sq_sum (m n : Int) :
    4*qCoupled (m,n) = (2*m-n)*(2*m-n) + 7*(n*n) := by
  simp only [qCoupled, twoMul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h := Int.mul_comm n m
  omega

private theorem sqPos {x : Int} (h : x ≠ 0) : 0 < x*x := by
  by_cases hp : 0 < x
  · exact Int.mul_pos hp hp
  · have hn : 0 < -x := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_pos hn hn

private theorem sqNN (x : Int) : 0 ≤ x*x := by
  by_cases h : x = 0
  · subst x; decide
  · have hh := sqPos h
    omega

theorem qCoupled_nonneg (z : P) : 0 ≤ qCoupled z := by
  rcases z with ⟨m,n⟩
  have h := four_mul_qCoupled_sq_sum m n
  have h₁ := sqNN (2*m-n)
  have h₂ := sqNN n
  omega

theorem qCoupled_eq_zero_iff (z : P) : qCoupled z = 0 ↔ z = (0,0) := by
  constructor
  · rcases z with ⟨m,n⟩
    intro h
    have hn : n = 0 := by
      by_cases he : n = 0
      · exact he
      · have hp := sqPos he
        have ha := sqNN (2*m-n)
        have hb := four_mul_qCoupled_sq_sum m n
        omega
    subst n
    have hm : m*m = 0 := by simpa [qCoupled] using h
    by_cases e : m = 0
    · subst m; rfl
    · have hp := sqPos e
      omega
  · rintro rfl
    rfl

theorem qCoupled_inner_mix : MixLaw qCoupled 2 1 := by
  rintro ⟨m,n⟩
  simp only [qCoupled, M, Int.one_mul, twoMul, Int.add_mul, Int.mul_add,
    Int.sub_mul, Int.mul_sub]
  have h := Int.mul_comm n m
  omega

private theorem paddL (x : P) : padd (0,0) x = x := by cases x; simp [padd]
private theorem paddR (x : P) : padd x (0,0) = x := by cases x; simp [padd]
private theorem qcZero : qCoupled (0,0) = 0 := rfl

theorem rCoupled_outer_disjoint_add (a b c d : P)
    (hh : disj ((0,0) : P) (a,b) (c,d)) :
    rCoupled (padd a c,padd b d) = rCoupled (a,b) + rCoupled (c,d) := by
  rcases hh with ⟨h,k⟩
  change a = (0,0) ∨ c = (0,0) at h
  change b = (0,0) ∨ d = (0,0) at k
  rcases h with h|h <;> rcases k with k|k <;>
    simp only [rCoupled, h, k, paddL, paddR, qcZero, Int.zero_add, Int.add_zero] <;>
    omega

theorem rCoupled_outer_swap (a b : P) : rCoupled (a,b) = rCoupled (b,a) :=
  Int.add_comm _ _

theorem rCoupled_outer_mix : Keeps rCoupled rCoupled 2 1 := by
  rintro ⟨m,n⟩ ⟨a,b⟩
  simp only [rCoupled, qCoupled, padd, psub, twoMul, Int.one_mul,
    Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  omega

theorem qCoupled_unit_atom : qCoupled (1,0) = 1 := rfl

theorem qCoupled_coprimeCount : CoprimeCount qCoupled := by
  intro d h
  exact h (1,0)

theorem not_split_qCoupled : ¬ Split qCoupled := by
  intro h
  have e := h 1 1
  change (2 : Int) = 3 at e
  omega

theorem qCoupled_not_isotropic_square :
    ¬ ∃ w : Int, ∀ z, qCoupled z = w * UnitCalibration.E z := by
  rintro ⟨w,h⟩
  have ha := h (1,0)
  have hb := h (0,1)
  change (1 : Int) = w*1 at ha
  change (2 : Int) = w*1 at hb
  omega

theorem slotDisjointAdd_iff (f : P → Int) :
    SlotDisjointAdd f ↔ f (0,0) = 0 ∧ Split f := by
  constructor
  · intro h
    have hz := h (0,0) (0,0) ⟨Or.inl rfl, Or.inl rfl⟩
    change f (0,0) = f (0,0) + f (0,0) at hz
    refine ⟨by omega, ?_⟩
    intro m n
    simpa only [padd, Int.zero_add, Int.add_zero] using
      h (m,0) (0,n) ⟨Or.inr rfl, Or.inl rfl⟩
  · rintro ⟨hz,hs⟩ ⟨a,b⟩ ⟨c,d⟩ hh
    change (a = 0 ∨ c = 0) ∧ (b = 0 ∨ d = 0) at hh
    rcases hh with ⟨ha,hb⟩
    change f (a+c,b+d) = f (a,b) + f (c,d)
    rw [hs (a+c) (b+d), hs a b, hs c d]
    rcases ha with h|h <;> rcases hb with k|k <;>
      simp only [h, k, Int.add_zero, Int.zero_add, hz] <;> omega

-- No constraints on a counter besides the indicated supply equation.
theorem mix_of_supply {R : Type} (W : List R → Nat) (I : Nat → List R)
    (hI : ∀ n, W (I n) = n) :
    ∃ L : P → List R, (∀ z, Int.ofNat (W (L z)) = qCoupled z) ∧
      MixLaw (fun z => Int.ofNat (W (L z))) 2 1 := by
  let L := fun z : P => I (qCoupled z).toNat
  have he (z : P) : Int.ofNat (W (L z)) = qCoupled z := by
    change Int.ofNat (W (I (qCoupled z).toNat)) = qCoupled z
    rw [hI]
    have hh := qCoupled_nonneg z
    omega
  refine ⟨L, he, ?_⟩
  intro z
  change 1 * Int.ofNat (W (L (M z))) = 2 * Int.ofNat (W (L z))
  simpa only [he] using qCoupled_inner_mix z

abbrev Report := Nat × Nat × Nat
def ids (s p : Nat) : List Report → List Nat
  | [] => []
  | r :: rs =>
    if r.1 = s ∧ r.2.1 = p then r.2.2 :: ids s p rs else ids s p rs

def countIds : List Nat → Nat
  | [] => 0
  | i :: t => if i ∈ t then countIds t else (countIds t).succ

def witnessCount (s p : Nat) (rs : List Report) : Nat := countIds (ids s p rs)

private theorem countDup (i : Nat) (t : List Nat) :
    countIds (i :: i :: t) = countIds (i :: t) := by simp [countIds]

theorem witnessCount_dup (s p : Nat) (r : Report) (rs : List Report) :
    witnessCount s p (r :: r :: rs) = witnessCount s p (r :: rs) := by
  by_cases h : r.1 = s ∧ r.2.1 = p <;> simp [witnessCount, ids, h, countDup]

def issued (s p : Nat) : Nat → List Report
  | 0 => []
  | n+1 => (s,p,n) :: issued s p n

private def marks : Nat → List Nat
  | 0 => []
  | n+1 => n :: marks n

private theorem issuedIds (s p n : Nat) : ids s p (issued s p n) = marks n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [issued, ids, marks, ih]

private theorem markLt (k n : Nat) : k ∈ marks n → k < n := by
  induction n with
  | zero => simp [marks]
  | succ n ih =>
    intro h
    change k ∈ n :: marks n at h
    rcases List.mem_cons.mp h with e|t
    · omega
    · have hlt := ih t
      omega

private theorem marksCount (n : Nat) : countIds (marks n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n ∉ marks n := fun t => (Nat.lt_irrefl n) (markLt n n t)
    simp [marks, countIds, hn, ih]

theorem issuedCount (s p n : Nat) : witnessCount s p (issued s p n) = n := by
  unfold witnessCount
  rw [issuedIds, marksCount]

theorem observation_counterexample (s p : Nat) :
    (∀ r rs, witnessCount s p (r :: r :: rs) = witnessCount s p (r :: rs)) ∧
    ∃ L : P → List Report,
      (∀ z, Int.ofNat (witnessCount s p (L z)) = qCoupled z) ∧
      MixLaw (fun z => Int.ofNat (witnessCount s p (L z))) 2 1 :=
  ⟨witnessCount_dup s p, mix_of_supply _ _ (issuedCount s p)⟩

theorem doubling_obstruction (f : P → Int) (z : P)
    (hd : f (psmul 2 z) = f z) (hn : f z ≠ 0) :
    ¬ (f (M z) = 2*f z ∧ f (M (M z)) = 2*f (M z)) := by
  have hm : M (M z) = psmul 2 z := by
    apply Prod.ext <;> simp only [M, psmul] <;> omega
  rintro ⟨ha,hb⟩
  rw [hm, hd] at hb
  omega

-- Operations-only predicates, also usable with projections of another type.
def N {U : Type} (c : U → Int) (x : U) : Int := c x * c x
def Capacity {U : Type} (a : U → U → U) (n : U → U) (c : U → Int) : Prop :=
  ∀ u v, N c (a u v) + N c (a u (n v)) = 2*(N c u + N c v)
def Probe {U : Type} (a : U → U → U) (s : Int → U → U) (c : U → Int)
    (u v : U) : Prop :=
  ∀ p q : Int, 0 < q → q*q*N c u ≤ N c (a (s q u) (s p v))
def Reciprocal {U : Type} (a : U → U → U) (s : Int → U → U) (c : U → Int) : Prop :=
  ∀ u v, Probe a s c u v → Probe a s c v u

structure ComparisonTerms where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Int → Carrier → Carrier
  cost : Carrier → Int
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add : ∀ x, add (neg x) x = zero
  zero_smul : ∀ x, smul 0 x = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ k l x, smul (k*l) x = smul k (smul l x)
  add_smul : ∀ k l x, smul (k+l) x = add (smul k x) (smul l x)
  smul_add : ∀ k x y, smul k (add x y) = add (smul k x) (smul k y)
  cost_nonneg : ∀ x, 0 ≤ cost x
  cost_neg : ∀ x, cost (neg x) = cost x
  cost_double : ∀ x, cost (add x x) = 2*cost x

def ComparisonTerms.CapacityConservation (T : ComparisonTerms) :=
  Capacity T.add T.neg T.cost
def ComparisonTerms.Reciprocity (T : ComparisonTerms) :=
  Reciprocal T.add T.smul T.cost

def mag (a : Int) : Int := Int.ofNat a.natAbs
def pairCost (u : P) : Int := mag u.1 + mag u.2

private theorem magCases (a : Int) :
    (0 ≤ a ∧ mag a = a) ∨ (a ≤ 0 ∧ mag a = -a) := by
  cases a with
  | ofNat n => exact Or.inl ⟨by omega, rfl⟩
  | negSucc n => exact Or.inr ⟨by omega, rfl⟩

private theorem leMag (a : Int) : a ≤ mag a := by
  rcases magCases a with ⟨h,e⟩ | ⟨h,e⟩ <;> omega

private theorem magNeg (a : Int) : mag (-a) = mag a := by
  rcases magCases a with ⟨h,e⟩ | ⟨h,e⟩ <;>
    rcases magCases (-a) with ⟨k,f⟩ | ⟨k,f⟩ <;> omega

private theorem magDouble (a : Int) : mag (a+a) = 2*mag a := by
  rcases magCases a with ⟨h,e⟩ | ⟨h,e⟩ <;>
    rcases magCases (a+a) with ⟨k,f⟩ | ⟨k,f⟩ <;> omega

def l1PairComparison : ComparisonTerms where
  Carrier := P
  zero := (0,0)
  add := padd
  neg := pneg
  smul := psmul
  cost := pairCost
  add_assoc := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    simp [padd, Int.add_assoc]
  add_comm := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [padd, Int.add_comm]
  zero_add := paddL
  neg_add := by rintro ⟨a,b⟩; simp [padd, pneg]
  zero_smul := by rintro ⟨a,b⟩; simp [psmul]
  one_smul := by rintro ⟨a,b⟩; simp [psmul]
  mul_smul := by rintro k l ⟨a,b⟩; simp [psmul, Int.mul_assoc]
  add_smul := by rintro k l ⟨a,b⟩; simp [psmul, padd, Int.add_mul]
  smul_add := by rintro k ⟨a,b⟩ ⟨c,d⟩; simp [psmul, padd, Int.mul_add]
  cost_nonneg := by
    intro x
    change 0 ≤ Int.ofNat x.1.natAbs + Int.ofNat x.2.natAbs
    omega
  cost_neg := by rintro ⟨a,b⟩; simp [pairCost, pneg, magNeg]
  cost_double := by
    rintro ⟨a,b⟩
    change mag (a+a) + mag (b+b) = 2*(mag a + mag b)
    rw [magDouble a, magDouble b]
    omega

theorem not_l1Pair_capacityConservation : ¬ l1PairComparison.CapacityConservation := by
  intro h
  have e := h (1,0) (0,1)
  change (8 : Int) = 4 at e
  omega

theorem l1Pair_forward : Probe padd psmul pairCost (1,0) (1,-1) := by
  intro p q hq
  have hv : padd (psmul q (1,0)) (psmul p (1,-1)) = (q+p,-p) := by
    simp [padd, psmul, Int.mul_neg]
  rw [hv, show N pairCost (1,0) = 1 from rfl, Int.mul_one]
  let t := mag (q+p) + mag (-p)
  change q*q ≤ t*t
  have ht : q ≤ t := by
    have h₁ := leMag (q+p)
    have h₂ := leMag (-p)
    dsimp only [t]
    omega
  have hp := Int.mul_nonneg (show 0 ≤ t-q by omega) (show 0 ≤ t+q by omega)
  have he : (t-q)*(t+q) = t*t - q*q := by
    simp only [Int.sub_mul, Int.mul_add]
    have hh := Int.mul_comm q t
    omega
  omega

theorem not_l1Pair_reciprocity : ¬ l1PairComparison.Reciprocity := by
  intro h
  have e := h (1,0) (1,-1) l1Pair_forward (-1) 1 (by decide)
  change (4 : Int) ≤ 1 at e
  omega

theorem pair_image_failures {U : Type} (a : U → U → U) (n : U → U)
    (s : Int → U → U) (c : U → Int) (i : P → U)
    (ha : ∀ x y, a (i x) (i y) = i (padd x y))
    (hn : ∀ x, n (i x) = i (pneg x))
    (hs : ∀ k x, s k (i x) = i (psmul k x))
    (hc : ∀ x, c (i x) = pairCost x) :
    (¬ Capacity a n c) ∧ (¬ Reciprocal a s c) := by
  have hp (x y : P) : Probe a s c (i x) (i y) ↔ Probe padd psmul pairCost x y := by
    simp only [Probe, N, hs, ha, hc]
  constructor
  · intro h
    apply not_l1Pair_capacityConservation
    intro x y
    change N pairCost (padd x y) + N pairCost (padd x (pneg y)) =
      2*(N pairCost x + N pairCost y)
    simpa only [N, hn, ha, hc] using h (i x) (i y)
  · intro h
    apply not_l1Pair_reciprocity
    intro x y hxy
    exact (hp y x).mp (h (i x) (i y) ((hp x y).mpr hxy))

end DER14600
```

**Terms and evidence.** The coupled form distinguishes `inner_separability_terms` from the stated mixing and calibration equations. The pair cost distinguishes `capacity_conservation_terms` and `reciprocity_terms` from the displayed base laws; it does not distinguish reciprocity from base laws *plus* capacity conservation. The observation refutation requires only that the disputed implication quantify over report assignments without a further restriction connecting \(L(z)\) and \(L(Mz)\). To apply the positive constructions to the named repository declarations still requires checking their signatures, constructing the upstream structure, and checking the report and mixing terms. None of those steps follows from a local type name or a finite test. Neither revised file has been executed here; kernel acceptance, selected axioms, and Rust replay are unverified. No repository change or DER/OWE status change is asserted.

**statement500:** Give z exactly qCoupled(z) distinct matching origins. Counting once per origin ignores a duplicate but doubles under M at every state and is positive off zero. This refutes the list-only mixing obstruction. The coupled form is not split; the pair L1 cost violates capacity conservation and reciprocity.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "The frozen conjunction, by QM1.2's universal implication from report-list duplicate invariance alone to failure of MixLaw on nonzero integer states. The refutation is not a claim about an implication with additional state-to-report terms.",
  "counterexample": "Fix the lineage and probe. At z issue one matching report for each integer i with 0 <= i < qCoupled(z). The distinct-origin count is duplicate-idempotent, equals qCoupled(z), is 1 at (1,0), and satisfies f(Mz)=2f(z) for every z.",
  "lean_theorems": [
    "DER14600.MixLaw",
    "DER14600.Keeps",
    "DER14600.Split",
    "DER14600.CoprimeCount",
    "DER14600.SlotDisjointAdd",
    "DER14600.UnitCalibration.E",
    "DER14600.qCoupled",
    "DER14600.rCoupled",
    "DER14600.four_mul_qCoupled_sq_sum",
    "DER14600.qCoupled_nonneg",
    "DER14600.qCoupled_eq_zero_iff",
    "DER14600.qCoupled_inner_mix",
    "DER14600.rCoupled_outer_disjoint_add",
    "DER14600.rCoupled_outer_swap",
    "DER14600.rCoupled_outer_mix",
    "DER14600.qCoupled_unit_atom",
    "DER14600.qCoupled_coprimeCount",
    "DER14600.not_split_qCoupled",
    "DER14600.qCoupled_not_isotropic_square",
    "DER14600.slotDisjointAdd_iff",
    "DER14600.mix_of_supply",
    "DER14600.witnessCount",
    "DER14600.witnessCount_dup",
    "DER14600.issuedCount",
    "DER14600.observation_counterexample",
    "DER14600.doubling_obstruction",
    "DER14600.N",
    "DER14600.Capacity",
    "DER14600.Probe",
    "DER14600.Reciprocal",
    "DER14600.ComparisonTerms",
    "DER14600.ComparisonTerms.CapacityConservation",
    "DER14600.ComparisonTerms.Reciprocity",
    "DER14600.pairCost",
    "DER14600.l1PairComparison",
    "DER14600.not_l1Pair_capacityConservation",
    "DER14600.l1Pair_forward",
    "DER14600.not_l1Pair_reciprocity",
    "DER14600.pair_image_failures"
  ],
  "terms": [
    "Integer states with M(m,n)=(m+n,m-n)",
    "Count once per distinct matching origin",
    "The disputed universal implication specifies no cross-state restriction on the origin supply",
    "inner_separability_terms",
    "capacity_conservation_terms",
    "reciprocity_terms"
  ],
  "blockers": [
    "No Lean 4.33.0 replay or selected-axiom audit of this file.",
    "No Rust replay of this file.",
    "Correspondence to the named upstream mixing, calibration, report and Comparison declarations is unverified. In particular, the standalone structure is not an inhabitant checked against the repository's TwoMoves.Comparison, and admissibility of this report assignment under any additional upstream terms is not established."
  ],
  "statement500": "Give z exactly qCoupled(z) distinct matching origins. Counting once per origin ignores a duplicate but doubles under M at every state and is positive off zero. This refutes the list-only mixing obstruction. The coupled form is not split; the pair L1 cost violates capacity conservation and reciprocity."
}
```