**Proposed verdict: REFUTED for `claim_v1`.** The failure is in part 2, not in either of the proposed cost inequalities. Duplicating a report and applying \(M(m,n)=(m+n,m-n)\) are different operations.

**Exact counterstatement.** There is a map \(L:\mathbb Z^2\to\mathrm{List}(\mathrm{Report})\) and a count \(W\) of distinct matching origins such that
\[
\begin{split}
 &\forall r,t,\quad W(r::r::t)=W(r::t),\\
 &\forall z,\quad W(L(Mz))=2W(L(z)),\\
 &W(L(1,0))=1.
\end{split}
\]
Here the lineage and probe are fixed, and the values of \(W\) are included in \(\mathbb Z\) for the mixing equation. Thus even **global** mixing is possible under the stated report-duplication invariance.

**Proof, starting at the smallest positive count.** Give \((1,0)\) the origin list \([0]\) and \(M(1,0)=(1,1)\) the origin list \([1,0]\). Doubling the report for origin \(0\) gives \([0,0]\), whose count is still 1. It does not give \([1,0]\), whose count is 2. For the global extension, give \(z=(m,n)\) the list of distinct origins from \(m^2+n^2-1\) down to 0, empty when \(m^2+n^2=0\). Then the mixing equation is exactly
\[
(m+n)^2+(m-n)^2=2(m^2+n^2).
\]
The count uses only origin identity, not a multiplicity weight. The freedom used by the counterexample is in the **state-to-reports map**.

Even if one adds \(q(2z)=q(z)\), a pointwise failure at *every* state with positive readout still does not follow: counting the nonzero slots, with the slot labels as origins, gives 1 at \((1,0)\) and 2 at \((1,1)\). What that extra term rules out is a *global* mixing law for a nonzero readout, since \(M^2z=2z\) would give \(q(z)=4q(z)\).

The other integer calculations give the following results:

* Expanding \(4q_{\rm Coupled}\) gives \((2m-n)^2+7n^2\). Vanishing first implies \(n=0\), then \(m=0\). Substitution of \(Mz\) doubles the form. Outer mixing holds by cancellation of the cross terms between sectors. The axis values are 1 and 2, but the value at \((1,1)\) is 2, not 3. The unit value rules out every common count divisor greater than 1.
* In slot-disjoint additivity, two zero inputs give zero normalization, and inputs \((m,0),(0,n)\) give `Split`. Conversely, expand the three readouts by `Split`; in each slot one summand is zero, and zero normalization removes the extra zero contributions.
* For the pair cost, the two capacity sides at the unit axes are 8 and 4. In the forward probe test the cost is \(|q+p|+|-p|\ge(q+p)+(-p)=q\). Squaring preserves this inequality for \(q>0\). In reverse, the specified probe gives cost 1 instead of the required lower bound 2.
* In the census the marginal totals in the order PSD, strictly positive definite, mixing, coprime, split are **137, 120, 61, 578, 81**. For example, among the 16 strictly positive axis-coefficient pairs, the PSD constraint removes 16 of the \(16\cdot9\) choices, and strictness removes another 8. There are 9 additional PSD choices with a zero axis coefficient. The common value divisors are the common divisors of \(A,D,C\), by evaluation on the two axes and their sum. Among nonzero triples, the non-coprime ones are the 124 all-even triples and the 26 triples all divisible by 3, with no overlap. Strict positivity and mixing together leave 16 forms, coprimality leaves 11 of those, and splitting leaves just 1.

Here are replay files; I have not executed a checker in this response. The Lean block spells out standalone integer signatures; it does not depend on identifying a locally declared structure by name with one in an unimported module. The refutation uses only the specified duplicate law and a concrete count of distinct origins.

```rust
type Z = i64;

fn add(x: Z, y: Z) -> Z { x.checked_add(y).expect("add overflow") }
fn sub(x: Z, y: Z) -> Z { x.checked_sub(y).expect("sub overflow") }
fn mul(x: Z, y: Z) -> Z { x.checked_mul(y).expect("mul overflow") }
fn neg(x: Z) -> Z { x.checked_neg().expect("neg overflow") }
fn mag(x: Z) -> Z { x.checked_abs().expect("abs overflow") }
fn sq(x: Z) -> Z { mul(x, x) }

fn gcd(x: Z, y: Z) -> Z {
    let (mut a, mut b) = (mag(x), mag(y));
    while b != 0 {
        let r = a.checked_rem(b).expect("remainder refused");
        a = b;
        b = r;
    }
    a
}

fn form(a: Z, d: Z, c: Z, m: Z, n: Z) -> Z {
    add(add(mul(a, sq(m)), mul(d, mul(m, n))), mul(c, sq(n)))
}

fn flags(a: Z, d: Z, c: Z) -> [bool; 10] {
    let det4 = sub(mul(4, mul(a, c)), sq(d));
    let psd = a >= 0 && c >= 0 && det4 >= 0;
    let pd = a > 0 && det4 > 0;
    let mix = c == sub(a, d);
    let cop = gcd(gcd(a, c), d) == 1;
    let split = d == 0;
    assert_eq!(mix, form(a, d, c, 1, 1) == mul(2, form(a, d, c, 1, 0)));
    assert_eq!(cop, gcd(gcd(a, c), form(a, d, c, 1, 1)) == 1);
    [true, psd, pd, mix, cop, split, psd && mix, pd && mix,
     pd && mix && cop, pd && mix && cop && split]
}

fn census(r: Z) -> [Z; 10] {
    let mut out = [0; 10];
    for a in neg(r)..=r {
        for d in neg(r)..=r {
            for c in neg(r)..=r {
                for (v, flag) in out.iter_mut().zip(flags(a, d, c)) {
                    if flag { *v = add(*v, 1); }
                }
            }
        }
    }
    out
}

#[test]
fn census_exact() {
    assert_eq!(census(0), [1,1,0,1,0,1,1,0,0,0]);
    assert_eq!(census(4), [729,137,120,61,578,81,17,16,11,1]);
    assert_eq!(flags(1,-1,2),
               [true,true,true,true,true,false,true,true,true,false]);
    assert!(!flags(1,3,1)[1]);
    assert!(flags(1,2,1)[1]);
    assert!(!flags(1,2,1)[2]);
    assert!(!flags(2,0,2)[4]);
}

fn count(ids: &[Z]) -> Z {
    let seen: std::collections::BTreeSet<Z> = ids.iter().copied().collect();
    Z::try_from(seen.len()).expect("count overflow")
}
fn reports(m: Z, n: Z) -> Vec<Z> {
    (0..add(sq(m), sq(n))).rev().collect()
}

#[test]
fn count_and_mix() {
    assert_eq!(count(&[]), 0);
    assert_eq!(count(&[0,0]), 1);
    assert_eq!(reports(1,0), vec![0]);
    assert_eq!(reports(1,1), vec![1,0]);
    for m in -4..=4 {
        for n in -4..=4 {
            let ids = reports(m,n);
            let w = count(&ids);
            if let Some(&r) = ids.first() {
                let mut dup = vec![r];
                dup.extend_from_slice(&ids);
                assert_eq!(count(&dup), w);
            }
            assert_eq!(count(&reports(add(m,n),sub(m,n))), mul(2,w));
            let v = form(1,-1,2,m,n);
            assert_eq!(mul(4,v), add(sq(sub(mul(2,m),n)),mul(7,sq(n))));
            assert_eq!(form(1,-1,2,add(m,n),sub(m,n)),mul(2,v));
        }
    }
    assert_eq!(form(1,-1,2,1,1),2);
    assert_eq!(add(form(1,-1,2,1,0),form(1,-1,2,0,1)),3);
}

fn norm(x: Z, y: Z) -> Z { sq(add(mag(x),mag(y))) }

#[test]
fn pair_probes() {
    let lhs = add(norm(1,1),norm(1,-1));
    let rhs = mul(2,add(norm(1,0),norm(0,1)));
    assert_eq!((lhs,rhs),(8,4));
    let mut forward_fail = 0;
    let mut reverse_fail = 0;
    for q in 1..=4 {
        for p in -4..=4 {
            if norm(add(q,p),neg(p)) < mul(sq(q),norm(1,0)) {
                forward_fail = add(forward_fail,1);
            }
            if norm(add(q,p),neg(q)) < mul(sq(q),norm(1,-1)) {
                reverse_fail = add(reverse_fail,1);
            }
        }
    }
    assert_eq!((forward_fail,reverse_fail),(0,12));
    assert_eq!((norm(add(1,-1),neg(1)),mul(sq(1),norm(1,-1))),(1,4));
}
```

```lean
namespace QM1

abbrev P := Int × Int

def padd (x y : P) : P := (x.1 + y.1, x.2 + y.2)
def psub (x y : P) : P := (x.1 - y.1, x.2 - y.2)
def pneg (x : P) : P := (-x.1, -x.2)
def psmul (k : Int) (x : P) : P := (k*x.1, k*x.2)
def M (x : P) : P := (x.1 + x.2, x.1 - x.2)
def MixLaw (f : P → Int) (p k : Int) : Prop :=
  ∀ z, k * f (M z) = p * f z
def Keeps (f g : P × P → Int) (p k : Int) : Prop :=
  ∀ z : P × P, k * g (padd z.1 z.2, psub z.1 z.2) = p * f z
def Split (f : P → Int) : Prop :=
  ∀ m n, f (m,n) = f (m,0) + f (0,n)
def CoprimeCount (f : P → Int) : Prop :=
  ∀ d : Int, (∀ z, d ∣ f z) → d ∣ 1
def disjointSlots {α : Type} (o : α) (x y : α × α) : Prop :=
  (x.1 = o ∨ y.1 = o) ∧ (x.2 = o ∨ y.2 = o)
def SlotDisjointAdd (f : P → Int) : Prop :=
  ∀ x y, disjointSlots 0 x y → f (padd x y) = f x + f y

namespace UnitCalibration
def E (z : P) : Int := z.1*z.1 + z.2*z.2
end UnitCalibration

def qCoupled (z : P) : Int := z.1*z.1 - z.1*z.2 + 2*z.2*z.2
def rCoupled (z : P × P) : Int := qCoupled z.1 + qCoupled z.2

private theorem twice (x : Int) : 2*x = x+x := by omega

theorem four_mul_qCoupled_sq_sum (m n : Int) :
    4*qCoupled (m,n) = (2*m-n)*(2*m-n) + 7*(n*n) := by
  simp only [qCoupled, twice, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add]
  have h := Int.mul_comm n m
  omega

private theorem sqpos {a : Int} (h : a ≠ 0) : 0 < a*a := by
  by_cases hp : 0 < a
  · exact Int.mul_pos hp hp
  · have hn : 0 < -a := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_pos hn hn

private theorem sqnn (a : Int) : 0 ≤ a*a := by
  by_cases h : a = 0
  · subst a; decide
  · have hp := sqpos h
    omega

theorem qCoupled_nonneg (z : P) : 0 ≤ qCoupled z := by
  rcases z with ⟨m,n⟩
  have h := four_mul_qCoupled_sq_sum m n
  have ha := sqnn (2*m-n)
  have hb := sqnn n
  omega

theorem qCoupled_eq_zero_iff (z : P) : qCoupled z = 0 ↔ z = (0,0) := by
  rcases z with ⟨m,n⟩
  constructor
  · intro h
    have hz : n = 0 := by
      by_cases hn : n = 0
      · exact hn
      · have hp := sqpos hn
        have ha := sqnn (2*m-n)
        have he := four_mul_qCoupled_sq_sum m n
        omega
    subst n
    have hm : m*m = 0 := by simpa [qCoupled] using h
    by_cases hh : m = 0
    · subst m; rfl
    · have hp := sqpos hh
      omega
  · intro h
    rw [h]
    decide

theorem qCoupled_inner_mix : MixLaw qCoupled 2 1 := by
  intro ⟨m,n⟩
  simp only [qCoupled, M, Int.one_mul, twice, Int.mul_add, Int.add_mul,
    Int.mul_sub, Int.sub_mul]
  have h := Int.mul_comm n m
  omega

def outerAdd (x y : P × P) : P × P := (padd x.1 y.1, padd x.2 y.2)

private theorem paddL (x : P) : padd (0,0) x = x := by
  cases x; simp [padd]
private theorem paddR (x : P) : padd x (0,0) = x := by
  cases x; simp [padd]
private theorem qc0 : qCoupled (0,0) = 0 := by decide

theorem rCoupled_outer_disjoint_add (x y : P × P)
    (h : disjointSlots ((0,0) : P) x y) :
    rCoupled (outerAdd x y) = rCoupled x + rCoupled y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change (a = (0,0) ∨ c = (0,0)) ∧ (b = (0,0) ∨ d = (0,0)) at h
  rcases h with ⟨h₁,h₂⟩
  change qCoupled (padd a c) + qCoupled (padd b d) =
    (qCoupled a + qCoupled b) + (qCoupled c + qCoupled d)
  rcases h₁ with ha|ha <;> rcases h₂ with hb|hb <;>
    simp only [ha, hb, paddL, paddR, qc0, Int.add_zero, Int.zero_add] <;> omega

theorem rCoupled_outer_swap (a b : P) : rCoupled (b,a) = rCoupled (a,b) :=
  Int.add_comm _ _

theorem rCoupled_outer_mix : Keeps rCoupled rCoupled 2 1 := by
  intro ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [rCoupled, qCoupled, padd, psub, twice, Int.one_mul,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  omega

theorem qCoupled_unit_atom : qCoupled (1,0) = 1 := by decide

theorem qCoupled_coprimeCount : CoprimeCount qCoupled := by
  intro d h
  rw [← qCoupled_unit_atom]
  exact h (1,0)

theorem not_split_qCoupled : ¬ Split qCoupled := by
  intro h
  have hh := h 1 1
  change (2 : Int) = 3 at hh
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
    have hz := h (0,0) (0,0) (by decide)
    change f (0,0) = f (0,0) + f (0,0) at hz
    constructor
    · omega
    · intro m n
      simpa [padd] using
        h (m,0) (0,n) (by simp [disjointSlots])
  · rintro ⟨hz,hs⟩ ⟨a,b⟩ ⟨c,d⟩ hh
    change (a = 0 ∨ c = 0) ∧ (b = 0 ∨ d = 0) at hh
    rcases hh with ⟨h₁,h₂⟩
    change f (a+c,b+d) = f (a,b) + f (c,d)
    rw [hs (a+c) (b+d), hs a b, hs c d]
    rcases h₁ with ha|ha <;> rcases h₂ with hb|hb <;>
      simp only [ha, hb, hz, Int.zero_add, Int.add_zero] <;> omega

-- Concrete reports: lineage, probe, origin. Extra report tags are unnecessary.
abbrev Report := Nat × Nat × Nat

def origins (s p : Nat) : List Report → List Nat
  | [] => []
  | r :: rs =>
    if r.1 = s ∧ r.2.1 = p then r.2.2 :: origins s p rs else origins s p rs

def countIds : List Nat → Nat
  | [] => 0
  | i :: t => if i ∈ t then countIds t else (countIds t).succ

def witnessCount (s p : Nat) (rs : List Report) : Nat :=
  countIds (origins s p rs)

private theorem countDup (i : Nat) (t : List Nat) :
    countIds (i :: i :: t) = countIds (i :: t) := by
  simp [countIds]

theorem witnessCount_dup (s p : Nat) (r : Report) (rs : List Report) :
    witnessCount s p (r :: r :: rs) = witnessCount s p (r :: rs) := by
  by_cases h : r.1 = s ∧ r.2.1 = p <;>
    simp [witnessCount, origins, h, countDup]

def issued (s p : Nat) : Nat → List Report
  | 0 => []
  | n+1 => (s,p,n) :: issued s p n

private def marks : Nat → List Nat
  | 0 => []
  | n+1 => n :: marks n

private theorem issuedIds (s p n : Nat) : origins s p (issued s p n) = marks n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [issued, origins, marks, ih]

private theorem markLt (k n : Nat) (h : k ∈ marks n) : k < n := by
  induction n with
  | zero => simp [marks] at h
  | succ n ih =>
    change k ∈ n :: marks n at h
    rcases List.mem_cons.mp h with e|t
    · omega
    · have hh := ih t
      omega

private theorem marksCount (n : Nat) : countIds (marks n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n ∉ marks n := fun t => (Nat.lt_irrefl n) (markLt n n t)
    simp [marks, countIds, hn, ih]

def readOnce (z : P) : Int :=
  Int.ofNat (witnessCount 0 0 (issued 0 0 (UnitCalibration.E z).toNat))

theorem readOnce_spec (z : P) : readOnce z = UnitCalibration.E z := by
  unfold readOnce witnessCount
  rw [issuedIds, marksCount]
  have h : 0 ≤ UnitCalibration.E z := Int.add_nonneg (sqnn z.1) (sqnn z.2)
  omega

theorem countOnce_counterexample :
    (∀ s p r rs, witnessCount s p (r :: r :: rs) = witnessCount s p (r :: rs)) ∧
    readOnce (1,0) = 1 ∧ MixLaw readOnce 2 1 := by
  refine ⟨witnessCount_dup, ?_, ?_⟩
  · rw [readOnce_spec]
    decide
  · intro ⟨a,b⟩
    simp only [readOnce_spec, UnitCalibration.E, M, Int.one_mul, twice,
      Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    omega

namespace TwoMoves

structure Comparison where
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
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ k l x, smul (k*l) x = smul k (smul l x)
  add_smul : ∀ k l x, smul (k+l) x = add (smul k x) (smul l x)
  smul_add : ∀ k x y, smul k (add x y) = add (smul k x) (smul k y)
  cost_zero : cost zero = 0
  cost_nonneg : ∀ x, 0 ≤ cost x
  cost_neg : ∀ x, cost (neg x) = cost x
  cost_double : ∀ x, cost (add x x) = 2*cost x

namespace Comparison

def N (S : Comparison) (x : S.Carrier) : Int := S.cost x * S.cost x
def CapacityConservation (S : Comparison) : Prop :=
  ∀ u v, S.N (S.add u v) + S.N (S.add u (S.neg v)) = 2*(S.N u + S.N v)
def ProbeIndependent (S : Comparison) (u v : S.Carrier) : Prop :=
  ∀ p q : Int, 0 < q → q*q*S.N u ≤ S.N (S.add (S.smul q u) (S.smul p v))
def Reciprocity (S : Comparison) : Prop :=
  ∀ u v, S.ProbeIndependent u v → S.ProbeIndependent v u

end Comparison
end TwoMoves

def mag (a : Int) : Int := Int.ofNat a.natAbs
def cost (x : P) : Int := mag x.1 + mag x.2

private theorem magIf (a : Int) : mag a = if 0 ≤ a then a else -a := by
  cases a with
  | ofNat n =>
    rw [if_pos (by omega)]
    rfl
  | negSucc n =>
    rw [if_neg (by omega)]
    rfl

private theorem leMag (a : Int) : a ≤ mag a := by
  rw [magIf]
  split <;> omega

private theorem magNeg (a : Int) : mag (-a) = mag a := by
  simp only [magIf]
  split <;> (try split) <;> omega

private theorem magDbl (a : Int) : mag (a+a) = mag a + mag a := by
  simp only [magIf]
  split <;> (try split) <;> omega

def l1PairComparison : TwoMoves.Comparison where
  Carrier := P
  zero := (0,0)
  add := padd
  neg := pneg
  smul := psmul
  cost := cost
  add_assoc := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    simp [padd, Int.add_assoc]
  add_comm := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [padd, Int.add_comm]
  zero_add := paddL
  neg_add := by rintro ⟨a,b⟩; simp [padd, pneg]
  one_smul := by rintro ⟨a,b⟩; simp [psmul]
  mul_smul := by rintro k l ⟨a,b⟩; simp [psmul, Int.mul_assoc]
  add_smul := by rintro k l ⟨a,b⟩; simp [padd, psmul, Int.add_mul]
  smul_add := by rintro k ⟨a,b⟩ ⟨c,d⟩; simp [padd, psmul, Int.mul_add]
  cost_zero := by decide
  cost_nonneg := by
    intro x
    change 0 ≤ Int.ofNat x.1.natAbs + Int.ofNat x.2.natAbs
    omega
  cost_neg := by rintro ⟨a,b⟩; simp [cost, pneg, magNeg]
  cost_double := by
    rintro ⟨a,b⟩
    change mag (a+a) + mag (b+b) = 2*(mag a + mag b)
    rw [magDbl, magDbl]
    omega

theorem not_l1Pair_capacityConservation :
    ¬ l1PairComparison.CapacityConservation := by
  intro h
  have hh := h (1,0) (0,1)
  change (8 : Int) = 4 at hh
  omega

theorem l1Pair_forward : l1PairComparison.ProbeIndependent (1,0) (1,-1) := by
  intro p q hq
  have ha := leMag (q+p)
  have hb := leMag (-p)
  let t := mag (q+p) + mag (-p)
  have ht : q ≤ t := by dsimp [t]; omega
  have h₁ := Int.mul_le_mul_of_nonneg_left ht (show 0 ≤ q by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ t by omega)
  have hv : padd (psmul q (1,0)) (psmul p (1,-1)) = (q+p,-p) := by
    simp [padd, psmul, Int.mul_neg]
  change q*q*(cost (1,0)*cost (1,0)) ≤
    cost (padd (psmul q (1,0)) (psmul p (1,-1))) *
    cost (padd (psmul q (1,0)) (psmul p (1,-1)))
  rw [hv, show cost (1,0)*cost (1,0) = 1 from by decide, Int.mul_one]
  exact Int.le_trans h₁ h₂

theorem not_l1Pair_reciprocity : ¬ l1PairComparison.Reciprocity := by
  intro h
  have hh := h (1,0) (1,-1) l1Pair_forward (-1) 1 (by decide)
  change (4 : Int) ≤ 1 at hh
  omega

end QM1
```

**Terms.** The coupled form separates `inner_separability_terms` from unit calibration and the mixing equations. The pair cost separates `capacity_conservation_terms` and `reciprocity_terms` from the base cost rules; it does not separate reciprocity from capacity conservation *assuming* the latter. The disputed observation inference would need a term relating \(L(Mz)\) to \(L(z)\) at the level of origins. Duplicate idempotence of a list readout supplies no such term.

**statement500:** Counting distinct origins is unchanged by repeating a report. Assigning \(m^2+n^2\) distinct origins to \((m,n)\) gives a positive count at \((1,0)\) and exact doubling under \(M\). Thus the claimed count-once obstruction is false. The coupled form fails splitting, and the pair L1 cost fails capacity conservation and reciprocity.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "QM1 as a conjunction; part 2's implication from report-duplication invariance to failure of inner mixing on integer pairs",
  "counterexample": "Fix one lineage and probe. At (m,n) issue one report for each origin i with 0 <= i < m*m+n*n. Count distinct matching origins. Repeating any report does not alter the count, yet the count is 1 at (1,0) and obeys MixLaw at every state.",
  "lean_theorems": [
    "QM1.four_mul_qCoupled_sq_sum",
    "QM1.qCoupled_nonneg",
    "QM1.qCoupled_eq_zero_iff",
    "QM1.qCoupled_inner_mix",
    "QM1.rCoupled_outer_disjoint_add",
    "QM1.rCoupled_outer_swap",
    "QM1.rCoupled_outer_mix",
    "QM1.qCoupled_unit_atom",
    "QM1.qCoupled_coprimeCount",
    "QM1.not_split_qCoupled",
    "QM1.qCoupled_not_isotropic_square",
    "QM1.slotDisjointAdd_iff",
    "QM1.witnessCount_dup",
    "QM1.readOnce_spec",
    "QM1.countOnce_counterexample",
    "QM1.l1PairComparison",
    "QM1.not_l1Pair_capacityConservation",
    "QM1.l1Pair_forward",
    "QM1.not_l1Pair_reciprocity"
  ],
  "terms": [
    "Integer states with M(m,n)=(m+n,m-n)",
    "Count once per distinct matching origin",
    "No hypothesis constrains the origins issued at Mz to be repeats of those issued at z",
    "inner_separability_terms",
    "capacity_conservation_terms",
    "reciprocity_terms"
  ],
  "blockers": [],
  "statement500": "Counting distinct origins is unchanged by repeating a report. Assigning m²+n² distinct origins to (m,n) gives a positive count at (1,0) and exact doubling under M. Thus the claimed count-once obstruction is false. The coupled form fails splitting, and the pair L1 cost fails capacity conservation and reciprocity."
}
```