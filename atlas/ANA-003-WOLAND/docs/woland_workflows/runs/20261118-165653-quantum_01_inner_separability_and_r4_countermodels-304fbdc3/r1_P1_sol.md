**Proposed verdict: REFUTED for the observation-identity implication in `claim_v1`.** The integer countermodels for the three named terms work in the stated algebraic presentations. But duplicate-idempotence of a witness list does not, by itself, imply failure of `MixLaw`. In fact, the proposed \(q_{\rm Coupled}\) can itself be realized as a duplicate-idempotent count-once readout.

### Exact statement and direct proof

I take the frozen claim to be the conjunction of the integer identities and countermodels in QM1, the implication from invariance under \(r::r::rs\mapsto r::rs\) to failure of `MixLaw _ 2 1` on nonzero states, and the census on \(\{-4,\ldots,4\}^3\). The list operation in that implication is the one given in v1; I do not identify it with a carrier operation without an additional term.

- **Coupled form.** Expanding \(4q(m,n)\) gives \((2m-n)^2+7n^2\). Both summands are nonnegative, and their sum vanishes only when \(n=m=0\). For \(M(m,n)=(m+n,m-n)\), expansion gives \(q(Mz)=2q(z)\). For the outer mixing, the square terms obey the sum-and-difference identity and the mixed term obeys
  \[
  (m+u)(n+v)+(m-u)(n-v)=2(mn+uv).
  \]
  Thus the two-sector sum is outer-kept; its swap and disjoint additivity follow from its definition and \(q(0)=0\). The value \(q(1,0)=1\) rules out any nonunit common divisor. At \((1,1)\), the value is \(2\) instead of the split value \(3\); at the two axis units the values are \(1\) and \(2\), ruling out a common square weight.
- **Observation identity.** Counting distinct selected origins is duplicate-idempotent. For each \(z\), supply a list of \(q(z)\) distinct origins, with all of them selected. The count is exactly \(q(z)\). Duplicating any list entry leaves the count unchanged, yet the resulting readout satisfies `MixLaw` everywhere and is positive away from zero. This counterexample does not require identifying the local counting implementation with the repository implementation: it uses the same count-once property that the universal implication takes as its premise. The missing term is an algebraic compatibility condition. If doubling the carrier state preserves its readout, then two applications of the mixing law, using \(M^2z=2z\), give \(f(2z)=4f(z)=f(z)\), hence \(f(z)=0\). At a nonzero readout, **at least one** of the mixing equations at \(z\) and \(Mz\) must then fail. Separately, slot-disjoint additivity applied to two zero vectors gives normalization, and applied to \((m,0),(0,n)\) gives `Split`. Conversely, under normalization and `Split`, each coordinate contributes additively whenever one input in that coordinate is zero.
- **TwoMoves.** For \(u=(1,0)\) and \(w=(0,1)\), the capacity equation compares \(8\) with \(4\). For \(v=(1,-1)\), the cost of \(qu+pv=(q+p,-p)\) is at least \((q+p)+(-p)=q\). Squaring preserves this inequality for \(q>0\), so \(u\) is probe-independent of \(v\). In reverse, \(q=1,p=-1\) gives \(N(v-u)=1<4=N(v)\).

For the census, PSD is equivalent to \(A,C\ge0\) and \(D^2\le 4AC\). Sufficiency when \(A>0\) follows by completing the square after multiplication by \(4A\); necessity of the discriminant bound follows by testing \((-D,2A)\). When \(A=0\), a nonzero \(D\) makes the form negative at some \((m,1)\). Strict positive definiteness requires \(A,C>0\) and strict discriminant inequality. Coprimeness is exactly \(\gcd(A,D,C)=1\), since \(A,C,A+D+C\) are values at \((1,0),(0,1),(1,1)\). The census has **137 PSD, 120 strictly positive definite, 61 mixing-kept, 578 coprime, and 81 split** forms. Of the **11** strictly positive definite, mixing-kept, coprime forms, exactly **one** is split.

The two files below are supplied for replay, not reported as executed. The Lean file uses local names and explicit definitions for the standalone propositions and the 18-field signature; it does not certify correspondence to repository declarations.

```rust
fn add(x: i64, y: i64) -> i64 { x.checked_add(y).expect("add overflow") }
fn sub(x: i64, y: i64) -> i64 { x.checked_sub(y).expect("sub overflow") }
fn mul(x: i64, y: i64) -> i64 { x.checked_mul(y).expect("mul overflow") }
fn neg(x: i64) -> i64 { x.checked_neg().expect("neg overflow") }
fn abs(x: i64) -> i64 { x.checked_abs().expect("abs overflow") }
fn sq(x: i64) -> i64 { mul(x, x) }

fn gcd(x: i64, y: i64) -> i64 {
    let (mut a, mut b) = (abs(x), abs(y));
    while b != 0 {
        let r = a.checked_rem(b).expect("remainder refused");
        a = b;
        b = r;
    }
    a
}

fn form(a: i64, d: i64, c: i64, m: i64, n: i64) -> i64 {
    add(add(mul(a, sq(m)), mul(d, mul(m, n))), mul(c, sq(n)))
}

#[test]
fn checked_census() {
    // Total, PSD, PD, keeps, coprime, split, PSD keeps, PD keeps,
    // PSD coprime, PD coprime, keeps coprime, PD keeps coprime,
    // PD keeps coprime nonsplit, keeps coprime split, PD keeps coprime split.
    let mut counts = [0_i64; 15];
    for a in neg(4)..=4 {
        for d in neg(4)..=4 {
            for c in neg(4)..=4 {
                let disc = sub(mul(4, mul(a, c)), sq(d));
                let psd = a >= 0 && c >= 0 && disc >= 0;
                let pd = a > 0 && c > 0 && disc > 0;
                let keep = c == sub(a, d);
                let coprime = gcd(gcd(a, c), d) == 1;
                let split = d == 0;
                let flags = [
                    true, psd, pd, keep, coprime, split, psd && keep,
                    pd && keep, psd && coprime, pd && coprime,
                    keep && coprime, pd && keep && coprime,
                    pd && keep && coprime && !split,
                    keep && coprime && split,
                    pd && keep && coprime && split,
                ];
                for (count, yes) in counts.iter_mut().zip(flags) {
                    if yes { *count = add(*count, 1); }
                }
                let mut grid_keep = true;
                for m in neg(2)..=2 {
                    for n in neg(2)..=2 {
                        let value = form(a, d, c, m, n);
                        if psd { assert!(value >= 0); }
                        if pd && (m, n) != (0, 0) { assert!(value > 0); }
                        grid_keep &= form(a, d, c, add(m, n), sub(m, n))
                            == mul(2, value);
                    }
                }
                assert_eq!(grid_keep, keep);
            }
        }
    }
    assert_eq!(
        counts,
        [729, 137, 120, 61, 578, 81, 17, 16, 109, 99, 36, 11, 10, 2, 1]
    );
    assert_eq!(sub(mul(4, mul(1, 2)), sq(neg(1))), 7);
    assert_eq!(sub(1, neg(1)), 2);
    assert_eq!(gcd(gcd(1, neg(1)), 2), 1);
    assert_eq!(form(1, neg(1), 2, 1, 1), 2);
    assert_eq!(add(form(1, neg(1), 2, 1, 0), form(1, neg(1), 2, 0, 1)), 3);
    assert!(sub(mul(4, mul(1, 1)), sq(3)) < 0);
    assert_eq!(sub(mul(4, mul(1, 1)), sq(2)), 0);
    assert_eq!(gcd(gcd(2, 0), 2), 2);
}

fn count_once(origins: &[i64]) -> i64 {
    let mut seen = Vec::new();
    for &origin in origins {
        if !seen.contains(&origin) { seen.push(origin); }
    }
    i64::try_from(seen.len()).expect("count does not fit i64")
}

#[test]
fn checked_duplicate_identity_does_not_break_mix() {
    let axis: Vec<i64> = (0..form(1, neg(1), 2, 1, 0)).collect();
    let mixed: Vec<i64> = (0..form(1, neg(1), 2, 1, 1)).collect();
    assert_eq!(count_once(&axis), 1);
    assert_eq!(count_once(&mixed), 2);
    assert_eq!(count_once(&[0, 0]), count_once(&axis));
    assert_eq!(count_once(&[0, 0, 1]), count_once(&mixed));
    assert_eq!(count_once(&mixed), mul(2, count_once(&axis)));
}

type Pair = (i64, i64);
fn pair_add(u: Pair, v: Pair) -> Pair { (add(u.0, v.0), add(u.1, v.1)) }
fn pair_neg(u: Pair) -> Pair { (neg(u.0), neg(u.1)) }
fn smul(k: i64, u: Pair) -> Pair { (mul(k, u.0), mul(k, u.1)) }
fn norm(u: Pair) -> i64 { sq(add(abs(u.0), abs(u.1))) }
fn probe(u: Pair, v: Pair, p: i64, q: i64) -> (i64, i64) {
    (norm(pair_add(smul(q, u), smul(p, v))), mul(sq(q), norm(u)))
}

#[test]
fn checked_l1_comparison() {
    let u = (1, 0);
    let w = (0, 1);
    let v = (1, neg(1));
    assert_eq!(add(norm(pair_add(u, w)), norm(pair_add(u, pair_neg(w)))), 8);
    assert_eq!(mul(2, add(norm(u), norm(w))), 4);
    let mut reverse_failures = 0;
    for q in 1..=8 {
        for p in neg(8)..=8 {
            let (lhs, rhs) = probe(u, v, p, q);
            assert!(lhs >= rhs);
            let (lhs, rhs) = probe(v, u, p, q);
            if lhs < rhs { reverse_failures = add(reverse_failures, 1); }
        }
    }
    assert_eq!(reverse_failures, 36);
    assert_eq!(probe(v, u, neg(1), 1), (1, 4));
}
```

The reverse grid has 36 failures: for each \(q=1,\ldots,8\), the reverse inequality fails exactly for \(-q\le p<0\) in the tested range.

```lean
namespace DER14600

abbrev P := Int × Int

def pzero : P := (0, 0)
def padd (x y : P) : P := (x.1 + y.1, x.2 + y.2)
def psub (x y : P) : P := (x.1 - y.1, x.2 - y.2)
def pneg (x : P) : P := (-x.1, -x.2)
def psmul (k : Int) (x : P) : P := (k * x.1, k * x.2)

def inner (z : P) : P := (z.1 + z.2, z.1 - z.2)
def MixLaw (f : P → Int) (p k : Int) : Prop :=
  ∀ z, p * f z = k * f (inner z)

def Keeps (r t : P × P → Int) (p k : Int) : Prop :=
  ∀ a b, p * r (a, b) = k * t (padd a b, psub a b)

def Split (q : P → Int) : Prop :=
  ∀ z, q z = q (z.1, 0) + q (0, z.2)

def SlotDisjointAdd (q : P → Int) : Prop :=
  ∀ x y : P, ((x.1 = 0 ∨ y.1 = 0) ∧ (x.2 = 0 ∨ y.2 = 0)) →
    q (padd x y) = q x + q y

def CoprimeCount (q : P → Int) : Prop :=
  ∀ d : Int, (∀ z, d ∣ q z) → d ∣ (1 : Int)

namespace UnitCalibration
def E (z : P) : Int := z.1 * z.1 + z.2 * z.2
end UnitCalibration

def qCoupled (z : P) : Int :=
  z.1 * z.1 - z.1 * z.2 + 2 * (z.2 * z.2)

def rCoupled (z : P × P) : Int := qCoupled z.1 + qCoupled z.2

private theorem sq_add (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm b a]
  omega

private theorem sq_sub (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm b a]
  omega

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have ha : 0 ≤ -a := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using
      Int.mul_nonneg ha ha

private theorem sq_eq_zero (a : Int) (h : a * a = 0) : a = 0 := by
  by_cases ha : a = 0
  · exact ha
  · by_cases hp : 0 < a
    · have hh := Int.mul_pos hp hp
      omega
    · have hn : 0 < -a := by omega
      have hh : 0 < a * a := by
        simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using
          Int.mul_pos hn hn
      omega

theorem four_mul_qCoupled_sq_sum (m n : Int) :
    4 * qCoupled (m, n) = (2 * m - n) * (2 * m - n) + 7 * (n * n) := by
  rw [sq_sub]
  have h : (2 * m) * (2 * m) = 4 * (m * m) := by
    calc
      (2 * m) * (2 * m) = (2 * 2) * (m * m) := by ac_rfl
      _ = 4 * (m * m) := rfl
  rw [h, Int.mul_assoc 2 m n]
  simp only [qCoupled]
  omega

theorem qCoupled_nonneg (z : P) : 0 ≤ qCoupled z := by
  rcases z with ⟨m, n⟩
  have h := four_mul_qCoupled_sq_sum m n
  have h₁ := sq_nonneg (2 * m - n)
  have h₂ := sq_nonneg n
  omega

theorem qCoupled_eq_zero_iff (z : P) : qCoupled z = 0 ↔ z = (0, 0) := by
  constructor
  · rcases z with ⟨m, n⟩
    intro hz
    have h := four_mul_qCoupled_sq_sum m n
    have h₁ := sq_nonneg (2 * m - n)
    have h₂ := sq_nonneg n
    have hn : n = 0 := sq_eq_zero n (by omega)
    have hl : 2 * m - n = 0 := sq_eq_zero (2 * m - n) (by omega)
    have hm : m = 0 := by omega
    simp [hm, hn]
  · intro hz
    cases hz
    rfl

theorem qCoupled_inner_mix : MixLaw qCoupled 2 1 := by
  rintro ⟨m, n⟩
  have h : (m + n) * (m - n) = m * m - n * n := by
    simp only [Int.add_mul, Int.mul_sub, Int.mul_comm n m]
    omega
  simp only [qCoupled, inner, Int.one_mul]
  rw [sq_add, sq_sub, h]
  omega

theorem rCoupled_outer_disjoint_add (a b c d : P)
    (h₁ : a = pzero ∨ c = pzero) (h₂ : b = pzero ∨ d = pzero) :
    rCoupled (padd a c, padd b d) = rCoupled (a, b) + rCoupled (c, d) := by
  rcases h₁ with h | h <;> rcases h₂ with k | k <;>
    simp [h, k, pzero, padd, rCoupled, qCoupled, Int.add_comm]

theorem rCoupled_outer_swap (a b : P) : rCoupled (a, b) = rCoupled (b, a) :=
  Int.add_comm _ _

private theorem sq_pair (a b : Int) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
  rw [sq_add, sq_sub]
  omega

private theorem cross_pair (m n u v : Int) :
    (m + u) * (n + v) + (m - u) * (n - v) = 2 * (m * n + u * v) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  omega

theorem rCoupled_outer_mix : Keeps rCoupled rCoupled 2 1 := by
  intro a b
  have h₁ := sq_pair a.1 b.1
  have h₂ := cross_pair a.1 a.2 b.1 b.2
  have h₃ := sq_pair a.2 b.2
  simp only [rCoupled, qCoupled, padd, psub, Int.one_mul]
  omega

theorem qCoupled_unit_atom : qCoupled (1, 0) = 1 := rfl

theorem qCoupled_coprimeCount : CoprimeCount qCoupled := by
  intro d h
  simpa only [qCoupled_unit_atom] using h (1, 0)

theorem not_split_qCoupled : ¬ Split qCoupled := by
  intro h
  have hh := h (1, 1)
  change (2 : Int) = 3 at hh
  omega

theorem qCoupled_not_isotropic_square :
    ¬ ∃ w : Int, ∀ z, qCoupled z = w * UnitCalibration.E z := by
  rintro ⟨w, h⟩
  have h₁ := h (1, 0)
  have h₂ := h (0, 1)
  change (1 : Int) = w * 1 at h₁
  change (2 : Int) = w * 1 at h₂
  omega

theorem slotDisjointAdd_iff (q : P → Int) :
    SlotDisjointAdd q ↔ q (0, 0) = 0 ∧ Split q := by
  constructor
  · intro h
    have hz := h (0, 0) (0, 0) ⟨Or.inl rfl, Or.inl rfl⟩
    change q (0, 0) = q (0, 0) + q (0, 0) at hz
    refine ⟨by omega, ?_⟩
    rintro ⟨m, n⟩
    simpa only [padd, Int.add_zero, Int.zero_add] using
      h (m, 0) (0, n) ⟨Or.inr rfl, Or.inl rfl⟩
  · rintro ⟨hz, hs⟩
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨h₁, h₂⟩
    have ha : q (a + c, 0) = q (a, 0) + q (c, 0) := by
      rcases h₁ with e | e <;> simp [e, hz]
    have hb : q (0, b + d) = q (0, b) + q (0, d) := by
      rcases h₂ with e | e <;> simp [e, hz]
    change q (a + c, b + d) = q (a, b) + q (c, d)
    rw [hs (a + c, b + d)]
    change q (a + c, 0) + q (0, b + d) = q (a, b) + q (c, d)
    rw [ha, hb, hs (a, b), hs (c, d)]
    change q (a, 0) + q (c, 0) + (q (0, b) + q (0, d)) =
      q (a, 0) + q (0, b) + (q (c, 0) + q (0, d))
    ac_rfl

private def selected {S T R : Type} (select : S → T → R → Option Nat)
    (s : S) (p : T) : List R → List Nat
  | [] => []
  | r :: rs =>
    match select s p r with
    | none => selected select s p rs
    | some k => k :: selected select s p rs

private def seen (k : Nat) : List Nat → Bool
  | [] => false
  | j :: js => (k == j) || seen k js

private def countOnce : List Nat → Nat
  | [] => 0
  | k :: ks => if seen k ks then countOnce ks else Nat.succ (countOnce ks)

def witnessCount {S T R : Type} (select : S → T → R → Option Nat)
    (s : S) (p : T) (rs : List R) : Nat :=
  countOnce (selected select s p rs)

theorem witnessCount_duplicate {S T R : Type}
    (select : S → T → R → Option Nat) (s : S) (p : T) (r : R) (rs : List R) :
    witnessCount select s p (r :: r :: rs) = witnessCount select s p (r :: rs) := by
  cases h : select s p r with
  | none => simp [witnessCount, selected, h]
  | some k => simp [witnessCount, selected, h, countOnce, seen]

def allOrigins (_ _ : Unit) (k : Nat) : Option Nat := some k

private def origins : Nat → List Nat
  | 0 => []
  | n + 1 => n :: origins n

private theorem selected_origins (n : Nat) :
    selected allOrigins () () (origins n) = origins n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [origins, selected, allOrigins, ih]

private theorem seen_origins (k n : Nat) : n ≤ k → seen k (origins n) = false := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have hne : k ≠ n := by omega
    have hn : n ≤ k := by omega
    simp [origins, seen, hne, ih hn]

private theorem count_origins (n : Nat) : countOnce (origins n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [origins, countOnce, seen_origins n n (Nat.le_refl n), ih]

def encodeOrigins (z : P) : List Nat := origins (qCoupled z).toNat

def countRead (z : P) : Int := Int.ofNat (witnessCount allOrigins () () (encodeOrigins z))

theorem countRead_eq (z : P) : countRead z = qCoupled z := by
  unfold countRead witnessCount encodeOrigins
  rw [selected_origins, count_origins]
  have h := qCoupled_nonneg z
  omega

theorem observation_counterexample :
    ∃ encode : P → List Nat,
      (∀ k rs, witnessCount allOrigins () () (k :: k :: rs) =
        witnessCount allOrigins () () (k :: rs)) ∧
      MixLaw (fun z => Int.ofNat (witnessCount allOrigins () () (encode z))) 2 1 ∧
      (∀ z : P, z ≠ (0, 0) →
        0 < Int.ofNat (witnessCount allOrigins () () (encode z))) := by
  refine ⟨encodeOrigins, witnessCount_duplicate allOrigins () (), ?_, ?_⟩
  · change MixLaw countRead 2 1
    intro z
    change 2 * countRead z = 1 * countRead (inner z)
    simpa only [countRead_eq] using qCoupled_inner_mix z
  · intro z hz
    change 0 < countRead z
    rw [countRead_eq]
    have hn := qCoupled_nonneg z
    have hne : qCoupled z ≠ 0 := fun h => hz ((qCoupled_eq_zero_iff z).mp h)
    omega

theorem mix_incompatible_with_carrier_duplication (q : P → Int) (z : P)
    (hdup : q (psmul 2 z) = q z) (hnz : q z ≠ 0) :
    ¬ (2 * q z = q (inner z) ∧ 2 * q (inner z) = q (inner (inner z))) := by
  have hm : inner (inner z) = psmul 2 z := by
    apply Prod.ext <;> simp only [inner, psmul] <;> omega
  rintro ⟨h₁, h₂⟩
  rw [hm, hdup] at h₂
  omega

namespace TwoMoves

structure Comparison where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Int → Carrier → Carrier
  cost : Carrier → Int
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add : ∀ a, add (neg a) a = zero
  zero_smul : ∀ a, smul 0 a = zero
  one_smul : ∀ a, smul 1 a = a
  add_smul : ∀ k l a, smul (k + l) a = add (smul k a) (smul l a)
  smul_add : ∀ k a b, smul k (add a b) = add (smul k a) (smul k b)
  mul_smul : ∀ k l a, smul (k * l) a = smul k (smul l a)
  cost_nonneg : ∀ a, 0 ≤ cost a
  cost_neg : ∀ a, cost (neg a) = cost a
  cost_double : ∀ a, cost (add a a) = 2 * cost a

def Comparison.N (C : Comparison) (u : C.Carrier) : Int := C.cost u * C.cost u

def Comparison.CapacityConservation (C : Comparison) : Prop :=
  ∀ u v : C.Carrier,
    C.N (C.add u v) + C.N (C.add u (C.neg v)) = 2 * (C.N u + C.N v)

def Comparison.ProbeIndependent (C : Comparison) (u v : C.Carrier) : Prop :=
  ∀ p q : Int, 0 < q →
    q * q * C.N u ≤ C.N (C.add (C.smul q u) (C.smul p v))

def Comparison.Reciprocity (C : Comparison) : Prop :=
  ∀ u v : C.Carrier, C.ProbeIndependent u v → C.ProbeIndependent v u

end TwoMoves

def absInt (a : Int) : Int := Int.ofNat a.natAbs
def pairCost (a : P) : Int := absInt a.1 + absInt a.2
def pairN (a : P) : Int := pairCost a * pairCost a

private theorem abs_cases (a : Int) :
    (0 ≤ a ∧ absInt a = a) ∨ (a ≤ 0 ∧ absInt a = -a) := by
  cases a with
  | ofNat n => exact Or.inl ⟨by omega, rfl⟩
  | negSucc n => exact Or.inr ⟨by omega, rfl⟩

private theorem abs_lower (a : Int) : a ≤ absInt a := by
  rcases abs_cases a with ⟨h, e⟩ | ⟨h, e⟩ <;> omega

private theorem abs_nonneg (a : Int) : 0 ≤ absInt a := by
  rcases abs_cases a with ⟨h, e⟩ | ⟨h, e⟩ <;> omega

private theorem abs_neg (a : Int) : absInt (-a) = absInt a := by
  rcases abs_cases a with ⟨h, e⟩ | ⟨h, e⟩ <;>
    rcases abs_cases (-a) with ⟨k, f⟩ | ⟨k, f⟩ <;> omega

private theorem abs_double (a : Int) : absInt (a + a) = 2 * absInt a := by
  rcases abs_cases a with ⟨h, e⟩ | ⟨h, e⟩ <;>
    rcases abs_cases (a + a) with ⟨k, f⟩ | ⟨k, f⟩ <;> omega

def l1PairComparison : TwoMoves.Comparison where
  Carrier := P
  zero := pzero
  add := padd
  neg := pneg
  smul := psmul
  cost := pairCost
  add_assoc := by
    intro a b c
    apply Prod.ext <;> simp [padd, Int.add_assoc]
  add_comm := by
    intro a b
    apply Prod.ext <;> simp [padd, Int.add_comm]
  zero_add := by
    intro a
    apply Prod.ext <;> simp [padd, pzero]
  neg_add := by
    intro a
    apply Prod.ext <;> simp only [padd, pneg, pzero] <;> omega
  zero_smul := by
    intro a
    apply Prod.ext <;> simp [psmul, pzero]
  one_smul := by
    intro a
    apply Prod.ext <;> simp [psmul]
  add_smul := by
    intro k l a
    apply Prod.ext <;> simp [psmul, padd, Int.add_mul]
  smul_add := by
    intro k a b
    apply Prod.ext <;> simp [psmul, padd, Int.mul_add]
  mul_smul := by
    intro k l a
    apply Prod.ext <;> simp [psmul, Int.mul_assoc]
  cost_nonneg := by
    intro a
    have h₁ := abs_nonneg a.1
    have h₂ := abs_nonneg a.2
    change 0 ≤ absInt a.1 + absInt a.2
    omega
  cost_neg := by
    intro a
    simp only [pairCost, pneg, abs_neg]
  cost_double := by
    intro a
    simp only [pairCost, padd, abs_double]
    omega

theorem not_l1Pair_capacityConservation : ¬ l1PairComparison.CapacityConservation := by
  intro h
  have e := h (1, 0) (0, 1)
  change (8 : Int) = 4 at e
  omega

theorem l1Pair_forward :
    l1PairComparison.ProbeIndependent (1, 0) (1, -1) := by
  intro p q hq
  change q * q * pairN (1, 0) ≤ pairN (padd (psmul q (1, 0)) (psmul p (1, -1)))
  have hv : padd (psmul q (1, 0)) (psmul p (1, -1)) = (q + p, -p) := by
    apply Prod.ext <;> simp [padd, psmul, Int.mul_neg]
  have hu : pairN (1, 0) = 1 := rfl
  rw [hv, hu, Int.mul_one]
  let c := pairCost (q + p, -p)
  have hc : q ≤ c := by
    have h₁ := abs_lower (q + p)
    have h₂ := abs_lower (-p)
    change q ≤ absInt (q + p) + absInt (-p)
    omega
  have hprod : 0 ≤ (c - q) * (c + q) :=
    Int.mul_nonneg (by omega) (by omega)
  have he : (c - q) * (c + q) = c * c - q * q := by
    simp only [Int.sub_mul, Int.mul_add, Int.mul_comm q c]
    omega
  change q * q ≤ c * c
  omega

theorem not_l1Pair_reciprocity : ¬ l1PairComparison.Reciprocity := by
  intro h
  have e := h (1, 0) (1, -1) l1Pair_forward (-1) 1 (by decide)
  change (4 : Int) ≤ 1 at e
  omega

end DER14600
```

**Terms.** The algebraic results concern the displayed integer mixing maps, origin selection and count-once semantics, and the displayed `Comparison` signature. The bounded Rust probes are not evidence for all probes; the cost inequality supplies that proof. To obtain the proposed counting obstruction, one must supply carrier duplication compatibility, not just witness-list duplicate invariance. The coupled form and L1 pair show, respectively, that `Split`, `CapacityConservation`, and `Reciprocity` do not follow from the indicated rival terms in these presentations.

**statement500:** The coupled form is positive definite, mixing-kept and coprime, but not split. The L1 pair violates capacity conservation and reciprocity. List duplicate-idempotence alone does not obstruct mixing: encode q(z) distinct origins to realize the coupled form as a count-once readout. Carrier doubling invariance would give the obstruction.

```json
{"verdict":"REFUTED","claim_version":"v1","narrowing":null,"scope":"The frozen conjunction, specifically QM1.2's universal implication from witness-list duplicate-idempotence to failure of MixLaw on nonzero integer states. The other countermodels are presented for the explicit standalone algebraic signatures; the Rust census is limited to A,D,C in [-4,4] and the probe grid stated in the test.","counterexample":"For each z, encode qCoupled(z) distinct selected origins. Count each origin once. The count is unchanged by duplicating a witness and equals qCoupled(z), which is positive off zero and satisfies MixLaw qCoupled 2 1 globally.","lean_theorems":["DER14600.MixLaw","DER14600.Keeps","DER14600.Split","DER14600.SlotDisjointAdd","DER14600.CoprimeCount","DER14600.UnitCalibration.E","DER14600.qCoupled","DER14600.rCoupled","DER14600.four_mul_qCoupled_sq_sum","DER14600.qCoupled_nonneg","DER14600.qCoupled_eq_zero_iff","DER14600.qCoupled_inner_mix","DER14600.rCoupled_outer_disjoint_add","DER14600.rCoupled_outer_swap","DER14600.rCoupled_outer_mix","DER14600.qCoupled_unit_atom","DER14600.qCoupled_coprimeCount","DER14600.not_split_qCoupled","DER14600.qCoupled_not_isotropic_square","DER14600.slotDisjointAdd_iff","DER14600.witnessCount","DER14600.witnessCount_duplicate","DER14600.allOrigins","DER14600.encodeOrigins","DER14600.countRead","DER14600.countRead_eq","DER14600.observation_counterexample","DER14600.mix_incompatible_with_carrier_duplication","DER14600.TwoMoves.Comparison","DER14600.TwoMoves.Comparison.N","DER14600.TwoMoves.Comparison.CapacityConservation","DER14600.TwoMoves.Comparison.ProbeIndependent","DER14600.TwoMoves.Comparison.Reciprocity","DER14600.absInt","DER14600.pairCost","DER14600.pairN","DER14600.l1PairComparison","DER14600.not_l1Pair_capacityConservation","DER14600.l1Pair_forward","DER14600.not_l1Pair_reciprocity"],"terms":["inner_separability_terms","capacity_conservation_terms","reciprocity_terms","Algebraic carrier duplication compatibility is additional to witness-list duplicate-idempotence."],"blockers":["Lean 4.33.0 replay and axiom audit not performed here; correspondence of local definitions to repository declarations not checked.","Rust replay not performed here."],"statement500":"The coupled form is positive definite, mixing-kept and coprime, but not split. The L1 pair violates capacity conservation and reciprocity. List duplicate-idempotence alone does not obstruct mixing: encode q(z) distinct origins to realize the coupled form as a count-once readout. Carrier doubling invariance would give the obstruction."}
```