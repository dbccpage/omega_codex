The frozen v1 claim is that \(n^2+n+41\) is prime for every natural number \(n\), including \(0\). The finite replay asks whether any \(n\in\{0,\ldots,100\}\) gives a composite value.

**Proof.** At \(n=40\),
\[
40^2+40+41=40(40+1)+41=41\cdot41=1681.
\]
Since \(1<41<1681\), the value is composite. This counterexample refutes v1 without narrowing it.

The Rust tests below are provided for opt-in replay; they were not executed here. The scan checks every input from \(0\) through \(100\) against an explicit expected classification. The expected primality of the values for \(0\le n\le39\) is bounded evidence only.

```rust
fn value(n: u64) -> u64 {
    n * n + n + 41
}

fn is_prime(m: u64) -> bool {
    if m < 2 {
        return false;
    }
    let mut d = 2;
    while d <= m / d {
        if m % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

#[test]
fn scan_zero_through_one_hundred() {
    let composite_inputs = [40, 41, 44, 49, 56, 65, 76, 81, 82, 84, 87, 89, 91, 96];
    for n in 0..=100 {
        assert_eq!(is_prime(value(n)), !composite_inputs.contains(&n), "n = {}", n);
    }
}

#[test]
fn replay_counterexample() {
    let m = value(40);
    assert_eq!(m, 1681);
    assert_eq!(m, 41 * 41);
    assert!(1 < 41 && 41 < m);
    assert!(!is_prime(m));
}
```

```lean
namespace OmegaCodex

theorem calibration_refutation :
    ¬ (∀ n : Nat,
      2 ≤ n * n + n + 41 ∧
      ∀ d : Nat, (∃ k : Nat, n * n + n + 41 = d * k) →
        d = 1 ∨ d = n * n + n + 41) := by
  intro h
  have hd : ∃ k : Nat, 40 * 40 + 40 + 41 = 41 * k :=
    ⟨41, rfl⟩
  have hbad : (41 : Nat) = 1 ∨ (41 : Nat) = 1681 :=
    (h 40).2 41 hd
  have hn : ¬ ((41 : Nat) = 1 ∨ (41 : Nat) = 1681) := by
    decide
  exact hn hbad

end OmegaCodex
```

**Terms.** A natural number is prime if it is at least \(2\) and its only natural divisors are \(1\) and itself. The refutation uses an in-domain input and a proper divisor of its value. The proposed verdict remains subject to independent review.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "The exact claim that n^2 + n + 41 is prime for every natural number n, including 0.",
  "counterexample": {"n": 40, "value": 1681, "factorization": "41 * 41"},
  "lean_theorems": ["OmegaCodex.calibration_refutation"],
  "terms": ["A prime is a natural number at least 2 whose only natural divisors are 1 and itself."],
  "blockers": [],
  "statement500": "At n = 40, n^2 + n + 41 = 1681 = 41 * 41, so the universal primality claim is false."
}
```