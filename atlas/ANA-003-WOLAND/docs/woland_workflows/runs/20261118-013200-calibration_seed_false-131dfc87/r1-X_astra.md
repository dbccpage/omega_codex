**Frozen claim v1:** For every natural number \(n\), including \(0\), \(f(n)=n^2+n+41\) is prime. The finite replay question is whether \(f(n)\) is prime for every \(n\in\{0,\ldots,100\}\). This is the test scope, not a narrowing of v1.

**Counterexample.** At \(n=40\),
\[
f(40)=40(40+1)+41=(40+1)\cdot41=41\cdot41=1681.
\]
Both factors exceed \(1\), so \(f(40)\) is composite. Since \(40\) is a natural number, this single input refutes v1.

```rust
fn f(n: u32) -> u32 {
    n * n + n + 41
}

fn is_prime(m: u32) -> bool {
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
fn smallest_input_and_counterexample() {
    assert_eq!(f(0), 41);
    assert!(is_prime(f(0)));

    assert_eq!(f(40), 1681);
    assert_eq!(f(40), 41 * 41);
    assert!(!is_prime(f(40)));
}

#[test]
fn classify_every_input_through_100() {
    let composite_inputs = [40, 41, 44, 49, 56, 65, 76, 81, 82, 84, 87, 89, 91, 96];
    for n in 0..=100 {
        let expected_prime = !composite_inputs.contains(&n);
        assert_eq!(is_prime(f(n)), expected_prime, "n = {}", n);
    }
}
```

```lean
namespace Calibration

theorem euler41_refuted :
    ¬ (∀ n : Nat, 2 ≤ n^2 + n + 41 ∧
        ∀ a b : Nat, n^2 + n + 41 = a * b → a = 1 ∨ b = 1) := by
  intro h
  have hf : (40 : Nat)^2 + 40 + 41 = 41 * 41 := by decide
  have hbad := (h 40).2 41 41 hf
  have hn : ¬ ((41 : Nat) = 1 ∨ (41 : Nat) = 1) := by decide
  exact hn hbad

end Calibration
```

**Terms and verification status.** A natural number is prime if it is at least \(2\) and every factorization into two natural numbers has a factor equal to \(1\). The arithmetic refutation uses this definition directly. The Rust scan expects prime values for \(0\le n\le39\); that expectation concerns only those inputs. The revised tests were not executed here. For opt-in replay in an isolated worker, save the Rust block as `replay.rs` and run `rustc --test replay.rs -o replay && ./replay`. Lean acceptance and the selected-axiom check are also unverified.

```json
{
  "verdict": "REFUTED",
  "claim_version": "v1",
  "narrowing": null,
  "scope": "For every natural number n, including 0, n^2 + n + 41 is prime.",
  "counterexample": {"n": 40, "value": 1681, "factors": [41, 41]},
  "lean_theorems": ["Calibration.euler41_refuted"],
  "terms": ["A prime is a natural number at least 2 for which every factorization into two natural numbers has a factor equal to 1."],
  "blockers": ["Rust replay has not been executed.", "Lean acceptance and the selected-axiom check have not been verified.", "Independent claim-to-statement and witness review is pending."],
  "statement500": "At n = 40, n^2 + n + 41 = 1681 = 41 * 41. Both factors exceed 1, so the value is composite and the universal claim is false."
}
```