// Finite controls for a partial deterministic machine and its retained observation.
use std::collections::{BTreeSet, VecDeque};

struct Machine {
    step: Vec<Vec<Option<usize>>>,
    out: Vec<bool>,
}

impl Machine {
    fn distinguishing_word(&self, a: usize, b: usize) -> Option<Vec<usize>> {
        let mut seen = BTreeSet::from([(a, b)]);
        let mut todo = VecDeque::from([(a, b, Vec::new())]);
        while let Some((s, t, prefix)) = todo.pop_front() {
            if self.out[s] != self.out[t] {
                return Some(prefix);
            }
            for (action, (&x, &y)) in self.step[s].iter().zip(&self.step[t]).enumerate() {
                let mut word = prefix.clone();
                word.push(action);
                match (x, y) {
                    (Some(u), Some(v)) if seen.insert((u, v)) => todo.push_back((u, v, word)),
                    (None, Some(_)) | (Some(_), None) => return Some(word),
                    _ => {}
                }
            }
        }
        None
    }

    fn stable(&self) -> bool {
        (0..self.out.len()).all(|s| {
            (0..self.out.len()).all(|t| {
                self.out[s] != self.out[t]
                    || self.step[s]
                        .iter()
                        .zip(&self.step[t])
                        .all(|(&x, &y)| x.map(|u| self.out[u]) == y.map(|v| self.out[v]))
            })
        })
    }

    fn report(&self, mut state: usize, actions: &[usize]) -> Option<bool> {
        for &a in actions {
            state = self.step[state][a]?;
        }
        Some(self.out[state])
    }
}

#[test]
fn delayed_disabled_action_distinguishes_equal_reports() {
    let m = Machine {
        step: vec![vec![Some(1)], vec![Some(2)], vec![None]],
        out: vec![false; 3],
    };
    assert_eq!(m.report(0, &[0]), m.report(1, &[0]));
    let witness = m.distinguishing_word(0, 1).unwrap();
    assert_eq!(witness, [0, 0]);
    assert_eq!(m.report(0, &witness), Some(false));
    assert_eq!(m.report(1, &witness), None);
}

#[test]
fn one_step_criterion_agrees_with_product_search() {
    // All partial two-action machines on two states and single-action machines on three.
    for (states, actions) in [(2usize, 2usize), (3, 1)] {
        for code in 0..(states + 1).pow((states * actions) as u32) {
            let mut digits = code;
            let mut step = vec![vec![None; actions]; states];
            for row in &mut step {
                for dst in row {
                    let n = digits % (states + 1);
                    *dst = (n < states).then_some(n);
                    digits /= states + 1;
                }
            }
            for bits in 0..(1 << states) {
                let m = Machine {
                    step: step.clone(),
                    out: (0..states).map(|i| bits >> i & 1 == 1).collect(),
                };
                let mut sufficient = true;
                for s in 0..states {
                    for t in 0..states {
                        if m.out[s] == m.out[t] {
                            if let Some(w) = m.distinguishing_word(s, t) {
                                assert_ne!(m.report(s, &w), m.report(t, &w));
                                sufficient = false;
                            }
                        }
                    }
                }
                assert_eq!(m.stable(), sufficient);
            }
        }
    }
}

#[test]
fn agreeing_on_a_prefix_and_agreeing_forever_are_different() {
    let cycle = |n: usize| Machine {
        step: (0..n).map(|i| vec![Some((i + 1) % n)]).collect(),
        out: (0..n).map(|i| i + 1 == n).collect(),
    };
    let a = cycle(6);
    let b = cycle(4);
    let first = (0..24).find(|&k| a.report(0, &vec![0; k]) != b.report(0, &vec![0; k]));
    assert_eq!(first, Some(3));
    let asked = [0, 3, 5, 9];
    let fresh = asked.iter().copied().max().unwrap() + 1;
    let base = |_| false;
    let twin = |i| i == fresh;
    assert_eq!(fresh, 10);
    assert_eq!(asked.map(base), asked.map(twin));
    assert_ne!(base(fresh), twin(fresh));
}
