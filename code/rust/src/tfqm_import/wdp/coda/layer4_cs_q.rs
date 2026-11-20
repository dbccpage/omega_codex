use num_rational::BigRational;
use num_traits::{Signed, Zero};
use engine_category_theory::finite_section_separation::{
    decide_separation, weighted_coordinate_pseudometric, FiniteEquivalence, SectionRecord,
    SeparationOutcome, SeparationRefusal,
};
use serde_json::json;
use std::collections::BTreeSet;
use std::fmt;

use crate::coda::types::{LayerExecutionRecord, LayerId, ProblemInstance};

pub struct Layer4CsQ;

impl Layer4CsQ {
    pub fn evaluate(problem: &ProblemInstance) -> (LayerExecutionRecord, BigRational) {
        let sections: Vec<(&String, &Vec<BigRational>)> = problem.local_sections.iter().collect();
        let mut glued: BTreeSet<BTreeSet<String>> = BTreeSet::new();

        for ((u, v), &compatible) in &problem.overlaps {
            if compatible {
                let mut pair = BTreeSet::new();
                pair.insert(u.clone());
                pair.insert(v.clone());
                glued.insert(pair);
            }
        }

        let mut collisions = Vec::new();
        let mut incomparable = Vec::new();
        let mut compared = 0usize;
        let mut min_sep: Option<BigRational> = None;

        for i in 0..sections.len() {
            for j in (i + 1)..sections.len() {
                let (la, a) = sections[i];
                let (lb, b) = sections[j];
                if a.len() != b.len() {
                    incomparable.push(((*la).clone(), (*lb).clone()));
                    continue;
                }
                compared += 1;

                let mut diff = BigRational::zero();
                for (x, y) in a.iter().zip(b.iter()) {
                    diff += (x - y).abs();
                }

                if diff.is_zero() {
                    let mut pair = BTreeSet::new();
                    pair.insert((*la).clone());
                    pair.insert((*lb).clone());
                    if !glued.contains(&pair) {
                        collisions.push(((*la).clone(), (*lb).clone()));
                    }
                } else {
                    match &min_sep {
                        None => min_sep = Some(diff),
                        Some(cur) => {
                            if &diff < cur {
                                min_sep = Some(diff);
                            }
                        }
                    }
                }
            }
        }

        let sep = min_sep.unwrap_or_else(BigRational::zero);
        let succeeded = collisions.is_empty() && incomparable.is_empty();

        let msg = if !collisions.is_empty() {
            format!(
                "Legacy overlap-flag screen: colliding sections {:?}",
                collisions
            )
        } else if !incomparable.is_empty() {
            format!(
                "Legacy overlap-flag screen: incomparable section lengths {:?}",
                incomparable
            )
        } else if compared == 0 {
            "Legacy overlap-flag screen: no comparable pair, nothing was compared; not a \
             separation certificate"
                .to_string()
        } else {
            format!(
                "Legacy overlap-flag screen passed; least nonzero distance={}; not a separation \
                 certificate",
                sep
            )
        };

        let record = LayerExecutionRecord::new(LayerId::CS_Q, succeeded, msg, sep.clone())
            .with_metadata("min_separation", json!(sep.to_string()))
            .with_metadata("compared_pairs", json!(compared))
            .with_metadata("incomparable_pairs", json!(incomparable))
            .with_metadata("collisions", json!(collisions));

        (record, sep)
    }

    pub fn evaluate_declared_separation<P>(
        records: &[SectionRecord<String, P>],
        common_domain: &[P],
        weights: &[(P, BigRational)],
        classes: &[Vec<String>],
    ) -> (
        LayerExecutionRecord,
        Result<SeparationOutcome<String>, SeparationRefusal<String, P>>,
    )
    where
        P: Ord + Clone + fmt::Debug,
    {
        let points: Vec<String> = records.iter().map(|r| r.id().clone()).collect();
        let outcome = weighted_coordinate_pseudometric(records, common_domain, weights)
            .and_then(|metric| {
                let equivalence = FiniteEquivalence::from_classes(&points, classes)?;
                decide_separation(&metric, &equivalence)
            });
        let (succeeded, msg, value) = match &outcome {
            Ok(SeparationOutcome::Separated {
                gap,
                attaining_pair,
                ..
            }) => (
                true,
                format!(
                    "Declared quotient is separated; gap {} attained at {:?}",
                    gap, attaining_pair
                ),
                gap.clone(),
            ),
            Ok(SeparationOutcome::ZeroCollision { left, right }) => (
                false,
                format!(
                    "Declared quotient is not separated: {left:?} and {right:?} are at distance \
                     zero in different classes"
                ),
                BigRational::zero(),
            ),
            Err(refusal) => (
                false,
                format!("Declared separation input refused: {refusal:?}"),
                BigRational::zero(),
            ),
        };
        let record = LayerExecutionRecord::new(LayerId::CS_Q, succeeded, msg, value)
            .with_metadata("contract", json!("finite_section_separation"));
        (record, outcome)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    fn q(n: i64, d: i64) -> BigRational {
        BigRational::new(n.into(), d.into())
    }

    fn record(id: &str, x: BigRational, y: BigRational) -> SectionRecord<String, &'static str> {
        SectionRecord::new(id.to_string(), &["x", "y"], &[("x", x), ("y", y)])
            .expect("admitted record")
    }

    #[test]
    fn legacy_screen_fails_on_incomparable_lengths() {
        let mut p = ProblemInstance::new("layer4_unit");
        p.local_sections = BTreeMap::from([
            ("U0".to_string(), vec![q(1, 2)]),
            ("U1".to_string(), vec![q(1, 2), q(0, 1)]),
        ]);
        let (rec, _) = Layer4CsQ::evaluate(&p);
        assert!(!rec.succeeded);
        assert!(rec.diagnostic_message.contains("incomparable"));
    }

    #[test]
    fn legacy_screen_says_nothing_was_compared_for_one_section() {
        let mut p = ProblemInstance::new("layer4_unit");
        p.local_sections = BTreeMap::from([("U0".to_string(), vec![q(1, 2)])]);
        let (rec, sep) = Layer4CsQ::evaluate(&p);
        assert!(rec.succeeded);
        assert!(sep.is_zero());
        assert!(rec.diagnostic_message.contains("nothing was compared"));
    }

    #[test]
    fn declared_separation_succeeds_with_attained_gap() {
        let records = [
            record("a", q(0, 1), q(0, 1)),
            record("b", q(1, 1), q(0, 1)),
        ];
        let weights = [("x", q(1, 1)), ("y", q(1, 1))];
        let classes = [vec!["a".to_string()], vec!["b".to_string()]];
        let (rec, out) =
            Layer4CsQ::evaluate_declared_separation(&records, &["x", "y"], &weights, &classes);
        assert!(rec.succeeded);
        assert_eq!(rec.defect_mass, q(1, 1));
        assert!(matches!(out, Ok(SeparationOutcome::Separated { .. })));
    }

    #[test]
    fn declared_separation_reports_zero_collision_and_refusals() {
        let records = [
            record("a", q(0, 1), q(0, 1)),
            record("b", q(0, 1), q(0, 1)),
        ];
        let weights = [("x", q(1, 1)), ("y", q(1, 1))];
        let classes = [vec!["a".to_string()], vec!["b".to_string()]];
        let (rec, out) =
            Layer4CsQ::evaluate_declared_separation(&records, &["x", "y"], &weights, &classes);
        assert!(!rec.succeeded);
        assert!(matches!(out, Ok(SeparationOutcome::ZeroCollision { .. })));

        let records = [
            record("a", q(0, 1), q(0, 1)),
            record("b", q(1, 1), q(0, 1)),
        ];
        let one_class = [vec!["a".to_string(), "b".to_string()]];
        let (rec, out) =
            Layer4CsQ::evaluate_declared_separation(&records, &["x", "y"], &weights, &one_class);
        assert!(!rec.succeeded);
        assert!(matches!(
            out,
            Err(SeparationRefusal::IdentificationNotZero { .. })
        ));

        let (rec, out) = Layer4CsQ::evaluate_declared_separation(
            &records[..1],
            &["x", "y"],
            &weights,
            &[vec!["a".to_string()]],
        );
        assert!(!rec.succeeded);
        assert!(matches!(out, Err(SeparationRefusal::NoComparablePairs)));

        let other = SectionRecord::new("c".to_string(), &["x"], &[("x", q(0, 1))])
            .expect("admitted");
        let mixed = [records[0].clone(), other];
        let (rec, out) = Layer4CsQ::evaluate_declared_separation(
            &mixed,
            &["x", "y"],
            &weights,
            &[vec!["a".to_string()], vec!["c".to_string()]],
        );
        assert!(!rec.succeeded);
        assert!(out.is_err());
    }
}
