use std::collections::BTreeMap;

type Polynomial = BTreeMap<i32, i32>;

fn signed_polynomials(lowest: i32, width: u32) -> Vec<Polynomial> {
    (0..3_i32.pow(width))
        .map(|mut word| {
            let mut terms = Polynomial::new();
            for offset in 0..width {
                let weight = word % 3 - 1;
                word /= 3;
                if weight != 0 {
                    terms.insert(lowest + offset as i32, weight);
                }
            }
            terms
        })
        .collect()
}

fn product(left: &Polynomial, right: &Polynomial) -> Polynomial {
    let mut terms = Polynomial::new();
    for (&i, &a) in left {
        for (&j, &b) in right {
            *terms.entry(i + j).or_default() += a * b;
        }
    }
    terms.retain(|_, weight| *weight != 0);
    terms
}

fn below(poly: &Polynomial, cut: i32) -> Vec<(i32, i32)> {
    poly.range(..cut).map(|(&e, &w)| (e, w)).collect()
}

#[test]
fn every_visible_input_class_has_one_output_exactly_at_the_predicted_precision() {
    let inputs = signed_polynomials(-2, 5);
    for kernel in signed_polynomials(-1, 3) {
        let outputs: Vec<_> = inputs.iter().map(|p| product(p, &kernel)).collect();
        for input_cut in -1..=2 {
            for output_cut in -1..=2 {
                let mut classes = BTreeMap::new();
                let mut determined = true;
                for (x, y) in inputs.iter().zip(&outputs) {
                    let seen = below(y, output_cut);
                    let first = classes
                        .entry(below(x, input_cut))
                        .or_insert_with(|| seen.clone());
                    determined &= *first == seen;
                }
                let predicted = kernel.keys().all(|&e| e >= output_cut - input_cut);
                assert_eq!(
                    determined, predicted,
                    "{kernel:?}, cuts {input_cut}, {output_cut}"
                );
            }
        }
    }
}

#[test]
fn squaring_a_pole_moves_a_hidden_term_into_the_constant_coefficient() {
    let mut pole = Polynomial::from([(-1, 1)]);
    for k in 0..=8 {
        let depth = 1 << k;
        let hidden = Polynomial::from([(depth, 1)]);
        assert!(below(&hidden, depth).is_empty());
        assert_eq!(below(&hidden, depth + 1), [(depth, 1)]);
        assert_eq!(product(&pole, &hidden), Polynomial::from([(0, 1)]));
        pole = product(&pole, &pole);
    }
}

#[test]
fn opposite_expansions_leave_the_truncation_error_at_opposite_ends() {
    let denominator = Polynomial::from([(0, 1), (1, -1)]);
    for depth in 1..=64 {
        let positive: Polynomial = (0..depth).map(|i| (i, 1)).collect();
        let negative: Polynomial = (-depth..0).map(|i| (i, -1)).collect();
        assert_ne!(positive.get(&0), negative.get(&0));
        assert_eq!(
            product(&denominator, &positive),
            Polynomial::from([(0, 1), (depth, -1)])
        );
        assert_eq!(
            product(&denominator, &negative),
            Polynomial::from([(-depth, -1), (0, 1)])
        );
    }
}

#[test]
fn an_anchor_recovers_every_signed_word_from_its_interior_differences() {
    for width in 1..=6 {
        for word in signed_polynomials(0, width) {
            let values: Vec<_> = (0..width as i32)
                .map(|i| word.get(&i).copied().unwrap_or(0))
                .collect();
            let differences: Vec<_> = values.windows(2).map(|p| p[1] - p[0]).collect();
            for anchor in 0..values.len() {
                let mut decoded = vec![0; values.len()];
                decoded[anchor] = values[anchor];
                for i in (0..anchor).rev() {
                    decoded[i] = decoded[i + 1] - differences[i];
                }
                for i in anchor..differences.len() {
                    decoded[i + 1] = decoded[i] + differences[i];
                }
                assert_eq!(decoded, values);
            }
        }
    }
}
