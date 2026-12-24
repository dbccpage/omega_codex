// V = I - i X⊗X is sqrt(2) times the unitary. The output denominator is
// twice the input denominator when evaluating V rho V† on integer numerators.
type Gaussian = (i32, i32);
type Matrix = [[Gaussian; 4]; 4];

fn multiply((a, b): Gaussian, (c, d): Gaussian) -> Gaussian {
    (a * c - b * d, a * d + b * c)
}

fn pulse(input: &Matrix) -> Matrix {
    let mut v = [[(0, 0); 4]; 4];
    for (r, row) in v.iter_mut().enumerate() {
        row[r] = (1, 0);
        row[3 - r] = (0, -1);
    }
    let mut output = [[(0, 0); 4]; 4];
    for r in 0..4 {
        for c in 0..4 {
            for (x, row) in input.iter().enumerate() {
                for (y, &value) in row.iter().enumerate() {
                    let (a, b) = v[c][y];
                    let (re, im) = multiply(multiply(v[r][x], value), (a, -b));
                    output[r][c].0 += re;
                    output[r][c].1 += im;
                }
            }
        }
    }
    output
}

fn marginals(input: &Matrix) -> [[Gaussian; 4]; 2] {
    let mut out = [[(0, 0); 4]; 2];
    for (r, row) in input.iter().enumerate() {
        for (c, &(re, im)) in row.iter().enumerate() {
            for site in 0..2 {
                if (r ^ c) & (1 << (1 - site)) == 0 {
                    let target = 2 * ((r >> site) & 1) + ((c >> site) & 1);
                    out[site][target].0 += re;
                    out[site][target].1 += im;
                }
            }
        }
    }
    out
}

#[test]
fn identical_local_states_give_different_next_readouts() {
    let mut initial = [[(0, 0); 4]; 4];
    initial[0][0] = (4, 0);
    let correlated = pulse(&initial);
    let mut independent = [[(0, 0); 4]; 4];
    for (i, row) in independent.iter_mut().enumerate() {
        row[i] = (2, 0);
    }
    assert_eq!(marginals(&correlated), [[(4, 0), (0, 0), (0, 0), (4, 0)]; 2]);
    assert_eq!(marginals(&correlated), marginals(&independent));
    let next = pulse(&correlated);
    let mut expected = [[(0, 0); 4]; 4];
    expected[3][3] = (16, 0);
    assert_eq!(next, expected);
    assert_eq!(marginals(&next), [[(0, 0), (0, 0), (0, 0), (16, 0)]; 2]);
    assert_eq!(marginals(&pulse(&independent)), [[(8, 0), (0, 0), (0, 0), (8, 0)]; 2]);
}
