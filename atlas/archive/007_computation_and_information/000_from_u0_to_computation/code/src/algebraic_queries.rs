// Independent finite evaluations of the oracle tasks in AlgebraicQueries.lean.
#[cfg(test)]
mod tests {
    fn coefficients<const N: usize>(mut code: u32, prime: u32) -> [u32; N] {
        std::array::from_fn(|_| {
            let coefficient = code % prime;
            code /= prime;
            coefficient
        })
    }

    fn quadratic(coeff: &[u32], x: u32, prime: u32) -> u32 {
        coeff.iter().rev().fold(0, |sum, c| (sum * x + c) % prime)
    }

    fn bivariate(coeff: &[u32; 9], x: u32, y: u32) -> u32 {
        let rows: Vec<_> = coeff
            .chunks_exact(3)
            .map(|row| quadratic(row, x, 3))
            .collect();
        quadratic(&rows, y, 3)
    }

    const CORNERS: [usize; 4] = [0, 1, 3, 4];

    #[test]
    fn every_f3_zero_query_record_has_exactly_the_predicted_boolean_tables() {
        let mut tables = [0_u16; 512];
        let mut counts = [0_u32; 512];
        for code in 0..3_u32.pow(9) {
            let coeff = coefficients(code, 3);
            let values: [u32; 9] =
                std::array::from_fn(|i| bivariate(&coeff, (i % 3) as u32, (i / 3) as u32));
            if CORNERS.iter().any(|&i| values[i] > 1) {
                continue;
            }
            let table = CORNERS
                .iter()
                .enumerate()
                .fold(0, |mask, (bit, &i)| mask | (values[i] << bit));
            let zeros = values
                .iter()
                .enumerate()
                .fold(0, |mask, (i, &v)| mask | (usize::from(v == 0) << i));
            let mut queried = zeros;
            loop {
                tables[queried] |= 1 << table;
                counts[queried] += 1;
                if queried == 0 {
                    break;
                }
                queried = (queried - 1) & zeros;
            }
        }
        for queried in 0_usize..512 {
            let fixed = CORNERS.iter().enumerate().fold(0_u32, |mask, (bit, &i)| {
                mask | ((((queried >> i) & 1) as u32) << bit)
            });
            let expected = (0..16)
                .filter(|t| t & fixed == 0)
                .fold(0_u16, |mask, t| mask | (1 << t));
            let outside = queried.count_ones() - fixed.count_ones();
            assert_eq!(tables[queried], expected, "query mask {queried}");
            assert_eq!(
                counts[queried],
                2_u32.pow(4 - fixed.count_ones()) * 3_u32.pow(5 - outside)
            );
        }
        // Query only (2,2). Each of the four singleton Boolean tables still occurs.
        assert_eq!(tables[1 << 8], u16::MAX);
        assert_eq!(counts[0], 3888);
    }

    #[test]
    fn two_f5_off_cube_values_recover_both_boolean_values() {
        let mut observed = [None; 5];
        let mut promised = 0;
        for code in 0..125 {
            let coeff: [u32; 3] = coefficients(code, 5);
            let values: [u32; 5] = std::array::from_fn(|i| quadratic(&coeff, i as u32, 5));
            let symbol = (values[2] + 3 * values[3]) % 5;
            assert_eq!(symbol, (values[1] + 3 * values[0]) % 5);
            if values[0] > 1 || values[1] > 1 {
                continue;
            }
            promised += 1;
            let bits = (values[0], values[1]);
            if let Some(previous) = observed[symbol as usize].replace(bits) {
                assert_eq!(previous, bits);
            }
            assert_eq!(symbol != 0, bits != (0, 0));
        }
        assert_eq!(promised, 20);
        assert_eq!(
            observed,
            [Some((0, 0)), Some((0, 1)), None, Some((1, 0)), Some((1, 1))]
        );
    }
}
