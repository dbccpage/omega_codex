//! The ATPU must agree with the independent exact oracles in `omega_homology`:
//! `matrix_reduction::rank_z2` (dense GF(2) rank), `smith_normal_form::invariant_factors`
//! (integer Smith normal form) and `twist_algorithm::ReducedBoundary` (GF(2)
//! column reduction, at most 64 rows). Agreement is checked on the named fixtures
//! and on deterministic random flag complexes.

use omega_atpu::fixtures::{klein_4x4, random_flag_facets, rp2_six_vertex, sphere_s2, torus_3x3};
use omega_atpu::modp::{check_rank_certificate_for, CpuEngine, RankEngine};
use omega_atpu::rational::rational_rank_certificate;
use omega_atpu::{AtpuBudget, IntMatrix, SimplicialComplex};
use omega_homology::matrix_reduction::rank_z2;
use omega_homology::smith_normal_form::invariant_factors;
use omega_homology::twist_algorithm::ReducedBoundary;

const PRIMES: [u32; 4] = [2, 3, 5, 2_147_483_647];

fn corpus() -> Vec<(String, Vec<Vec<u32>>)> {
    let mut v = vec![
        ("S2".to_string(), sphere_s2()),
        ("T2".to_string(), torus_3x3()),
        ("K".to_string(), klein_4x4()),
        ("RP2".to_string(), rp2_six_vertex()),
    ];
    for seed in 1..=6u64 {
        v.push((
            format!("flag(14,450,{seed})"),
            random_flag_facets(14, 450, seed, 3),
        ));
    }
    v
}

fn boundaries(facets: &[Vec<u32>]) -> Vec<(usize, IntMatrix)> {
    let cx = SimplicialComplex::from_facets(facets, 100_000).unwrap();
    (1..cx.counts().len())
        .map(|k| (k, cx.boundary(k).unwrap()))
        .collect()
}

fn checked_rank(a: &IntMatrix, p: u32) -> usize {
    let cert = CpuEngine
        .rank_certificate(a, p, &AtpuBudget::default())
        .unwrap();
    check_rank_certificate_for(a, p, &cert).unwrap()
}

#[test]
fn gf2_rank_agrees_with_rank_z2() {
    for (name, facets) in corpus() {
        for (k, d) in boundaries(&facets) {
            let rows: Vec<Vec<u8>> = d
                .to_rows()
                .iter()
                .map(|r| r.iter().map(|&x| (x.rem_euclid(2)) as u8).collect())
                .collect();
            assert_eq!(checked_rank(&d, 2), rank_z2(&rows).unwrap(), "{name} d_{k}");
        }
    }
}

#[test]
fn gf2_rank_agrees_with_twist_reduction_when_rows_fit_in_64_bits() {
    let mut compared = 0;
    for (name, facets) in corpus() {
        for (k, d) in boundaries(&facets) {
            if d.rows == 0 || d.rows > 64 {
                continue;
            }
            let columns: Vec<u64> = (0..d.cols)
                .map(|j| {
                    (0..d.rows)
                        .filter(|&i| d.get(i, j) % 2 != 0)
                        .fold(0u64, |acc, i| acc | (1u64 << i))
                })
                .collect();
            let twist = ReducedBoundary::reduce(d.rows, &columns).unwrap();
            assert_eq!(checked_rank(&d, 2), twist.rank(), "{name} d_{k}");
            compared += 1;
        }
    }
    assert!(
        compared >= 8,
        "too few matrices fit the 64-row oracle: {compared}"
    );
}

#[test]
fn rational_rank_and_prime_drops_agree_with_smith_normal_form() {
    for (name, facets) in corpus() {
        for (k, d) in boundaries(&facets) {
            let snf = invariant_factors(
                d.to_rows()
                    .iter()
                    .map(|r| r.iter().map(|&x| i128::from(x)).collect())
                    .collect(),
            )
            .unwrap();
            let cert = rational_rank_certificate(&d, &PRIMES, &CpuEngine, &AtpuBudget::default())
                .unwrap()
                .unwrap();
            assert_eq!(cert.rank, snf.len(), "{name} d_{k}: rank over Q");
            for p in PRIMES {
                // rank(A mod p) = #{ i : p does not divide d_i }.
                let expected = snf.iter().filter(|&&d_i| d_i % i128::from(p) != 0).count();
                assert_eq!(checked_rank(&d, p), expected, "{name} d_{k} mod {p}");
            }
        }
    }
}
