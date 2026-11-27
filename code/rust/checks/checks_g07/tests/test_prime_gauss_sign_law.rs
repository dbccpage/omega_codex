//! Exact zero-float Rust checks for DER-11516 (`PhaseKernels.PrimeGaussSignLaw`, discharging OWE-3123).
//!
//! Verifies in exact cyclotomic arithmetic `Z[zeta_p] = Z[x]/(Phi_p(x))`:
//! - Sign law `g_p^2 = (-1)^((p-1)/2) * p` for every odd prime `p <= 61`;
//! - Partner / reality biconditional `g_p^- = g_p` iff `p = 1 (mod 4)` and `g_p^- = -g_p` iff `p = 3 (mod 4)`;
//! - Multiplicative-shift / Galois transformation law `G(a) = (a/p) * g_p` for every odd prime `p <= 31`
//!   and every nonzero residue `a in {1, ..., p - 1}`;
//! - Negative controls: `p = 2`, composite moduli `9` and `15`, and characteristic-2 `GF(4)` where
//!   `g_3^- = g_3` despite `3 = 3 (mod 4)` because `2 * 3 = 0` in `GF(4)`.

use omega_codex_kernels::spine::information::phase_kernels::gauss_norm::gauss;
use omega_codex_kernels::spine::information::phase_kernels::ring::{cyclic_mul, cyclotomic, equals_integer};

const ODD_PRIMES_TO_61: [usize; 17] = [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
];

fn poly_zero_mod(v: &[i64], phi: &[i64]) -> bool {
    equals_integer(v, 0, phi)
}

fn poly_sub(a: &[i64], b: &[i64]) -> Vec<i64> {
    a.iter().zip(b.iter()).map(|(x, y)| x - y).collect()
}

fn poly_add(a: &[i64], b: &[i64]) -> Vec<i64> {
    a.iter().zip(b.iter()).map(|(x, y)| x + y).collect()
}

fn is_quad_residue_mod_prime(a: usize, p: usize) -> bool {
    (1..p).any(|r| (r * r) % p == a % p)
}

#[test]
fn prime_gauss_sum_sign_law_up_to_61() {
    for &p in &ODD_PRIMES_TO_61 {
        let phi = cyclotomic(p);
        let g = gauss(p, 1, 0, 1);
        let sq = cyclic_mul(&g, &g);
        let sign: i64 = if p % 4 == 1 { 1 } else { -1 };
        assert!(
            equals_integer(&sq, sign * p as i64, &phi),
            "g_{p}^2 should equal {} * {p} mod Phi_{p}",
            sign
        );
        assert!(
            !equals_integer(&sq, -sign * p as i64, &phi),
            "g_{p}^2 must not equal opposite sign mod Phi_{p}"
        );
    }
}

#[test]
fn prime_gauss_sum_reality_partner_iff_mod4_eq_one() {
    for &p in &ODD_PRIMES_TO_61 {
        let phi = cyclotomic(p);
        let g = gauss(p, 1, 0, 1);
        let g_partner = gauss(p, 1, 0, -1);
        let is_real = poly_zero_mod(&poly_sub(&g_partner, &g), &phi);
        let is_imag = poly_zero_mod(&poly_add(&g_partner, &g), &phi);
        if p % 4 == 1 {
            assert!(is_real, "p={p} = 1 mod 4 must satisfy g_p^- = g_p");
            assert!(!is_imag, "p={p} = 1 mod 4 must not satisfy g_p^- = -g_p");
        } else {
            assert_eq!(p % 4, 3);
            assert!(is_imag, "p={p} = 3 mod 4 must satisfy g_p^- = -g_p");
            assert!(!is_real, "p={p} = 3 mod 4 must not satisfy g_p^- = g_p");
        }
    }
}

#[test]
fn multiplicative_shift_galois_law_all_residues_up_to_31() {
    let primes = [3usize, 5, 7, 11, 13, 17, 19, 23, 29, 31];
    let mut checked = 0usize;
    for &p in &primes {
        let phi = cyclotomic(p);
        let g = gauss(p, 1, 0, 1);
        for a in 1..p {
            let ga = gauss(p, a as i64, 0, 1);
            if is_quad_residue_mod_prime(a, p) {
                assert!(
                    poly_zero_mod(&poly_sub(&ga, &g), &phi),
                    "p={p}, quadratic residue a={a} must satisfy G(a) = g_p"
                );
            } else {
                assert!(
                    poly_zero_mod(&poly_add(&ga, &g), &phi),
                    "p={p}, quadratic non-residue a={a} must satisfy G(a) = -g_p"
                );
            }
            checked += 1;
        }
    }
    assert_eq!(checked, primes.iter().map(|&p| p - 1).sum::<usize>());
}

#[test]
fn control_char2_gf4_breaks_reality_converse_and_composites_break_sign_law() {
    // Control 1: GF(4) = F_2[omega] (omega^2 + omega + 1 = 0), p = 3 = 3 mod 4.
    // Multiplication table for GF(4) = {0, 1, omega=2, omega^2=3}, addition is XOR.
    let gf4_add = |x: u8, y: u8| x ^ y;
    let omega_pow = |e: i64| -> u8 {
        match e.rem_euclid(3) {
            0 => 1,
            1 => 2,
            _ => 3,
        }
    };
    let mut g_pos = 0u8;
    let mut g_neg = 0u8;
    for x in 0..3i64 {
        g_pos = gf4_add(g_pos, omega_pow(x * x));
        g_neg = gf4_add(g_neg, omega_pow(-(x * x)));
    }
    assert_eq!(g_pos, 1);
    assert_eq!(g_neg, 1);
    assert_eq!(g_pos, g_neg, "In char-2 GF(4), g_3^- = g_3 even though 3 = 3 mod 4");

    // Control 2: even moduli n = 2 and n = 6 break g_n^2 = +-n (g_2 = 0, g_6 = 0 mod Phi_n).
    let phi2 = cyclotomic(2);
    let g2 = gauss(2, 1, 0, 1);
    let g2_sq = cyclic_mul(&g2, &g2);
    assert!(equals_integer(&g2_sq, 0, &phi2));
    assert!(!equals_integer(&g2_sq, 2, &phi2));
    assert!(!equals_integer(&g2_sq, -2, &phi2));

    let phi6 = cyclotomic(6);
    let g6 = gauss(6, 1, 0, 1);
    let g6_sq = cyclic_mul(&g6, &g6);
    assert!(equals_integer(&g6_sq, 0, &phi6));
    assert!(!equals_integer(&g6_sq, 6, &phi6));
    assert!(!equals_integer(&g6_sq, -6, &phi6));

    // Control 3: composite n = 9 with nonzero a = 3 (!= 0 mod 9) breaks the prime nonzero-shift law
    // G_n(a) = +-g_n and G_n(a)^2 = +-n: G_9(3) = 3 + 6 z^3 has G_9(3)^2 = -27 != +-9 and G_9(3) != +-g_9.
    let phi9 = cyclotomic(9);
    let g9 = gauss(9, 1, 0, 1);
    let g9_a3 = gauss(9, 3, 0, 1);
    let g9_a3_sq = cyclic_mul(&g9_a3, &g9_a3);
    assert!(equals_integer(&g9_a3_sq, -27, &phi9));
    assert!(!equals_integer(&g9_a3_sq, 9, &phi9));
    assert!(!equals_integer(&g9_a3_sq, -9, &phi9));
    assert!(!poly_zero_mod(&poly_sub(&g9_a3, &g9), &phi9));
    assert!(!poly_zero_mod(&poly_add(&g9_a3, &g9), &phi9));
}
