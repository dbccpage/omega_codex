use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};

fn fermat_num(n: u32) -> BigUint {
    let exp = 1u32 << n;
    (BigUint::from(2u32).pow(exp)) + BigUint::one()
}

/// Computes `(2 ^ (2 ^ n)) % m` via exactly `n` modular squarings starting at `2 % m`.
/// Avoids materializing `2 ^ (2 ^ n)` for large `n` (e.g., `n >= 8`).
fn two_pow_two_pow_mod(n: u32, m: &BigUint) -> BigUint {
    let mut cur = BigUint::from(2u32) % m;
    for _ in 0..n {
        cur = (&cur * &cur) % m;
    }
    cur
}

/// Computes Pepin's test value `3 ^ ((F_n - 1) / 2) mod F_n` for `n >= 1`,
/// where `(F_n - 1) / 2 = 2 ^ (2 ^ n - 1)`.
fn pepin_residue(n: u32) -> (BigUint, BigUint) {
    assert!(n >= 1, "Pepin's test applies for n >= 1");
    let fn_val = fermat_num(n);
    let squarings = (1u32 << n) - 1;
    let mut cur = BigUint::from(3u32) % &fn_val;
    for _ in 0..squarings {
        cur = (&cur * &cur) % &fn_val;
    }
    (cur, fn_val)
}

#[test]
fn goldbach_product_identity_and_pairwise_coprimality_through_f8() {
    let mut prod = BigUint::one();
    let f_vals: Vec<BigUint> = (0..=8)
        .map(|n| {
            let f = fermat_num(n);
            assert_eq!(&prod + BigUint::from(2u32), f, "Goldbach recurrence failed at F_{n}");
            prod *= &f;
            f
        })
        .collect();

    for i in 0..f_vals.len() {
        for j in (i + 1)..f_vals.len() {
            assert_eq!(
                f_vals[i].gcd(&f_vals[j]),
                BigUint::one(),
                "gcd(F_{i}, F_{j}) must be 1"
            );
        }
    }
}

#[test]
fn pepin_test_certifies_f1_through_f4_prime_and_f5_through_f8_composite() {
    for n in 1..=4u32 {
        let (res, f) = pepin_residue(n);
        assert_eq!(
            res,
            &f - BigUint::one(),
            "Pepin test expected prime F_{n}"
        );
    }

    for n in 5..=8u32 {
        let (res, f) = pepin_residue(n);
        assert_ne!(
            res,
            &f - BigUint::one(),
            "Pepin test expected composite witness for F_{n}"
        );
    }
}

fn is_probable_prime_12_bases(n: &BigUint) -> bool {
    let one = BigUint::one();
    let two = BigUint::from(2u32);
    if n < &two {
        return false;
    }
    if n == &two || n == &BigUint::from(3u32) {
        return true;
    }
    if (n % &two).is_zero() {
        return false;
    }
    let n_minus_1 = n - &one;
    let s = n_minus_1.trailing_zeros().unwrap_or(0);
    let d = &n_minus_1 >> s;

    for a_u64 in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let a = BigUint::from(a_u64);
        if &a >= n {
            continue;
        }
        let mut x = a.modpow(&d, n);
        if x == one || x == n_minus_1 {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = (&x * &x) % n;
            if x == n_minus_1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

#[test]
fn known_prime_factors_of_f5_through_f11_satisfy_divisibility_and_euler_lucas() {
    // Verified prime factors for F_5..F_11 from classical Fermat number factorizations.
    let cases: &[(u32, &[&str])] = &[
        (5, &["641", "6700417"]),
        (6, &["274177", "67280421310721"]),
        (7, &["59649589127497217", "5704689200685129054721"]),
        (8, &["1238926361552897"]),
        (9, &["2424833", "7455602825647884208337395736200454918783366342657"]),
        (10, &["45592577", "6487031809"]),
        (11, &["319489", "974849", "167988556341760475137", "3560841906445833920513"]),
    ];

    for &(n, factors) in cases {
        let modulus_shift = BigUint::one() << (n as usize + 2);
        for &p_str in factors {
            let p = BigUint::parse_bytes(p_str.as_bytes(), 10).expect("valid factor decimal");
            assert!(
                is_probable_prime_12_bases(&p),
                "expected prime factor {p_str} for F_{n}"
            );
            // 1. Exact modular divisibility: 2^(2^n) == p - 1 (mod p), i.e. p | F_n.
            assert_eq!(
                two_pow_two_pow_mod(n, &p),
                &p - BigUint::one(),
                "modular Fermat factor check failed: p={p_str} does not divide F_{n}"
            );
            // 2. Euler-Lucas congruence (HYP-N2-M1): 2^(n+2) | p - 1 (equivalently p % 2^(n+2) == 1).
            assert_eq!(
                (&p - BigUint::one()) % &modulus_shift,
                BigUint::zero(),
                "Euler-Lucas congruence failed for factor {p_str} of F_{n}"
            );
        }
    }

    // Complete exact integer product verification for F_5, F_6, F_7.
    let p5_a = BigUint::from(641u64);
    let p5_b = BigUint::from(6700417u64);
    assert_eq!(p5_a * p5_b, fermat_num(5));

    let p6_a = BigUint::from(274177u64);
    let p6_b = BigUint::from(67280421310721u64);
    assert_eq!(p6_a * p6_b, fermat_num(6));

    let p7_a = BigUint::parse_bytes(b"59649589127497217", 10).unwrap();
    let p7_b = BigUint::parse_bytes(b"5704689200685129054721", 10).unwrap();
    assert_eq!(p7_a * p7_b, fermat_num(7));
}

#[test]
fn negative_controls_corrupted_factors_and_euler_only_candidates_are_refused() {
    // 1. Corrupted nearby odd numbers near 641 fail divisibility of F_5.
    for bad in [639u64, 643u64, 641 + 128, 274175u64] {
        let p = BigUint::from(bad);
        assert_ne!(two_pow_two_pow_mod(5, &p), &p - BigUint::one());
        assert_ne!(two_pow_two_pow_mod(6, &p), &p - BigUint::one());
    }

    // 2. Euler-only primes satisfying p % 2^(n+1) == 1 yet p % 2^(n+2) != 1 cannot divide F_n (n >= 2).
    // Example for n=5: 2^6 + 1 = 65 (composite), 3*2^6 + 1 = 193 (prime with 193 % 64 = 1, 193 % 128 = 65).
    let p_193 = BigUint::from(193u64);
    assert_eq!((&p_193 - BigUint::one()) % BigUint::from(64u64), BigUint::zero());
    assert_ne!((&p_193 - BigUint::one()) % BigUint::from(128u64), BigUint::zero());
    assert_ne!(
        two_pow_two_pow_mod(5, &p_193),
        &p_193 - BigUint::one(),
        "193 violates Euler-Lucas mod 128 and cannot divide F_5"
    );

    // Example for n=2: 2^3 + 1 = 9 (composite), 3*8 + 1 = 25 (composite), 5*8 + 1 = 41 (prime, 41 % 8 = 1, 41 % 16 = 9).
    let p_41 = BigUint::from(41u64);
    assert_eq!((&p_41 - BigUint::one()) % BigUint::from(8u64), BigUint::zero());
    assert_ne!((&p_41 - BigUint::one()) % BigUint::from(16u64), BigUint::zero());
    assert_ne!(two_pow_two_pow_mod(2, &p_41), &p_41 - BigUint::one());
}

fn strip_lean_comments(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth: usize = 0;
    while i < chars.len() {
        if block_depth > 0 {
            if i + 1 < chars.len() && chars[i] == '/' && chars[i + 1] == '-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '/' {
                block_depth -= 1;
                i += 2;
            } else {
                if chars[i] == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if i + 1 < chars.len() && chars[i] == '/' && chars[i + 1] == '-' {
            block_depth = 1;
            i += 2;
        } else if i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '-' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            if i < chars.len() {
                out.push('\n');
                i += 1;
            }
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out
}

fn is_lean_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}

fn contains_lean_anchor(haystack: &str, needle: &str) -> bool {
    let mut offset = 0usize;
    while let Some(rel) = haystack[offset..].find(needle) {
        let start = offset + rel;
        let end = start + needle.len();
        let left_ok = haystack[..start]
            .chars()
            .next_back()
            .is_none_or(|c| !is_lean_ident_char(c));
        let right_ok = haystack[end..]
            .chars()
            .next()
            .is_none_or(|c| !is_lean_ident_char(c));
        if left_ok && right_ok {
            return true;
        }
        let step = haystack[start..].chars().next().map_or(1, char::len_utf8);
        offset = start + step;
    }
    false
}

fn has_forbidden_lean_axiom_or_unsafe(code: &str) -> bool {
    code.lines().any(|line| {
        let mut tokens = line.split_whitespace();
        let Some(first) = tokens.next() else {
            return false;
        };
        if matches!(first, "axiom" | "unsafe") {
            return true;
        }
        matches!(first, "private" | "protected" | "noncomputable")
            && matches!(tokens.next(), Some("axiom" | "unsafe"))
    })
}

#[test]
fn watched_fermat_primes_lean_source_anchors_and_hygiene() {
    let probe = strip_lean_comments("theorem u : ∀ n, n → n := by /- nested /- comment -/ sorry -/ admit -- trailing\n");
    assert!(probe.contains("∀") && probe.contains("→"));
    assert!(!contains_lean_anchor(&probe, "sorry"));
    assert!(contains_lean_anchor(&probe, "admit"));
    assert!(!contains_lean_anchor("theorem pepin_iff_fake : True", "theorem pepin_iff"));

    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../..");
    let src = std::fs::read_to_string(root.join("fm/lean/math/NumberTheory/FermatPrimes.lean"))
        .expect("read fm/lean/math/NumberTheory/FermatPrimes.lean");
    let code = strip_lean_comments(&src);
    assert!(!contains_lean_anchor(&code, "sorry"), "FermatPrimes.lean must be sorry-free");
    assert!(!contains_lean_anchor(&code, "admit"), "FermatPrimes.lean must be admit-free");
    assert!(!code.contains("sorryAx"), "FermatPrimes.lean must not reference sorryAx");
    assert!(!code.contains("@[implemented_by"), "FermatPrimes.lean must not use @[implemented_by]");
    assert!(!code.contains("@[extern"), "FermatPrimes.lean must not use @[extern]");
    assert!(!code.contains("Mathlib"), "FermatPrimes.lean must be core-only (no Mathlib)");
    assert!(!code.contains("Classical.choice"), "FermatPrimes.lean must avoid Classical.choice");
    assert!(
        !has_forbidden_lean_axiom_or_unsafe(&code),
        "FermatPrimes.lean must introduce no custom axioms or unsafe declarations"
    );
    for required in [
        "theorem fermat_coprime",
        "theorem euclid_prime_dvd_mul",
        "theorem fermat_little_one",
        "theorem order_pow_two_dvd",
        "theorem fermat_factor_euler",
        "theorem fermat_factor_lucas",
        "theorem fermat_factor_lucas_mod",
        "theorem pepin_sufficient",
        "theorem pepin_necessary",
        "theorem pepin_iff",
    ] {
        assert!(
            contains_lean_anchor(&code, required),
            "FermatPrimes.lean missing required theorem `{required}`"
        );
    }
}
