//! Dyadic refinement towers, restriction fibres and dyadic circle points
//! (DER-67, TFQ-0662, TFQ-0663).

use crate::{u128_mul_wide, ExactRat};

/// Largest supported level: `2^(MAX_LEVEL + 1)` still fits in `u128`.
pub const MAX_LEVEL: u32 = 126;

/// `2^level`, refused above `MAX_LEVEL + 1`.
pub fn pow2(level: u32) -> Result<u128, &'static str> {
    if level > MAX_LEVEL + 1 {
        return Err("dyadic level exceeds the native word");
    }
    Ok(1u128 << level)
}

/// Exact `(a * b) mod 2^level` through the 256-bit product.
pub fn mul_mod_pow2(a: u128, b: u128, level: u32) -> Result<u128, &'static str> {
    let modulus = pow2(level)?;
    let (_, lo) = u128_mul_wide(a, b);
    Ok(lo & (modulus - 1))
}

// ---------------------------------------------------------------------------
// DER-67 / TFQ-0662  WitnessedDifference.DyadicPresentation
// Lean: `order`, `order_positive`, `inclusion_bound`, `inclusion_injective`,
//       `inclusion_addition`, `pairing_inclusion`, `pairing_restriction`,
//       `restriction_bound`, `restriction_composition`, `lower_extension_restricts`,
//       `upper_extension_restricts`, `extensions_in_carrier`, `extensions_distinct`,
//       `restriction_fiber`, `tower_pairing`, `no_unique_adjacent_extension`.
// Provenance: ported from theory_of_finite_quantum_mechanics@e45ed2e133920aa3790af8c5e072ee9829898490
//   :code/rust/src/number_theory/dyadic_presentation.rs (`DyadicLevel`,
//   `FiniteDualPrefix`) and :code/rust/src/wdp/dyadic_character_adapter.rs
//   (`DeclaredDyadicPairing`), adapted: `u128` residues with a 256-bit product
//   instead of `BigInt`/`usize`; the pairing is the residue exponent
//   `k*m mod 2^n` as in Lean, not a cyclotomic value (the exact character sums
//   of the legacy `normalized_inner_product` are in `characters`). As in the
//   legacy header and the Lean header: a coherent finite prefix selects no
//   infinite character and no topology.
// ---------------------------------------------------------------------------

/// The cyclic group Z/2^n of the dyadic tower.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DyadicLevel {
    level: u32,
}

impl DyadicLevel {
    pub fn new(level: u32) -> Result<Self, &'static str> {
        if level > MAX_LEVEL {
            return Err("dyadic level exceeds the native word");
        }
        Ok(Self { level })
    }

    pub fn level(self) -> u32 {
        self.level
    }

    /// `order n = 2^n` (always positive: `order_positive`).
    pub fn order(self) -> u128 {
        1u128 << self.level
    }

    pub fn next(self) -> Result<Self, &'static str> {
        Self::new(self.level + 1)
    }

    fn check(self, residue: u128) -> Result<(), &'static str> {
        if residue < self.order() {
            Ok(())
        } else {
            Err("residue outside the declared carrier")
        }
    }

    pub fn add(self, a: u128, b: u128) -> Result<u128, &'static str> {
        self.check(a)?;
        self.check(b)?;
        Ok((a + b) % self.order())
    }

    /// The refinement map `a -> 2a` into the next level (`inclusion_bound`).
    pub fn include(self, a: u128) -> Result<u128, &'static str> {
        self.check(a)?;
        self.next()?;
        Ok(2 * a)
    }

    /// The pairing `k*m mod 2^n` of any natural index with any natural point.
    pub fn pairing(self, k: u128, m: u128) -> Result<u128, &'static str> {
        mul_mod_pow2(k, m, self.level)
    }

    /// Restriction of a character index of the next level: `k -> k mod 2^n`.
    pub fn restrict(self, higher_index: u128) -> Result<u128, &'static str> {
        self.next()?.check(higher_index)?;
        Ok(higher_index % self.order())
    }

    /// The two extensions `a` and `a + 2^n` of an index to the next level
    /// (`extensions_in_carrier`, `extensions_distinct`).
    pub fn extensions(self, a: u128) -> Result<[u128; 2], &'static str> {
        self.check(a)?;
        self.next()?;
        Ok([a, a + self.order()])
    }

    /// `restriction_fiber`, right-hand side: `b = a` or `b = a + 2^n`.
    pub fn in_restriction_fiber(self, a: u128, b: u128) -> Result<bool, &'static str> {
        let ext = self.extensions(a)?;
        self.next()?.check(b)?;
        Ok(b == ext[0] || b == ext[1])
    }
}

/// `inclusion_addition` at level `n`: `(2a + 2b) mod 2^(n+1) = 2 ((a + b) mod 2^n)`.
pub fn inclusion_addition_holds(level: DyadicLevel, a: u128, b: u128) -> Result<bool, &'static str> {
    let up = level.next()?;
    Ok(up.add(level.include(a)?, level.include(b)?)? == 2 * level.add(a, b)?)
}

/// `tower_pairing` (`pairing_inclusion` at `N = 2^n`):
/// `(k * (2m)) mod 2^(n+1) = 2 ((k*m) mod 2^n)`.
pub fn tower_pairing_holds(level: DyadicLevel, k: u128, m: u128) -> Result<bool, &'static str> {
    let doubled = m.checked_mul(2).ok_or("point doubling overflow refused")?;
    Ok(level.next()?.pairing(k, doubled)? == 2 * level.pairing(k, m)?)
}

/// `pairing_restriction` at `N = 2^n`: `((k mod N) * m) mod N = (k*m) mod N`.
pub fn pairing_restriction_holds(level: DyadicLevel, k: u128, m: u128) -> Result<bool, &'static str> {
    Ok(level.pairing(k % level.order(), m)? == level.pairing(k, m)?)
}

/// `restriction_composition`: `(k mod 2N) mod N = k mod N`.
pub fn restriction_composition_holds(level: DyadicLevel, k: u128) -> Result<bool, &'static str> {
    let up = level.next()?;
    Ok((k % up.order()) % level.order() == k % level.order())
}

/// A finite prefix of dual indices, one per level `0, 1, ..., len-1`, coherent
/// under reduction (legacy `FiniteDualPrefix`; the first `len` entries of a Lean
/// `DyadicDualThreads.Thread`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteDualPrefix {
    indices: Vec<u128>,
}

impl FiniteDualPrefix {
    pub fn new(indices: &[u128]) -> Result<Self, &'static str> {
        if indices.is_empty() {
            return Err("a finite dual prefix must be nonempty and start at level zero");
        }
        for (n, &index) in indices.iter().enumerate() {
            let level = DyadicLevel::new(u32::try_from(n).map_err(|_| "dyadic level exceeds the native word")?)?;
            level.check(index)?;
            if n > 0 && index % (level.order() / 2) != indices[n - 1] {
                return Err("character indices are not coherent under reduction");
            }
        }
        Ok(Self { indices: indices.to_vec() })
    }

    pub fn indices(&self) -> &[u128] {
        &self.indices
    }

    /// `no_unique_adjacent_extension`: the two distinct coherent continuations.
    pub fn next_indices(&self) -> Result<[u128; 2], &'static str> {
        let top = self.indices.len() - 1;
        let level = DyadicLevel::new(u32::try_from(top).map_err(|_| "dyadic level exceeds the native word")?)?;
        level.extensions(self.indices[top])
    }
}

// ---------------------------------------------------------------------------
// TFQ-0663  WitnessedDifference.DyadicCompactOpen
// Lean: `DyadicPoint`, `toRat`, `mem_dyadicCircle`, `mem_dyadicCircle_iff`,
//       `dyadicPoint`, `dyadic_point_value`, `dyadicPoint_tendsto`.
// Provenance: new (written from the Lean module). Only the finite dyadic-rational
// content is carried: points `k / 2^n`, membership, and the denominator bound
// `2^(N+1) <= 2^(n+1)` for `n >= N`. No topology, compact-open neighbourhood or
// limit is constructed; the Lean theorem named `dyadicPoint_tendsto` is exactly
// that denominator inequality.
// ---------------------------------------------------------------------------

/// A dyadic circle point `k / 2^n` with `k < 2^n`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DyadicPoint {
    n: u32,
    k: u128,
}

impl DyadicPoint {
    pub fn new(n: u32, k: u128) -> Result<Self, &'static str> {
        if n > MAX_LEVEL {
            return Err("dyadic level exceeds the native word");
        }
        if k >= (1u128 << n) {
            return Err("numerator outside [0, 2^n) refused");
        }
        Ok(Self { n, k })
    }

    pub fn exponent(self) -> u32 {
        self.n
    }

    pub fn numerator(self) -> u128 {
        self.k
    }

    /// `toRat`: the cleared-denominator pair `(k, 2^n)`.
    pub fn to_pair(self) -> (u128, u128) {
        (self.k, 1u128 << self.n)
    }

    /// The same point as a reduced exact rational in `[0, 1)`.
    pub fn to_exact_rat(self) -> Result<ExactRat, &'static str> {
        let num = i128::try_from(self.k).map_err(|_| "numerator exceeds i128")?;
        let den = i128::try_from(1u128 << self.n).map_err(|_| "denominator exceeds i128")?;
        ExactRat::new(num, den)
    }
}

/// `mem_dyadicCircle`: the pair is `(k, 2^n)` with `k < 2^n` for some `n`.
pub fn mem_dyadic_circle(q: (u128, u128)) -> bool {
    q.1.is_power_of_two() && q.0 < q.1
}

/// `dyadicPoint n = 1 / 2^(n+1)`.
pub fn dyadic_point(n: u32) -> Result<DyadicPoint, &'static str> {
    DyadicPoint::new(n.checked_add(1).ok_or("dyadic level exceeds the native word")?, 1)
}

/// `dyadicPoint_tendsto` on an instance: for `n >= big_n` the denominator of
/// `dyadicPoint n` is at least that of `dyadicPoint big_n`. Refused when `n < big_n`.
pub fn dyadic_point_denominator_bound(big_n: u32, n: u32) -> Result<bool, &'static str> {
    if n < big_n {
        return Err("hypothesis n >= N fails");
    }
    Ok(dyadic_point(big_n)?.to_pair().1 <= dyadic_point(n)?.to_pair().1)
}
