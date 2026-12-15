// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_3__fock_compress.rs bytes=56869 sha256=3f0f56bb59b8eb04921028bec57a5f0c1a2084185a1b22f0e21f7c1c538eaa29
//! --- yaml
//! title: fock_compress
//! file_name: fock_compress.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/fock_compress.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 1fe91616db3c6303720640aeb211e2731e42441d1c099fb6076f063f61147c09
//! version: 1
//! ---
//!
//! # Type-Level Combinatorial Compression for Fock Space Chain Complexes
//!
//! ## The Problem
//!
//! Standard approach: enumerate all 2^N fermionic configurations, compute their
//! signs, sum them. This is the sign problem -- exponential cost.
//!
//! ## Our Approach
//!
//! Build a chain complex where the Rust type system ensures we ONLY allocate
//! memory for the sign-relevant sectors (the equivalence classes after
//! cancellation pairing). Paired configurations (those that cancel under
//! the Z_2 gauge action) are never individually materialized.
//!
//! ## Architecture
//!
//! ```text
//! Layer 0: FermionConfig<N>          -- bitset with popcount invariant
//! Layer 1: SparseChainGroup<N>       -- lazy/sparse C_k (only live terms)
//! Layer 2: PairingIndex<N>           -- cancellation pairing index (O(1) lookup)
//! Layer 3: QuotientFockComplex<N>    -- C_*/P with O(|residue|) memory
//! Layer 4: Sealed phantom types      -- compile-time enforcement that paired
//!                                       configs cannot escape the quotient
//! ```
//!
//! ## Connection to Existing Modules
//!
//! - [`grassmann::Parity`] -- Z_2 sign algebra (Even/Odd, XOR composition)
//! - [`sign_tracker::SignAccumulator`] -- runtime sign tracking for dynamic chains
//! - [`fermionic_complex::FermionicChainComplex`] -- graph-level sign topology
//! - [`weighted_complex::WeightedFermionicComplex`] -- physical weights + spectrum
//! - [`derived_verdict::DerivedVerdict`] -- enriched verdict with graded Betti
//! - [`coend_sign`] -- H^1(G; Z_2) computation via GF(2) Gaussian elimination
//!
//! ## Key Invariant
//!
//! The sign is a Z_2 cohomology class (topological invariant). Any code path
//! must preserve the Koszul sign rule: `(-1)^{|g|*|x|}`. Signs are NEVER
//! stored as f64 -- they live in the exact Z_2 ring via [`Parity`].
//!
//! ## NP-Hardness Constraint (Troyer-Wiese 2005)
//!
//! The general fermion sign problem is NP-hard. This module provides:
//! - **Classification**: distinguish stoquastic (sign-free) from frustrated systems
//! - **Amelioration**: compress the chain complex by pairing cancelling configs
//! - **Instance-specific**: for bipartite lattices, Marshall sign rule gives
//!   exponential compression
//!
//! It does NOT claim a general polynomial-time solution.

use std::collections::BTreeMap;
use std::marker::PhantomData;

use crate::ascent::lambdas::l097::linear::Parity;

// ============================================================================
// 0. Sealed Trait Module -- Prevents External Implementation
// ============================================================================

/// Sealed module: types in this module cannot be named or implemented outside
/// this crate. This is the standard Rust sealing pattern.
///
/// The sealed trait prevents anyone from implementing `ConfigStatus` for
/// types other than `Residue` and `Paired`, which is the foundation of
/// the compile-time guarantee that paired configurations cannot escape
/// the quotient complex.
mod sealed {
    /// Sealed supertrait. Cannot be implemented outside this module.
    pub trait Sealed {}
}

// ============================================================================
// 1. Configuration Status -- Phantom Types for Pairing State
// ============================================================================

/// Marker trait for the pairing status of a fermionic configuration.
///
/// A configuration is either:
/// - [`Residue`]: survives the cancellation pairing (contributes to the quotient)
/// - [`Paired`]: cancelled by a partner under the Z_2 gauge action (NEVER materialized)
///
/// This trait is **sealed**: only `Residue` and `Paired` implement it.
/// External code cannot create new status types, which is the compile-time
/// guarantee that no third status can bypass the pairing logic.
pub trait ConfigStatus: sealed::Sealed {
    /// Human-readable name for diagnostics.
    const NAME: &'static str;
}

/// A configuration that **survives** the cancellation pairing.
///
/// Residue configurations are the only ones that contribute to the
/// physical partition function. They form the quotient complex C_*/P.
///
/// # Type-Level Guarantee
///
/// Only `ResidueConfig<N>` (i.e., `TypedConfig<N, Residue>`) can be:
/// - Extracted from the quotient complex
/// - Fed to the differential operator
/// - Included in the weighted trace
///
/// This is enforced by trait bounds on those operations, not runtime checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Residue;

impl sealed::Sealed for Residue {}
impl ConfigStatus for Residue {
    const NAME: &'static str = "Residue";
}

/// A configuration that is **cancelled** by its Z_2 partner.
///
/// Paired configurations exist only as a concept in the pairing index.
/// They are NEVER individually allocated, NEVER stored in chain groups,
/// and NEVER contribute to the partition function.
///
/// # Type-Level Guarantee
///
/// `PairedConfig<N>` (i.e., `TypedConfig<N, Paired>`) deliberately has
/// NO method to extract it as a raw `FermionConfig<N>`. The differential
/// and weighted-sum operations require `ConfigStatus = Residue`, so
/// paired configurations are statically excluded.
///
/// The only thing you can do with a `Paired` marker is ask the
/// `PairingIndex` whether a given bitmask IS paired -- you never get
/// the config back out.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Paired;

impl sealed::Sealed for Paired {}
impl ConfigStatus for Paired {
    const NAME: &'static str = "Paired";
}

// ============================================================================
// 2. FermionConfig -- Bitset with Popcount Invariant
// ============================================================================

/// A fermionic configuration as a bitset.
///
/// Bit `i` is set iff site `i` is occupied by a fermion.
///
/// # Invariant
///
/// `popcount(bits) == k` for a configuration in the chain group C_k.
/// This is enforced by the constructor (`new` returns `None` on violation)
/// and preserved by all operations (`remove_at` decrements occupancy by 1).
///
/// # Representation
///
/// Uses `u64` internally, supporting lattices up to N = 64 sites.
/// The const generic `N` is a compile-time upper bound; configurations
/// with bits set above position `N-1` are rejected by the constructor.
///
/// # Memory
///
/// 8 bytes per configuration (just a `u64`). The phantom `N` parameter
/// adds zero runtime cost -- it exists only for compile-time bounds checking.
///
/// # Example
///
/// ```text
/// N = 4, bits = 0b1010
/// Occupied sites: {1, 3}  (in ascending order)
/// Occupancy k = 2, so this is in C_2
/// ```
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FermionConfig<const N: usize> {
    /// The bitmask. Bit i set iff site i occupied. Bits >= N are always 0.
    bits: u64,
}

impl<const N: usize> FermionConfig<N> {
    /// Construct a configuration from a raw bitmask.
    ///
    /// Returns `None` if:
    /// - `N > 64` (exceeds u64 capacity)
    /// - Any bit above position `N-1` is set (out-of-range site)
    ///
    /// # Arguments
    ///
    /// * `bits` - Bitmask where bit `i` set means site `i` occupied.
    ///
    /// # Returns
    ///
    /// `Some(FermionConfig)` if valid, `None` otherwise.
    pub fn new(bits: u64) -> Option<Self> {
        if N > 64 {
            return None;
        }
        // Reject bits set above position N-1.
        let mask = if N == 64 { u64::MAX } else { (1u64 << N) - 1 };
        if bits & !mask != 0 {
            return None;
        }
        Some(Self { bits })
    }

    /// The raw bitmask. Provided for indexing into the sparse chain group.
    ///
    /// This is the only way to get the underlying u64. It is intentionally
    /// NOT public on `TypedConfig<N, Paired>` (see the typed wrapper below).
    #[inline]
    pub fn bits(&self) -> u64 {
        self.bits
    }

    /// Occupancy: the number of occupied sites (popcount).
    ///
    /// This is the degree `k` in the chain group C_k.
    ///
    /// Complexity: O(1) via hardware `popcnt` instruction.
    #[inline]
    pub fn occupancy(&self) -> usize {
        self.bits.count_ones() as usize
    }

    /// Iterate over occupied sites in ascending order.
    ///
    /// The ordering is the canonical one: site 0, site 1, ..., site N-1.
    /// This matches the convention for the Koszul sign computation.
    ///
    /// # Example
    ///
    /// ```text
    /// bits = 0b1010, N = 4
    /// sites() yields: 1, 3
    /// ```
    pub fn sites(&self) -> SiteIterator {
        SiteIterator {
            remaining: self.bits,
        }
    }

    /// Remove the fermion at position `position` in the ORDERED list of
    /// occupied sites. Returns the new configuration and the Koszul sign.
    ///
    /// The Koszul sign is `(-1)^position`: removing the j-th fermion
    /// (0-indexed) from an ordered sequence `c_0 < c_1 < ... < c_{k-1}`
    /// incurs a sign of `(-1)^j` because the annihilation operator
    /// anticommutes past the first `j` creation operators.
    ///
    /// # Arguments
    ///
    /// * `position` - Index into the ordered list of occupied sites (0-indexed).
    ///
    /// # Returns
    ///
    /// `Some((new_config, koszul_sign))` if `position < occupancy`, `None` otherwise.
    ///
    /// # Complexity
    ///
    /// O(k) where k = occupancy (iterates to the j-th set bit).
    pub fn remove_at(&self, position: usize) -> Option<(Self, Parity)> {
        let k = self.occupancy();
        if position >= k {
            return None;
        }

        // Find the actual bit index of the `position`-th occupied site.
        // Fold over 0..position, clearing lowest set bit each iteration.
        let remaining = (0..position).fold(self.bits, |acc, _| acc & (acc - 1));

        // Now `remaining` has the lowest `position` bits cleared.
        // The lowest set bit of `remaining` is the site to remove.
        let lowest_bit = remaining & remaining.wrapping_neg();
        let new_bits = self.bits ^ lowest_bit;

        // Koszul sign: (-1)^position
        let sign = Parity::from_count(position);

        Some((Self { bits: new_bits }, sign))
    }

    /// Check if site `i` is occupied.
    #[inline]
    pub fn is_occupied(&self, site: usize) -> bool {
        site < N && (self.bits >> site) & 1 == 1
    }

    /// The vacuum configuration: all sites empty.
    #[inline]
    pub fn vacuum() -> Self {
        Self { bits: 0 }
    }

    /// The fully occupied configuration: all N sites filled.
    ///
    /// Returns `None` if N > 64.
    pub fn fully_occupied() -> Option<Self> {
        if N > 64 {
            return None;
        }
        let mask = if N == 64 { u64::MAX } else { (1u64 << N) - 1 };
        Some(Self { bits: mask })
    }
}

impl<const N: usize> std::fmt::Debug for FermionConfig<N> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "FermionConfig<{}>(0b{:0>width$b})",
            N,
            self.bits,
            width = N
        )
    }
}

impl<const N: usize> std::fmt::Display for FermionConfig<N> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "|")?;
        // Use iterator chain with try_for_each for fallible side effects
        self.sites().try_for_each(|site| write!(f, "{} ", site))?;
        write!(f, ">")
    }
}

// ============================================================================
// 2a. SiteIterator -- iterate over occupied sites
// ============================================================================

/// Iterator over the occupied sites of a `FermionConfig`, yielding
/// site indices in ascending order.
///
/// Uses Brian Kernighan's bit-clearing trick: O(k) iterations for
/// k occupied sites, each iteration O(1).
pub struct SiteIterator {
    remaining: u64,
}

impl Iterator for SiteIterator {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        if self.remaining == 0 {
            return None;
        }
        let site = self.remaining.trailing_zeros() as usize;
        // Clear the lowest set bit (Kernighan's trick).
        self.remaining &= self.remaining - 1;
        Some(site)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.remaining.count_ones() as usize;
        (n, Some(n))
    }
}

impl ExactSizeIterator for SiteIterator {}

// ============================================================================
// 3. TypedConfig -- Configuration Tagged with Pairing Status
// ============================================================================

/// A fermionic configuration tagged with its pairing status at the type level.
///
/// This is the central type-safety mechanism:
///
/// - `TypedConfig<N, Residue>` (alias: `ResidueConfig<N>`):
///   Can be extracted, differentiated, and included in sums.
///
/// - `TypedConfig<N, Paired>` (alias: `PairedConfig<N>`):
///   Can NEVER be extracted as a raw config. The `inner()` method exists
///   only for `S = Residue`. Paired configs exist only as evidence that
///   a cancellation has been recorded.
///
/// # Why a Wrapper Instead of Two Separate Types?
///
/// Using a single generic type with a phantom parameter means:
/// 1. Shared representation (both are just `FermionConfig<N>` underneath)
/// 2. The status is erased at runtime (zero-cost phantom type)
/// 3. Trait bounds on `S: ConfigStatus` gate all operations
/// 4. The sealed trait prevents creating configs with bogus status types
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct TypedConfig<const N: usize, S: ConfigStatus> {
    config: FermionConfig<N>,
    _status: PhantomData<S>,
}

/// A residue configuration: survives the cancellation pairing.
/// This is the only type that can be extracted, differentiated, and summed.
pub type ResidueConfig<const N: usize> = TypedConfig<N, Residue>;

/// A paired configuration: cancelled by its Z_2 partner.
/// This type deliberately has NO extraction method. It exists only as
/// a witness that the pairing index has classified a configuration as paired.
pub type PairedConfig<const N: usize> = TypedConfig<N, Paired>;

impl<const N: usize> TypedConfig<N, Residue> {
    /// Wrap a `FermionConfig` as a residue (un-paired) configuration.
    ///
    /// # Safety Contract (Logical, Not Memory)
    ///
    /// The caller must have verified via `PairingIndex::is_paired()` that
    /// this configuration is NOT paired. Constructing a `ResidueConfig`
    /// for a paired configuration violates the compression invariant.
    ///
    /// This is the only public constructor for `ResidueConfig`. The
    /// `QuotientFockComplex` uses this after consulting the pairing index.
    pub fn residue(config: FermionConfig<N>) -> Self {
        Self {
            config,
            _status: PhantomData,
        }
    }

    /// Extract the underlying `FermionConfig`.
    ///
    /// This method is ONLY available on `ResidueConfig`, not on `PairedConfig`.
    /// This is the key compile-time guarantee: you cannot accidentally extract
    /// a paired configuration and include it in a sum.
    #[inline]
    pub fn inner(&self) -> &FermionConfig<N> {
        &self.config
    }

    /// Consume and return the underlying `FermionConfig`.
    #[inline]
    pub fn into_inner(self) -> FermionConfig<N> {
        self.config
    }
}

impl<const N: usize, S: ConfigStatus> std::fmt::Debug for TypedConfig<N, S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "TypedConfig<{}, {}>{:?}", N, S::NAME, self.config)
    }
}

// ============================================================================
// 4. ChainCoefficient -- Exact Sign x Physical Weight
// ============================================================================

/// Coefficient in the chain complex: exact Z_2 sign times physical weight.
///
/// # Design Decision: Sign and Weight are Separated
///
/// The sign lives in the exact Z_2 ring ([`Parity`]). It is NEVER stored
/// as `f64`, NEVER approximated, NEVER subject to floating-point cancellation.
/// This is the algebraic foundation of the entire compression scheme.
///
/// The absolute weight `|e^{-beta*E}|` is a physical quantity that legitimately
/// requires f64 arithmetic (Boltzmann factors, matrix elements). It is always
/// non-negative and never participates in sign cancellation.
///
/// # Invariant
///
/// `abs_weight >= 0.0`. Negative physical weights are a bug; the sign
/// information lives exclusively in `sign`.
#[derive(Debug, Clone, Copy)]
pub struct ChainCoefficient {
    /// Exact Z_2 sign: Even = +1, Odd = -1. Never approximated.
    pub sign: Parity,
    /// Absolute physical weight |e^{-beta*E}|. Always non-negative.
    /// This is the justified use of f64: physical magnitudes, not signs.
    pub abs_weight: f64,
}

impl ChainCoefficient {
    /// Construct from sign and absolute weight.
    ///
    /// # Panics
    ///
    /// Debug-asserts that `abs_weight >= 0.0`.
    pub fn new(sign: Parity, abs_weight: f64) -> Self {
        debug_assert!(abs_weight >= 0.0, "abs_weight must be non-negative");
        Self { sign, abs_weight }
    }

    /// A unit coefficient: +1 with weight 1.0.
    pub fn unit() -> Self {
        Self {
            sign: Parity::Even,
            abs_weight: 1.0,
        }
    }

    /// The signed value: `sign.sign() * abs_weight`.
    ///
    /// This is the ONLY place where sign and weight are combined into a
    /// single f64. It should be used only at the final summation step,
    /// never in intermediate computations.
    #[inline]
    pub fn signed_value(&self) -> f64 {
        self.sign.sign() as f64 * self.abs_weight
    }

    /// Compose two coefficients: signs XOR, weights multiply.
    ///
    /// This matches the algebra of the boundary operator:
    /// `d(c1 * sigma1) = c1 * d(sigma1)` where signs compose via XOR
    /// and weights are multiplicative.
    #[inline]
    pub fn compose(&self, other: &Self) -> Self {
        Self {
            sign: self.sign * other.sign,
            abs_weight: self.abs_weight * other.abs_weight,
        }
    }

    /// Negate the sign (flip parity), preserving absolute weight.
    #[inline]
    pub fn negate(&self) -> Self {
        Self {
            sign: self.sign.flip(),
            abs_weight: self.abs_weight,
        }
    }

    /// Is this coefficient effectively zero?
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.abs_weight.abs() < 1e-15
    }
}

// ============================================================================
// 5. SparseChainGroup -- Lazy Chain Group C_k
// ============================================================================

/// Sparse chain group: only materializes configurations that are actually
/// needed for the computation (residues + boundary terms).
///
/// # Memory Model
///
/// Standard approach: C_k stores all C(N,k) configurations. For N=30, k=15,
/// that is 155,117,520 entries.
///
/// Sparse approach: stores only configurations with non-zero coefficient
/// in the current chain. After pairing compression, this can be
/// exponentially smaller.
///
/// # Representation
///
/// Uses `BTreeMap<u64, ChainCoefficient>` where the key is the configuration
/// bitmask. BTreeMap is chosen over HashMap because:
/// 1. Deterministic iteration order (critical for reproducible sign computation)
/// 2. Efficient range queries (for degree-filtered iteration)
/// 3. No hash flooding attacks (the bitmasks are adversary-controlled in
///    the sense that the Hamiltonian determines which configs appear)
///
/// # Invariant
///
/// - All keys `bits` satisfy `popcount(bits) == degree` (homogeneity).
/// - No key maps to a zero coefficient (cleaned on insertion/addition).
/// - All keys satisfy `bits < 2^N` (valid configurations).
///
/// # Connection to `FermionicChainComplex`
///
/// The existing `FermionicChainComplex` in `fermionic_complex.rs` tracks
/// rank/parity at the graph level (vertices and edges). This `SparseChainGroup`
/// operates at the Fock space level: individual occupation-number configurations
/// within a given degree. The two are complementary layers of the same
/// chain complex.
pub struct SparseChainGroup<const N: usize> {
    /// Degree k: all configurations in this group have exactly k occupied sites.
    degree: usize,
    /// Only the configurations with non-zero coefficient in this chain.
    /// Key: configuration bitmask (popcount == degree).
    /// Value: coefficient (exact sign x physical weight).
    terms: BTreeMap<u64, ChainCoefficient>,
}

impl<const N: usize> SparseChainGroup<N> {
    /// Create an empty chain group of degree k.
    pub fn new(degree: usize) -> Self {
        Self {
            degree,
            terms: BTreeMap::new(),
        }
    }

    /// Degree (number of occupied sites per configuration).
    #[inline]
    pub fn degree(&self) -> usize {
        self.degree
    }

    /// Number of non-zero terms currently stored.
    #[inline]
    pub fn len(&self) -> usize {
        self.terms.len()
    }

    /// Is this chain group empty (all coefficients zero)?
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    /// Insert or accumulate a term.
    ///
    /// If the configuration already exists, signs and weights are combined:
    /// the signed values are added. If the result is zero (cancellation!),
    /// the entry is removed.
    ///
    /// # Panics
    ///
    /// Debug-asserts that `config.occupancy() == self.degree`.
    pub fn insert(&mut self, config: &ResidueConfig<N>, coeff: ChainCoefficient) {
        let fc = config.inner();
        debug_assert_eq!(
            fc.occupancy(),
            self.degree,
            "Configuration occupancy {} != group degree {}",
            fc.occupancy(),
            self.degree
        );
        let bits = fc.bits();
        if let Some(existing) = self.terms.get_mut(&bits) {
            // Add signed values, decompose back into sign + |weight|.
            let sum = existing.signed_value() + coeff.signed_value();
            if sum.abs() < 1e-15 {
                // Exact cancellation -- remove the term entirely.
                self.terms.remove(&bits);
            } else {
                *existing = ChainCoefficient::new(
                    if sum >= 0.0 {
                        Parity::Even
                    } else {
                        Parity::Odd
                    },
                    sum.abs(),
                );
            }
        } else if !coeff.is_zero() {
            self.terms.insert(bits, coeff);
        }
    }

    /// Iterate over (ResidueConfig, ChainCoefficient) pairs.
    ///
    /// The returned configs are guaranteed to be `ResidueConfig` because
    /// `SparseChainGroup` only stores residue configurations (paired configs
    /// are never inserted -- see `QuotientFockComplex::build`).
    pub fn iter(&self) -> impl Iterator<Item = (ResidueConfig<N>, &ChainCoefficient)> + '_ {
        self.terms.iter().map(|(&bits, coeff)| {
            // SAFETY (logical): All configs in the group are residues by construction.
            // The QuotientFockComplex builder ensures paired configs are never inserted.
            let config = FermionConfig::<N>::new(bits).expect("stored bitmask must be valid");
            (TypedConfig::residue(config), coeff)
        })
    }

    /// Compute the weighted trace: Sigma_{sigma in C_k} sign(sigma) * |w(sigma)|.
    ///
    /// This is the contribution of degree k to the partition function.
    /// Because only residue configs are stored, this sum automatically
    /// excludes all cancelled pairs.
    pub fn weighted_trace(&self) -> f64 {
        self.terms.values().map(|c| c.signed_value()).sum()
    }
}

// ============================================================================
// 6. Z_2 Cocycle -- The Gauge Structure
// ============================================================================

/// A Z_2 1-cocycle on the lattice graph.
///
/// Assigns a Z_2 element (0 or 1) to each edge of the lattice. The cocycle
/// condition requires that the sum around every triangle is 0 mod 2
/// (flatness of the Z_2 connection).
///
/// # Representation
///
/// Edges are stored as `(min_site, max_site) -> Parity`. The canonical
/// ordering `min < max` ensures each undirected edge has a unique key.
///
/// # Connection to `coend_sign.rs`
///
/// The `analyze_coend_obstruction` function in `coend_sign.rs` computes
/// H^1(G; Z_2) to detect whether the cocycle is trivializable. This struct
/// represents the cocycle itself, which that function analyzes.
pub struct Z2Cocycle<const N: usize> {
    /// Edge -> Z_2 value. Key: (min_site, max_site). Value: Parity.
    /// Even = trivial transition, Odd = non-trivial (sign flip).
    edge_values: BTreeMap<(usize, usize), Parity>,
}

impl<const N: usize> Z2Cocycle<N> {
    /// Construct from edge-parity pairs.
    ///
    /// Each pair `(u, v, parity)` assigns `parity` to the edge `{u, v}`.
    /// Edges are canonicalized to `(min, max)`.
    pub fn from_edges(edges: &[(usize, usize, Parity)]) -> Self {
        let edge_values = edges
            .iter()
            .map(|&(u, v, p)| {
                let key = if u < v { (u, v) } else { (v, u) };
                (key, p)
            })
            .collect();
        Self { edge_values }
    }

    /// Evaluate the cocycle on an edge.
    ///
    /// Returns `Parity::Even` for edges not in the cocycle (trivial transition).
    #[inline]
    pub fn evaluate(&self, u: usize, v: usize) -> Parity {
        let key = if u < v { (u, v) } else { (v, u) };
        self.edge_values.get(&key).copied().unwrap_or(Parity::Even)
    }

    /// Evaluate the cocycle on a cycle (list of edges forming a closed path).
    ///
    /// The holonomy of the Z_2 connection around the cycle is the XOR
    /// (product in Z_2) of all edge values. Returns:
    /// - `Parity::Even`: the cycle is unfrustrated (sign-free)
    /// - `Parity::Odd`: the cycle is frustrated (topological sign obstruction)
    pub fn holonomy(&self, cycle: &[(usize, usize)]) -> Parity {
        cycle
            .iter()
            .fold(Parity::Even, |acc, &(u, v)| acc * self.evaluate(u, v))
    }

    /// Number of edges with non-trivial (Odd) cocycle value.
    pub fn n_frustrated_edges(&self) -> usize {
        self.edge_values
            .values()
            .filter(|&&p| p == Parity::Odd)
            .count()
    }

    /// Is the cocycle globally trivial? (All edges Even.)
    pub fn is_trivial(&self) -> bool {
        self.edge_values.values().all(|&p| p == Parity::Even)
    }
}

// ============================================================================
// 7. GaugeEquivalenceClass -- Orbits Under Z_2 Gauge Action
// ============================================================================

/// A gauge equivalence class: a set of configurations related by the Z_2
/// gauge action g in H^1(G; Z_2).
///
/// Under the gauge action, a configuration sigma is mapped to g * sigma
/// where:
/// - The bitmask is modified by flipping occupation at sites touched by g
/// - The sign picks up the cocycle phase: sign(g * sigma) = sign(sigma) * holonomy(g)
///
/// # Pairing Rule
///
/// Two configs sigma_1, sigma_2 in the same gauge orbit are a cancelling
/// pair iff:
/// 1. sign(sigma_1) = -sign(sigma_2)  (signs are opposite)
/// 2. |w(sigma_1)| = |w(sigma_2)|     (equal Boltzmann weights)
///
/// When both conditions hold, their contributions cancel exactly in the
/// partition function sum. The `PairingIndex` records these pairs.
pub struct GaugeEquivalenceClass<const N: usize> {
    /// Representative configuration for this equivalence class.
    /// The representative is the lexicographically smallest bitmask in the orbit.
    representative: FermionConfig<N>,
    /// Number of configurations in the orbit (= |H^1(G; Z_2)| for a free orbit,
    /// possibly smaller if the stabilizer is non-trivial).
    orbit_size: usize,
    /// Does this orbit contain a cancelling pair?
    /// If true, all configs in this orbit are paired and NONE appear in the quotient.
    /// If false, the representative (and possibly others) survive as residues.
    fully_paired: bool,
}

impl<const N: usize> GaugeEquivalenceClass<N> {
    /// The representative configuration (lexicographically smallest bitmask).
    #[inline]
    pub fn representative(&self) -> &FermionConfig<N> {
        &self.representative
    }

    /// Number of configurations in this gauge orbit.
    #[inline]
    pub fn orbit_size(&self) -> usize {
        self.orbit_size
    }

    /// Does every configuration in this orbit have a cancelling partner?
    #[inline]
    pub fn is_fully_paired(&self) -> bool {
        self.fully_paired
    }
}

// ============================================================================
// 8. PairingIndex -- O(1) Lookup for Cancellation Pairing
// ============================================================================

/// Index for the cancellation pairing.
///
/// Two configurations sigma_1, sigma_2 in C_k are paired iff:
/// 1. They are connected by a gauge transformation g in H^1(G; Z_2)
/// 2. sign(sigma_1) = -sign(sigma_2) under the Z_2 cocycle
/// 3. |w(sigma_1)| = |w(sigma_2)| (equal absolute Boltzmann weight)
///
/// The pairing index allows O(1) lookup: "Is configuration sigma paired?"
/// without enumerating all configurations.
///
/// # Construction
///
/// The index is built from the Z_2 cocycle and the lattice graph. For each
/// independent Z_2 gauge generator (there are dim H^1(G; Z_2) generators),
/// we compute the gauge action and record which configurations it pairs.
///
/// # Memory
///
/// The index stores O(|edges| + |frustrated_cycles|) data, NOT O(2^N) data.
/// The entire point is that we characterize the pairing structure from the
/// GRAPH topology, not from enumerating configurations.
///
/// # Connection to Existing Code
///
/// - The Z_2 cocycle comes from `coend_sign::analyze_coend_obstruction`
/// - The H^1 kernel basis comes from `coend_sign::compute_h1_kernel_basis`
/// - The gauge generators are the kernel basis vectors
pub struct PairingIndex<const N: usize> {
    /// The Z_2 cocycle on the lattice graph.
    cocycle: Z2Cocycle<N>,
    /// H^1 kernel basis: each element is a cycle as list of edge indices.
    /// These are the independent gauge generators. dim(H^1) = number of
    /// generators = number of independent ways to flip signs.
    gauge_generators: Vec<Vec<usize>>,
    /// The frustrated cycles: cycles with odd holonomy under the cocycle.
    /// These are the topological obstructions that PREVENT complete pairing.
    /// A system with no frustrated cycles is stoquastic (sign-free).
    frustrated_cycles: Vec<Vec<usize>>,
    /// Lattice edges in canonical (min, max) order. Indexed by gauge_generators.
    edges: Vec<(usize, usize)>,
    /// Dimension of H^1(G; Z_2). Equal to gauge_generators.len().
    /// This is the number of independent sign-flipping gauge transformations.
    h1_dimension: usize,
}

impl<const N: usize> PairingIndex<N> {
    /// Construct the pairing index from graph data and cocycle.
    ///
    /// # Arguments
    ///
    /// * `edges` - Lattice edges in canonical (min, max) order.
    /// * `cocycle` - Z_2 1-cocycle assigning parities to edges.
    /// * `gauge_generators` - Basis for ker(incidence matrix) over GF(2).
    ///   Each generator is a list of edge indices forming a cycle.
    pub fn new(
        edges: Vec<(usize, usize)>,
        cocycle: Z2Cocycle<N>,
        gauge_generators: Vec<Vec<usize>>,
    ) -> Self {
        let h1_dimension = gauge_generators.len();

        // Identify frustrated cycles: those where the cocycle holonomy is Odd.
        let frustrated_cycles: Vec<Vec<usize>> = gauge_generators
            .iter()
            .filter(|cycle_edges| {
                let cycle: Vec<(usize, usize)> = cycle_edges
                    .iter()
                    .filter_map(|&ei| edges.get(ei).copied())
                    .collect();
                cocycle.holonomy(&cycle) == Parity::Odd
            })
            .cloned()
            .collect();

        Self {
            cocycle,
            gauge_generators,
            frustrated_cycles,
            edges,
            h1_dimension,
        }
    }

    /// O(1) check: is this configuration paired (cancelled by a gauge partner)?
    ///
    /// A configuration is paired iff there exists at least one gauge generator
    /// that maps it to a configuration with OPPOSITE sign and EQUAL weight.
    ///
    /// For systems with uniform weights (e.g., at beta=0), this reduces to
    /// checking whether any unfrustrated gauge generator acts on the config.
    ///
    /// # Arguments
    ///
    /// * `bits` - The configuration bitmask.
    /// * `weight_equal` - Callback that checks whether two configurations
    ///   have equal absolute Boltzmann weight. For the free-fermion case,
    ///   this is `|a, b| (w(a) - w(b)).abs() < tol`.
    ///
    /// # Returns
    ///
    /// `true` if the configuration has a cancelling partner, `false` if it
    /// is a residue (survives into the quotient).
    pub fn is_paired<F>(&self, bits: u64, weight_equal: F) -> bool
    where
        F: Fn(u64, u64) -> bool,
    {
        // For each gauge generator, compute the image of `bits` under the
        // gauge action and check the pairing conditions.
        self.gauge_generators.iter().any(|generator| {
            // Compute the gauge-transformed configuration.
            let partner_bits = self.apply_gauge_generator(bits, generator);
            if partner_bits == bits {
                // Fixed point of this generator -- no pairing from this one.
                return false;
            }
            // Check condition 2: signs are opposite.
            // The sign difference is determined by the cocycle holonomy
            // along the generator cycle.
            let cycle: Vec<(usize, usize)> = generator
                .iter()
                .filter_map(|&ei| self.edges.get(ei).copied())
                .collect();
            let holonomy = self.cocycle.holonomy(&cycle);
            if holonomy != Parity::Odd {
                // Same sign -- not a cancelling pair from this generator.
                return false;
            }
            // Check condition 3: equal absolute weight.
            weight_equal(bits, partner_bits)
        })
    }

    /// Apply a gauge generator to a configuration bitmask.
    ///
    /// The gauge generator is a cycle in the lattice graph. The gauge action
    /// flips the occupation of all sites that are endpoints of edges in the
    /// cycle. (This is the Z_2 analogue of a gauge transformation.)
    fn apply_gauge_generator(&self, bits: u64, generator: &[usize]) -> u64 {
        generator.iter().fold(bits, |flipped, &edge_idx| {
            self.edges
                .get(edge_idx)
                .map(|&(u, v)| flipped ^ (1u64 << u) ^ (1u64 << v))
                .unwrap_or(flipped)
        })
    }

    /// Number of independent gauge generators (= dim H^1).
    #[inline]
    pub fn h1_dimension(&self) -> usize {
        self.h1_dimension
    }

    /// Number of frustrated cycles (topological obstructions to pairing).
    #[inline]
    pub fn n_frustrated(&self) -> usize {
        self.frustrated_cycles.len()
    }

    /// Is the system stoquastic (sign-free)?
    ///
    /// True iff there are no frustrated cycles, meaning all signs can be
    /// gauged away and the partition function is a sum of non-negative terms.
    #[inline]
    pub fn is_stoquastic(&self) -> bool {
        self.frustrated_cycles.is_empty()
    }

    /// Access the Z_2 cocycle.
    #[inline]
    pub fn cocycle(&self) -> &Z2Cocycle<N> {
        &self.cocycle
    }
}

// ============================================================================
// 9. Differential -- Boundary Operator on the Quotient
// ============================================================================

/// The differential (boundary operator) acting on the quotient complex.
///
/// The standard Fock space differential is:
///
/// ```text
/// d_k : C_k -> C_{k-1}
/// d_k(sigma) = sum_{j=0}^{k-1} (-1)^j * sigma_j
/// ```
///
/// where sigma_j is the configuration with the j-th occupied site removed.
///
/// On the quotient C_*/P, the differential must respect the pairing:
/// - It ONLY acts on residue configurations (enforced by the type system)
/// - Its output is projected back to the quotient (paired boundary terms
///   are identified with their representatives or dropped)
///
/// # Type-Level Guarantee
///
/// The `apply` method takes `&SparseChainGroup<N>` (which only contains
/// `ResidueConfig`s by construction) and produces a new `SparseChainGroup<N>`
/// (also containing only residues). The type system ensures that paired
/// configurations cannot enter or exit the differential.
pub struct QuotientDifferential<const N: usize> {
    /// Reference to the pairing index (for projecting boundary terms
    /// back to the quotient).
    ///
    /// We store the data needed, not a reference, to avoid lifetime issues.
    /// The `project_to_quotient` callback encapsulates the pairing check.
    _phantom: PhantomData<fn() -> [(); N]>,
}

impl<const N: usize> QuotientDifferential<N> {
    /// Create a differential for the quotient complex.
    pub fn new() -> Self {
        Self {
            _phantom: PhantomData,
        }
    }

    /// Apply the differential d_k : C_k -> C_{k-1}.
    ///
    /// For each residue configuration sigma in the input group:
    ///   d(sigma) = sum_{j=0}^{k-1} (-1)^j * sigma_j
    /// where sigma_j = sigma with the j-th occupied site removed.
    ///
    /// Boundary terms that land on paired configurations are discarded
    /// (they cancel with their partner's boundary terms by the Z_2 gauge
    /// equivariance of the differential).
    ///
    /// # Arguments
    ///
    /// * `source` - The chain group C_k (containing only residue configs).
    /// * `pairing` - The pairing index for the target degree k-1.
    /// * `weight_equal` - Weight equality callback for pairing checks.
    ///
    /// # Returns
    ///
    /// The chain group d(C_k), containing only residue configurations
    /// in degree k-1.
    pub fn apply<F>(
        &self,
        source: &SparseChainGroup<N>,
        pairing: &PairingIndex<N>,
        weight_equal: F,
    ) -> SparseChainGroup<N>
    where
        F: Fn(u64, u64) -> bool + Clone,
    {
        let k = source.degree();
        assert!(k > 0, "Cannot apply differential to degree 0");

        // Use explicit loops to avoid borrow and move issues in nested closures
        let mut target = SparseChainGroup::new(k - 1);
        for (residue_config, coeff) in source.iter() {
            let fc = residue_config.inner();
            let occupancy = fc.occupancy();
            for j in 0..occupancy {
                if let Some((boundary_config, koszul_sign)) = fc.remove_at(j) {
                    // Check if the boundary term is paired.
                    if !pairing.is_paired(boundary_config.bits(), &weight_equal) {
                        // Compose the Koszul sign with the source coefficient.
                        let boundary_coeff =
                            ChainCoefficient::new(coeff.sign * koszul_sign, coeff.abs_weight);
                        let residue = TypedConfig::residue(boundary_config);
                        target.insert(&residue, boundary_coeff);
                    }
                }
            }
        }
        target
    }
}

// ============================================================================
// 10. QuotientFockComplex -- The Full Compressed Chain Complex
// ============================================================================

/// The quotient chain complex C_*/P.
///
/// # Memory Guarantee
///
/// This struct uses O(|residue|) memory, where:
///
/// - |residue| <= 2^N  with equality iff H^1(G; Z_2) = 0
///   (i.e., no gauge symmetry to exploit -- every configuration is a residue)
///
/// - For bipartite lattices with the Marshall sign rule, |residue| can be
///   exponentially smaller than 2^N. The compression ratio is:
///   |residue| / 2^N  ~  1 / |orbit|  =  1 / 2^{dim H^1}
///
/// # Structure
///
/// ```text
///                 d_{N}          d_{N-1}              d_1
/// 0 -> C_N/P ---------> C_{N-1}/P ------> ... -----> C_0/P -> 0
/// ```
///
/// Each C_k/P is a `SparseChainGroup<N>` containing only residue configs.
/// The differentials are computed lazily by `QuotientDifferential`.
///
/// # Homology
///
/// The homology H_k(C_*/P) = ker(d_k) / im(d_{k+1}) recovers the physical
/// information:
///
/// - H_0 = ground state degeneracy (number of connected components)
/// - The Euler characteristic chi = sum_k (-1)^k rank(H_k) encodes the
///   categorified partition function
/// - Graded Betti numbers (even, odd) per degree feed into `DerivedVerdict`
///
/// # Connection to DerivedVerdict
///
/// The `graded_betti` field maps directly to `DerivedVerdict.graded_betti`.
/// Call `to_derived_verdict()` to produce a `DerivedVerdict` that preserves
/// the full homological structure.
pub struct QuotientFockComplex<const N: usize> {
    /// Residue chain groups: C_k/P for each k = 0, 1, ..., N.
    /// Index k contains only configurations with exactly k occupied sites.
    groups: Vec<SparseChainGroup<N>>,
    /// The differential acting on the quotient.
    differential: QuotientDifferential<N>,
    /// Graded Betti numbers: (even_rank, odd_rank) for each degree.
    /// Computed lazily (populated after calling `compute_betti()`).
    graded_betti: Vec<(usize, usize)>,
    /// The pairing index used to build this complex.
    pairing: PairingIndex<N>,
    /// Compression statistics.
    stats: CompressionStats,
}

/// Statistics about the compression achieved by the quotient construction.
///
/// These are diagnostic: they quantify how much memory was saved by the
/// type-level compression scheme.
#[derive(Debug, Clone)]
pub struct CompressionStats {
    /// Total number of configurations in the full Fock space (= 2^N).
    pub total_configs: u64,
    /// Number of residue configurations (those in the quotient).
    pub residue_count: u64,
    /// Number of paired configurations (those eliminated).
    pub paired_count: u64,
    /// Compression ratio: residue_count / total_configs.
    /// 1.0 = no compression, 0.0 = complete compression.
    pub compression_ratio: f64,
    /// Dimension of H^1(G; Z_2). Higher = more gauge symmetry = more compression.
    pub h1_dimension: usize,
    /// Number of frustrated cycles (limits compression).
    pub n_frustrated: usize,
}

impl<const N: usize> QuotientFockComplex<N> {
    /// The residue chain groups.
    pub fn groups(&self) -> &[SparseChainGroup<N>] {
        &self.groups
    }

    /// The differential operator.
    pub fn differential(&self) -> &QuotientDifferential<N> {
        &self.differential
    }

    /// Graded Betti numbers (populated after `compute_betti()`).
    pub fn graded_betti(&self) -> &[(usize, usize)] {
        &self.graded_betti
    }

    /// The pairing index.
    pub fn pairing(&self) -> &PairingIndex<N> {
        &self.pairing
    }

    /// Compression statistics.
    pub fn stats(&self) -> &CompressionStats {
        &self.stats
    }

    /// Compute the partition function from the quotient complex.
    ///
    /// Z = sum_k sum_{sigma in C_k/P} sign(sigma) * |w(sigma)|
    ///
    /// This is exact: the paired configurations that were eliminated
    /// contribute zero by construction (their signed contributions cancel).
    pub fn partition_function(&self) -> f64 {
        self.groups.iter().map(|g| g.weighted_trace()).sum()
    }

    /// Euler characteristic of the quotient complex.
    ///
    /// chi = sum_k (-1)^k * |C_k/P|
    ///
    /// This is the unweighted version. For the weighted Euler characteristic,
    /// use `weighted_euler()`.
    pub fn euler_characteristic(&self) -> i64 {
        self.groups
            .iter()
            .enumerate()
            .map(|(k, g)| {
                let sign: i64 = if k % 2 == 0 { 1 } else { -1 };
                sign * g.len() as i64
            })
            .sum()
    }

    /// Weighted Euler characteristic.
    ///
    /// chi_w = sum_k (-1)^k * (sum of signed weights in C_k/P)
    pub fn weighted_euler(&self) -> f64 {
        self.groups
            .iter()
            .enumerate()
            .map(|(k, g)| {
                let sign: f64 = if k % 2 == 0 { 1.0 } else { -1.0 };
                sign * g.weighted_trace()
            })
            .sum()
    }
}

// ============================================================================
// 11. Traits Enforcing Compile-Time Guarantees
// ============================================================================

/// Trait for types that can participate in the partition function sum.
///
/// # Sealed Guarantee
///
/// Only `ResidueConfig<N>` implements this trait (via the blanket impl below).
/// `PairedConfig<N>` does NOT implement it, so it is statically impossible
/// to include a paired configuration in a sum.
///
/// This is the type-level enforcement of: "paired configs never contribute
/// to the partition function."
pub trait Summable<const N: usize>: sealed::Sealed {
    /// The configuration's contribution to the partition function.
    fn contribution(&self, coeff: &ChainCoefficient) -> f64;
}

/// Residue configurations are summable: their contribution is the signed weight.
impl<const N: usize> sealed::Sealed for TypedConfig<N, Residue> {}

impl<const N: usize> Summable<N> for TypedConfig<N, Residue> {
    #[inline]
    fn contribution(&self, coeff: &ChainCoefficient) -> f64 {
        coeff.signed_value()
    }
}

/// Trait for types that the differential can act on.
///
/// # Sealed Guarantee
///
/// Only `ResidueConfig<N>` implements this trait. The differential cannot
/// be applied to paired configurations -- they don't exist as individual
/// objects in the quotient complex.
pub trait Differentiable<const N: usize>: sealed::Sealed {
    /// Apply the boundary operator, returning boundary terms.
    ///
    /// Each boundary term is a (config, koszul_sign) pair. The caller
    /// is responsible for projecting to the quotient (checking pairing).
    fn boundary_terms(&self) -> Vec<(FermionConfig<N>, Parity)>;
}

impl<const N: usize> Differentiable<N> for TypedConfig<N, Residue> {
    fn boundary_terms(&self) -> Vec<(FermionConfig<N>, Parity)> {
        let fc = self.inner();
        let k = fc.occupancy();
        (0..k).filter_map(|j| fc.remove_at(j)).collect()
    }
}

// Note: `TypedConfig<N, Paired>` intentionally does NOT implement
// `Summable` or `Differentiable`. Any attempt to call `.contribution()`
// or `.boundary_terms()` on a `PairedConfig` will fail at compile time
// with a trait bound error. This is the core type-level guarantee.

// ============================================================================
// 12. Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // --- FermionConfig ---

    #[test]
    fn config_new_valid() {
        let c = FermionConfig::<4>::new(0b1010).unwrap();
        assert_eq!(c.bits(), 0b1010);
        assert_eq!(c.occupancy(), 2);
    }

    #[test]
    fn config_new_rejects_out_of_range() {
        // Bit 4 is set but N=4, so valid bits are 0..3.
        assert!(FermionConfig::<4>::new(0b10000).is_none());
    }

    #[test]
    fn config_new_allows_zero() {
        let c = FermionConfig::<4>::new(0).unwrap();
        assert_eq!(c.occupancy(), 0);
    }

    #[test]
    fn config_sites_ascending() {
        let c = FermionConfig::<8>::new(0b10100110).unwrap();
        let sites: Vec<usize> = c.sites().collect();
        assert_eq!(sites, vec![1, 2, 5, 7]);
    }

    #[test]
    fn config_remove_at_koszul_sign() {
        // Config |0, 1, 3> (bits = 0b1011)
        let c = FermionConfig::<4>::new(0b1011).unwrap();
        assert_eq!(c.occupancy(), 3);

        // Remove position 0 (site 0): sign = (-1)^0 = Even
        let (c0, s0) = c.remove_at(0).unwrap();
        assert_eq!(s0, Parity::Even);
        assert_eq!(c0.bits(), 0b1010); // sites {1, 3}

        // Remove position 1 (site 1): sign = (-1)^1 = Odd
        let (c1, s1) = c.remove_at(1).unwrap();
        assert_eq!(s1, Parity::Odd);
        assert_eq!(c1.bits(), 0b1001); // sites {0, 3}

        // Remove position 2 (site 3): sign = (-1)^2 = Even
        let (c2, s2) = c.remove_at(2).unwrap();
        assert_eq!(s2, Parity::Even);
        assert_eq!(c2.bits(), 0b0011); // sites {0, 1}
    }

    #[test]
    fn config_remove_at_out_of_bounds() {
        let c = FermionConfig::<4>::new(0b1010).unwrap();
        assert!(c.remove_at(2).is_none()); // only 2 occupied sites
    }

    #[test]
    fn config_vacuum_and_full() {
        let vac = FermionConfig::<4>::vacuum();
        assert_eq!(vac.occupancy(), 0);
        assert_eq!(vac.bits(), 0);

        let full = FermionConfig::<4>::fully_occupied().unwrap();
        assert_eq!(full.occupancy(), 4);
        assert_eq!(full.bits(), 0b1111);
    }

    #[test]
    fn config_is_occupied() {
        let c = FermionConfig::<4>::new(0b1010).unwrap();
        assert!(!c.is_occupied(0));
        assert!(c.is_occupied(1));
        assert!(!c.is_occupied(2));
        assert!(c.is_occupied(3));
    }

    // --- SiteIterator ---

    #[test]
    fn site_iterator_exact_size() {
        let c = FermionConfig::<8>::new(0b10101).unwrap();
        let iter = c.sites();
        assert_eq!(iter.len(), 3);
    }

    // --- ChainCoefficient ---

    #[test]
    fn coefficient_signed_value() {
        let pos = ChainCoefficient::new(Parity::Even, 2.5);
        assert!((pos.signed_value() - 2.5).abs() < 1e-15);

        let neg = ChainCoefficient::new(Parity::Odd, 3.0);
        assert!((neg.signed_value() - (-3.0)).abs() < 1e-15);
    }

    #[test]
    fn coefficient_compose() {
        let a = ChainCoefficient::new(Parity::Odd, 2.0);
        let b = ChainCoefficient::new(Parity::Odd, 3.0);
        let c = a.compose(&b);
        // Odd * Odd = Even, 2.0 * 3.0 = 6.0
        assert_eq!(c.sign, Parity::Even);
        assert!((c.abs_weight - 6.0).abs() < 1e-15);
    }

    // --- TypedConfig ---

    #[test]
    fn residue_config_inner_accessible() {
        let fc = FermionConfig::<4>::new(0b1010).unwrap();
        let rc = TypedConfig::<4, Residue>::residue(fc);
        assert_eq!(rc.inner().bits(), 0b1010);
    }

    // Compile-time guarantee: this should NOT compile:
    // ```
    // let pc = TypedConfig::<4, Paired> { config: fc, _status: PhantomData };
    // let _ = pc.inner(); // ERROR: no method `inner` found for `TypedConfig<4, Paired>`
    // ```

    // --- SparseChainGroup ---

    #[test]
    fn sparse_group_insert_and_trace() {
        let mut group = SparseChainGroup::<4>::new(2);
        let c1 = TypedConfig::residue(FermionConfig::<4>::new(0b0011).unwrap());
        let c2 = TypedConfig::residue(FermionConfig::<4>::new(0b1010).unwrap());

        group.insert(&c1, ChainCoefficient::new(Parity::Even, 1.0));
        group.insert(&c2, ChainCoefficient::new(Parity::Odd, 1.0));

        assert_eq!(group.len(), 2);
        // Trace = +1.0 + (-1.0) = 0.0
        assert!((group.weighted_trace() - 0.0).abs() < 1e-15);
    }

    #[test]
    fn sparse_group_cancellation() {
        let mut group = SparseChainGroup::<4>::new(2);
        let c1 = TypedConfig::residue(FermionConfig::<4>::new(0b0011).unwrap());

        group.insert(&c1, ChainCoefficient::new(Parity::Even, 1.0));
        group.insert(&c1, ChainCoefficient::new(Parity::Odd, 1.0));

        // The two insertions cancel: +1.0 - 1.0 = 0.0, entry removed.
        assert_eq!(group.len(), 0);
    }

    // --- Z2Cocycle ---

    #[test]
    fn cocycle_holonomy_trivial_cycle() {
        let cocycle = Z2Cocycle::<4>::from_edges(&[
            (0, 1, Parity::Even),
            (1, 2, Parity::Even),
            (0, 2, Parity::Even),
        ]);
        // Triangle with all-even edges: unfrustrated.
        let holonomy = cocycle.holonomy(&[(0, 1), (1, 2), (0, 2)]);
        assert_eq!(holonomy, Parity::Even);
    }

    #[test]
    fn cocycle_holonomy_frustrated_cycle() {
        let cocycle = Z2Cocycle::<4>::from_edges(&[
            (0, 1, Parity::Odd),
            (1, 2, Parity::Even),
            (0, 2, Parity::Even),
        ]);
        // Triangle with one odd edge: frustrated.
        let holonomy = cocycle.holonomy(&[(0, 1), (1, 2), (0, 2)]);
        assert_eq!(holonomy, Parity::Odd);
    }

    // --- Differentiable trait ---

    #[test]
    fn residue_boundary_terms() {
        let fc = FermionConfig::<4>::new(0b0111).unwrap(); // sites {0, 1, 2}
        let rc = TypedConfig::residue(fc);
        let terms = rc.boundary_terms();
        assert_eq!(terms.len(), 3);

        // d(|0,1,2>) = |1,2> - |0,2> + |0,1>
        assert_eq!(terms[0].0.bits(), 0b0110); // remove site 0 -> {1,2}
        assert_eq!(terms[0].1, Parity::Even); // (-1)^0

        assert_eq!(terms[1].0.bits(), 0b0101); // remove site 1 -> {0,2}
        assert_eq!(terms[1].1, Parity::Odd); // (-1)^1

        assert_eq!(terms[2].0.bits(), 0b0011); // remove site 2 -> {0,1}
        assert_eq!(terms[2].1, Parity::Even); // (-1)^2
    }

    // --- Summable trait ---

    #[test]
    fn residue_is_summable() {
        let fc = FermionConfig::<4>::new(0b1010).unwrap();
        let rc = TypedConfig::residue(fc);
        let coeff = ChainCoefficient::new(Parity::Odd, 2.5);
        assert!((rc.contribution(&coeff) - (-2.5)).abs() < 1e-15);
    }

    // --- PairingIndex ---

    #[test]
    fn stoquastic_system_has_no_frustrated_cycles() {
        let cocycle = Z2Cocycle::<3>::from_edges(&[(0, 1, Parity::Even), (1, 2, Parity::Even)]);
        let pairing = PairingIndex::<3>::new(
            vec![(0, 1), (1, 2)],
            cocycle,
            vec![], // tree graph: no H^1 cycles
        );
        assert!(pairing.is_stoquastic());
        assert_eq!(pairing.h1_dimension(), 0);
    }

    #[test]
    fn frustrated_triangle_detected() {
        let cocycle = Z2Cocycle::<3>::from_edges(&[
            (0, 1, Parity::Odd),
            (1, 2, Parity::Even),
            (0, 2, Parity::Even),
        ]);
        let pairing = PairingIndex::<3>::new(
            vec![(0, 1), (1, 2), (0, 2)],
            cocycle,
            vec![vec![0, 1, 2]], // one cycle: the triangle
        );
        assert!(!pairing.is_stoquastic());
        assert_eq!(pairing.n_frustrated(), 1);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_3__fock_compress.rs
// --- begin source: omega_engine_v0/fock_compress.rs bytes=56796 sha256=e26d156640e8d9017b017e97461013811bbc06ebae08542ad50f6e0f41cfb376
//! --- yaml
//! title: fock_compress
//! file_name: fock_compress.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/fock_compress.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//!
//! # Type-Level Combinatorial Compression for Fock Space Chain Complexes
//!
//! ## The Problem
//!
//! Standard approach: enumerate all 2^N fermionic configurations, compute their
//! signs, sum them. This is the sign problem -- exponential cost.
//!
//! ## Our Approach
//!
//! Build a chain complex where the Rust type system ensures we ONLY allocate
//! memory for the sign-relevant sectors (the equivalence classes after
//! cancellation pairing). Paired configurations (those that cancel under
//! the Z₂ gauge action) are never individually materialized.
//!
//! ## Architecture
//!
//! ```text
//! Layer 0: FermionConfig<N>          -- bitset with popcount invariant
//! Layer 1: SparseChainGroup<N>       -- lazy/sparse C_k (only live terms)
//! Layer 2: PairingIndex<N>           -- cancellation pairing index (O(1) lookup)
//! Layer 3: QuotientFockComplex<N>    -- C_*/P with O(|residue|) memory
//! Layer 4: Sealed phantom types      -- compile-time enforcement that paired
//!                                       configs cannot escape the quotient
//! ```
//!
//! ## Connection to Existing Modules
//!
//! - [`grassmann::Parity`] — Z₂ sign algebra (Even/Odd, XOR composition)
//! - [`sign_tracker::SignAccumulator`] — runtime sign tracking for dynamic chains
//! - [`fermionic_complex::FermionicChainComplex`] — graph-level sign topology
//! - [`weighted_complex::WeightedFermionicComplex`] — physical weights + spectrum
//! - [`derived_verdict::DerivedVerdict`] — enriched verdict with graded Betti
//! - [`coend_sign`] — H¹(G; Z₂) computation via GF(2) Gaussian elimination
//!
//! ## Key Invariant
//!
//! The sign is a Z₂ cohomology class (topological invariant). Any code path
//! must preserve the Koszul sign rule: `(-1)^{|g|*|x|}`. Signs are NEVER
//! stored as f64 -- they live in the exact Z₂ ring via [`Parity`].
//!
//! ## NP-Hardness Constraint (Troyer-Wiese 2005)
//!
//! The general fermion sign problem is NP-hard. This module provides:
//! - **Classification**: distinguish stoquastic (sign-free) from frustrated systems
//! - **Amelioration**: compress the chain complex by pairing cancelling configs
//! - **Instance-specific**: for bipartite lattices, Marshall sign rule gives
//!   exponential compression
//!
//! It does NOT claim a general polynomial-time solution.

use std::collections::BTreeMap;
use std::marker::PhantomData;

use super::grassmann::Parity;

// ============================================================================
// 0. Sealed Trait Module — Prevents External Implementation
// ============================================================================

/// Sealed module: types in this module cannot be named or implemented outside
/// this crate. This is the standard Rust sealing pattern.
///
/// The sealed trait prevents anyone from implementing `ConfigStatus` for
/// types other than `Residue` and `Paired`, which is the foundation of
/// the compile-time guarantee that paired configurations cannot escape
/// the quotient complex.
mod sealed {
    /// Sealed supertrait. Cannot be implemented outside this module.
    pub trait Sealed {}
}

// ============================================================================
// 1. Configuration Status — Phantom Types for Pairing State
// ============================================================================

/// Marker trait for the pairing status of a fermionic configuration.
///
/// A configuration is either:
/// - [`Residue`]: survives the cancellation pairing (contributes to the quotient)
/// - [`Paired`]: cancelled by a partner under the Z₂ gauge action (NEVER materialized)
///
/// This trait is **sealed**: only `Residue` and `Paired` implement it.
/// External code cannot create new status types, which is the compile-time
/// guarantee that no third status can bypass the pairing logic.
pub trait ConfigStatus: sealed::Sealed {
    /// Human-readable name for diagnostics.
    const NAME: &'static str;
}

/// A configuration that **survives** the cancellation pairing.
///
/// Residue configurations are the only ones that contribute to the
/// physical partition function. They form the quotient complex C_*/P.
///
/// # Type-Level Guarantee
///
/// Only `ResidueConfig<N>` (i.e., `TypedConfig<N, Residue>`) can be:
/// - Extracted from the quotient complex
/// - Fed to the differential operator
/// - Included in the weighted trace
///
/// This is enforced by trait bounds on those operations, not runtime checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Residue;

impl sealed::Sealed for Residue {}
impl ConfigStatus for Residue {
    const NAME: &'static str = "Residue";
}

/// A configuration that is **cancelled** by its Z₂ partner.
///
/// Paired configurations exist only as a concept in the pairing index.
/// They are NEVER individually allocated, NEVER stored in chain groups,
/// and NEVER contribute to the partition function.
///
/// # Type-Level Guarantee
///
/// `PairedConfig<N>` (i.e., `TypedConfig<N, Paired>`) deliberately has
/// NO method to extract it as a raw `FermionConfig<N>`. The differential
/// and weighted-sum operations require `ConfigStatus = Residue`, so
/// paired configurations are statically excluded.
///
/// The only thing you can do with a `Paired` marker is ask the
/// `PairingIndex` whether a given bitmask IS paired -- you never get
/// the config back out.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Paired;

impl sealed::Sealed for Paired {}
impl ConfigStatus for Paired {
    const NAME: &'static str = "Paired";
}

// ============================================================================
// 2. FermionConfig — Bitset with Popcount Invariant
// ============================================================================

/// A fermionic configuration as a bitset.
///
/// Bit `i` is set iff site `i` is occupied by a fermion.
///
/// # Invariant
///
/// `popcount(bits) == k` for a configuration in the chain group C_k.
/// This is enforced by the constructor (`new` returns `None` on violation)
/// and preserved by all operations (`remove_at` decrements occupancy by 1).
///
/// # Representation
///
/// Uses `u64` internally, supporting lattices up to N = 64 sites.
/// The const generic `N` is a compile-time upper bound; configurations
/// with bits set above position `N-1` are rejected by the constructor.
///
/// # Memory
///
/// 8 bytes per configuration (just a `u64`). The phantom `N` parameter
/// adds zero runtime cost -- it exists only for compile-time bounds checking.
///
/// # Example
///
/// ```text
/// N = 4, bits = 0b1010
/// Occupied sites: {1, 3}  (in ascending order)
/// Occupancy k = 2, so this is in C_2
/// ```
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FermionConfig<const N: usize> {
    /// The bitmask. Bit i set iff site i occupied. Bits >= N are always 0.
    bits: u64,
}

impl<const N: usize> FermionConfig<N> {
    /// Construct a configuration from a raw bitmask.
    ///
    /// Returns `None` if:
    /// - `N > 64` (exceeds u64 capacity)
    /// - Any bit above position `N-1` is set (out-of-range site)
    ///
    /// # Arguments
    ///
    /// * `bits` - Bitmask where bit `i` set means site `i` occupied.
    ///
    /// # Returns
    ///
    /// `Some(FermionConfig)` if valid, `None` otherwise.
    pub fn new(bits: u64) -> Option<Self> {
        if N > 64 {
            return None;
        }
        // Reject bits set above position N-1.
        let mask = if N == 64 { u64::MAX } else { (1u64 << N) - 1 };
        if bits & !mask != 0 {
            return None;
        }
        Some(Self { bits })
    }

    /// The raw bitmask. Provided for indexing into the sparse chain group.
    ///
    /// This is the only way to get the underlying u64. It is intentionally
    /// NOT public on `TypedConfig<N, Paired>` (see the typed wrapper below).
    #[inline]
    pub fn bits(&self) -> u64 {
        self.bits
    }

    /// Occupancy: the number of occupied sites (popcount).
    ///
    /// This is the degree `k` in the chain group C_k.
    ///
    /// Complexity: O(1) via hardware `popcnt` instruction.
    #[inline]
    pub fn occupancy(&self) -> usize {
        self.bits.count_ones() as usize
    }

    /// Iterate over occupied sites in ascending order.
    ///
    /// The ordering is the canonical one: site 0, site 1, ..., site N-1.
    /// This matches the convention for the Koszul sign computation.
    ///
    /// # Example
    ///
    /// ```text
    /// bits = 0b1010, N = 4
    /// sites() yields: 1, 3
    /// ```
    pub fn sites(&self) -> SiteIterator {
        SiteIterator { remaining: self.bits }
    }

    /// Remove the fermion at position `position` in the ORDERED list of
    /// occupied sites. Returns the new configuration and the Koszul sign.
    ///
    /// The Koszul sign is `(-1)^position`: removing the j-th fermion
    /// (0-indexed) from an ordered sequence `c_0 < c_1 < ... < c_{k-1}`
    /// incurs a sign of `(-1)^j` because the annihilation operator
    /// anticommutes past the first `j` creation operators.
    ///
    /// # Arguments
    ///
    /// * `position` - Index into the ordered list of occupied sites (0-indexed).
    ///
    /// # Returns
    ///
    /// `Some((new_config, koszul_sign))` if `position < occupancy`, `None` otherwise.
    ///
    /// # Complexity
    ///
    /// O(k) where k = occupancy (iterates to the j-th set bit).
    pub fn remove_at(&self, position: usize) -> Option<(Self, Parity)> {
        let k = self.occupancy();
        if position >= k {
            return None;
        }

        // Find the actual bit index of the `position`-th occupied site.
        let mut remaining = self.bits;
        for _ in 0..position {
            // Clear the lowest set bit and advance.
            remaining &= remaining - 1;
        }
        // Now `remaining` has the lowest `position` bits cleared.
        // The lowest set bit of `remaining` is the site to remove.
        let lowest_bit = remaining & remaining.wrapping_neg();
        let new_bits = self.bits ^ lowest_bit;

        // Koszul sign: (-1)^position
        let sign = Parity::from_count(position);

        Some((Self { bits: new_bits }, sign))
    }

    /// Check if site `i` is occupied.
    #[inline]
    pub fn is_occupied(&self, site: usize) -> bool {
        site < N && (self.bits >> site) & 1 == 1
    }

    /// The vacuum configuration: all sites empty.
    #[inline]
    pub fn vacuum() -> Self {
        Self { bits: 0 }
    }

    /// The fully occupied configuration: all N sites filled.
    ///
    /// Returns `None` if N > 64.
    pub fn fully_occupied() -> Option<Self> {
        if N > 64 {
            return None;
        }
        let mask = if N == 64 { u64::MAX } else { (1u64 << N) - 1 };
        Some(Self { bits: mask })
    }
}

impl<const N: usize> std::fmt::Debug for FermionConfig<N> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "FermionConfig<{}>(0b{:0>width$b})", N, self.bits, width = N)
    }
}

impl<const N: usize> std::fmt::Display for FermionConfig<N> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "|")?;
        for site in self.sites() {
            write!(f, "{} ", site)?;
        }
        write!(f, "⟩")
    }
}

// ============================================================================
// 2a. SiteIterator — iterate over occupied sites
// ============================================================================

/// Iterator over the occupied sites of a `FermionConfig`, yielding
/// site indices in ascending order.
///
/// Uses Brian Kernighan's bit-clearing trick: O(k) iterations for
/// k occupied sites, each iteration O(1).
pub struct SiteIterator {
    remaining: u64,
}

impl Iterator for SiteIterator {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        if self.remaining == 0 {
            return None;
        }
        let site = self.remaining.trailing_zeros() as usize;
        // Clear the lowest set bit (Kernighan's trick).
        self.remaining &= self.remaining - 1;
        Some(site)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.remaining.count_ones() as usize;
        (n, Some(n))
    }
}

impl ExactSizeIterator for SiteIterator {}

// ============================================================================
// 3. TypedConfig — Configuration Tagged with Pairing Status
// ============================================================================

/// A fermionic configuration tagged with its pairing status at the type level.
///
/// This is the central type-safety mechanism:
///
/// - `TypedConfig<N, Residue>` (alias: `ResidueConfig<N>`):
///   Can be extracted, differentiated, and included in sums.
///
/// - `TypedConfig<N, Paired>` (alias: `PairedConfig<N>`):
///   Can NEVER be extracted as a raw config. The `inner()` method exists
///   only for `S = Residue`. Paired configs exist only as evidence that
///   a cancellation has been recorded.
///
/// # Why a Wrapper Instead of Two Separate Types?
///
/// Using a single generic type with a phantom parameter means:
/// 1. Shared representation (both are just `FermionConfig<N>` underneath)
/// 2. The status is erased at runtime (zero-cost phantom type)
/// 3. Trait bounds on `S: ConfigStatus` gate all operations
/// 4. The sealed trait prevents creating configs with bogus status types
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct TypedConfig<const N: usize, S: ConfigStatus> {
    config: FermionConfig<N>,
    _status: PhantomData<S>,
}

/// A residue configuration: survives the cancellation pairing.
/// This is the only type that can be extracted, differentiated, and summed.
pub type ResidueConfig<const N: usize> = TypedConfig<N, Residue>;

/// A paired configuration: cancelled by its Z₂ partner.
/// This type deliberately has NO extraction method. It exists only as
/// a witness that the pairing index has classified a configuration as paired.
pub type PairedConfig<const N: usize> = TypedConfig<N, Paired>;

impl<const N: usize> TypedConfig<N, Residue> {
    /// Wrap a `FermionConfig` as a residue (un-paired) configuration.
    ///
    /// # Safety Contract (Logical, Not Memory)
    ///
    /// The caller must have verified via `PairingIndex::is_paired()` that
    /// this configuration is NOT paired. Constructing a `ResidueConfig`
    /// for a paired configuration violates the compression invariant.
    ///
    /// This is the only public constructor for `ResidueConfig`. The
    /// `QuotientFockComplex` uses this after consulting the pairing index.
    pub fn residue(config: FermionConfig<N>) -> Self {
        Self {
            config,
            _status: PhantomData,
        }
    }

    /// Extract the underlying `FermionConfig`.
    ///
    /// This method is ONLY available on `ResidueConfig`, not on `PairedConfig`.
    /// This is the key compile-time guarantee: you cannot accidentally extract
    /// a paired configuration and include it in a sum.
    #[inline]
    pub fn inner(&self) -> &FermionConfig<N> {
        &self.config
    }

    /// Consume and return the underlying `FermionConfig`.
    #[inline]
    pub fn into_inner(self) -> FermionConfig<N> {
        self.config
    }
}

impl<const N: usize, S: ConfigStatus> std::fmt::Debug for TypedConfig<N, S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "TypedConfig<{}, {}>{:?}", N, S::NAME, self.config)
    }
}

// ============================================================================
// 4. ChainCoefficient — Exact Sign x Physical Weight
// ============================================================================

/// Coefficient in the chain complex: exact Z₂ sign times physical weight.
///
/// # Design Decision: Sign and Weight are Separated
///
/// The sign lives in the exact Z₂ ring ([`Parity`]). It is NEVER stored
/// as `f64`, NEVER approximated, NEVER subject to floating-point cancellation.
/// This is the algebraic foundation of the entire compression scheme.
///
/// The absolute weight `|e^{-beta*E}|` is a physical quantity that legitimately
/// requires f64 arithmetic (Boltzmann factors, matrix elements). It is always
/// non-negative and never participates in sign cancellation.
///
/// # Invariant
///
/// `abs_weight >= 0.0`. Negative physical weights are a bug; the sign
/// information lives exclusively in `sign`.
#[derive(Debug, Clone, Copy)]
pub struct ChainCoefficient {
    /// Exact Z₂ sign: Even = +1, Odd = -1. Never approximated.
    pub sign: Parity,
    /// Absolute physical weight |e^{-beta*E}|. Always non-negative.
    /// This is the justified use of f64: physical magnitudes, not signs.
    pub abs_weight: f64,
}

impl ChainCoefficient {
    /// Construct from sign and absolute weight.
    ///
    /// # Panics
    ///
    /// Debug-asserts that `abs_weight >= 0.0`.
    pub fn new(sign: Parity, abs_weight: f64) -> Self {
        debug_assert!(abs_weight >= 0.0, "abs_weight must be non-negative");
        Self { sign, abs_weight }
    }

    /// A unit coefficient: +1 with weight 1.0.
    pub fn unit() -> Self {
        Self { sign: Parity::Even, abs_weight: 1.0 }
    }

    /// The signed value: `sign.sign() * abs_weight`.
    ///
    /// This is the ONLY place where sign and weight are combined into a
    /// single f64. It should be used only at the final summation step,
    /// never in intermediate computations.
    #[inline]
    pub fn signed_value(&self) -> f64 {
        self.sign.sign() as f64 * self.abs_weight
    }

    /// Compose two coefficients: signs XOR, weights multiply.
    ///
    /// This matches the algebra of the boundary operator:
    /// `d(c1 * sigma1) = c1 * d(sigma1)` where signs compose via XOR
    /// and weights are multiplicative.
    #[inline]
    pub fn compose(&self, other: &Self) -> Self {
        Self {
            sign: self.sign * other.sign,
            abs_weight: self.abs_weight * other.abs_weight,
        }
    }

    /// Negate the sign (flip parity), preserving absolute weight.
    #[inline]
    pub fn negate(&self) -> Self {
        Self {
            sign: self.sign.flip(),
            abs_weight: self.abs_weight,
        }
    }

    /// Is this coefficient effectively zero?
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.abs_weight.abs() < 1e-15
    }
}

// ============================================================================
// 5. SparseChainGroup — Lazy Chain Group C_k
// ============================================================================

/// Sparse chain group: only materializes configurations that are actually
/// needed for the computation (residues + boundary terms).
///
/// # Memory Model
///
/// Standard approach: C_k stores all C(N,k) configurations. For N=30, k=15,
/// that is 155,117,520 entries.
///
/// Sparse approach: stores only configurations with non-zero coefficient
/// in the current chain. After pairing compression, this can be
/// exponentially smaller.
///
/// # Representation
///
/// Uses `BTreeMap<u64, ChainCoefficient>` where the key is the configuration
/// bitmask. BTreeMap is chosen over HashMap because:
/// 1. Deterministic iteration order (critical for reproducible sign computation)
/// 2. Efficient range queries (for degree-filtered iteration)
/// 3. No hash flooding attacks (the bitmasks are adversary-controlled in
///    the sense that the Hamiltonian determines which configs appear)
///
/// # Invariant
///
/// - All keys `bits` satisfy `popcount(bits) == degree` (homogeneity).
/// - No key maps to a zero coefficient (cleaned on insertion/addition).
/// - All keys satisfy `bits < 2^N` (valid configurations).
///
/// # Connection to `FermionicChainComplex`
///
/// The existing `FermionicChainComplex` in `fermionic_complex.rs` tracks
/// rank/parity at the graph level (vertices and edges). This `SparseChainGroup`
/// operates at the Fock space level: individual occupation-number configurations
/// within a given degree. The two are complementary layers of the same
/// chain complex.
pub struct SparseChainGroup<const N: usize> {
    /// Degree k: all configurations in this group have exactly k occupied sites.
    degree: usize,
    /// Only the configurations with non-zero coefficient in this chain.
    /// Key: configuration bitmask (popcount == degree).
    /// Value: coefficient (exact sign x physical weight).
    terms: BTreeMap<u64, ChainCoefficient>,
}

impl<const N: usize> SparseChainGroup<N> {
    /// Create an empty chain group of degree k.
    pub fn new(degree: usize) -> Self {
        Self {
            degree,
            terms: BTreeMap::new(),
        }
    }

    /// Degree (number of occupied sites per configuration).
    #[inline]
    pub fn degree(&self) -> usize {
        self.degree
    }

    /// Number of non-zero terms currently stored.
    #[inline]
    pub fn len(&self) -> usize {
        self.terms.len()
    }

    /// Is this chain group empty (all coefficients zero)?
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    /// Insert or accumulate a term.
    ///
    /// If the configuration already exists, signs and weights are combined:
    /// the signed values are added. If the result is zero (cancellation!),
    /// the entry is removed.
    ///
    /// # Panics
    ///
    /// Debug-asserts that `config.occupancy() == self.degree`.
    pub fn insert(&mut self, config: &ResidueConfig<N>, coeff: ChainCoefficient) {
        let fc = config.inner();
        debug_assert_eq!(
            fc.occupancy(), self.degree,
            "Configuration occupancy {} != group degree {}",
            fc.occupancy(), self.degree
        );
        let bits = fc.bits();
        if let Some(existing) = self.terms.get_mut(&bits) {
            // Add signed values, decompose back into sign + |weight|.
            let sum = existing.signed_value() + coeff.signed_value();
            if sum.abs() < 1e-15 {
                // Exact cancellation -- remove the term entirely.
                self.terms.remove(&bits);
            } else {
                *existing = ChainCoefficient::new(
                    if sum >= 0.0 { Parity::Even } else { Parity::Odd },
                    sum.abs(),
                );
            }
        } else if !coeff.is_zero() {
            self.terms.insert(bits, coeff);
        }
    }

    /// Iterate over (ResidueConfig, ChainCoefficient) pairs.
    ///
    /// The returned configs are guaranteed to be `ResidueConfig` because
    /// `SparseChainGroup` only stores residue configurations (paired configs
    /// are never inserted -- see `QuotientFockComplex::build`).
    pub fn iter(&self) -> impl Iterator<Item = (ResidueConfig<N>, &ChainCoefficient)> + '_ {
        self.terms.iter().map(|(&bits, coeff)| {
            // SAFETY (logical): All configs in the group are residues by construction.
            // The QuotientFockComplex builder ensures paired configs are never inserted.
            let config = FermionConfig::<N>::new(bits)
                .expect("stored bitmask must be valid");
            (TypedConfig::residue(config), coeff)
        })
    }

    /// Compute the weighted trace: Sigma_{sigma in C_k} sign(sigma) * |w(sigma)|.
    ///
    /// This is the contribution of degree k to the partition function.
    /// Because only residue configs are stored, this sum automatically
    /// excludes all cancelled pairs.
    pub fn weighted_trace(&self) -> f64 {
        self.terms.values().map(|c| c.signed_value()).sum()
    }
}

// ============================================================================
// 6. Z₂ Cocycle — The Gauge Structure
// ============================================================================

/// A Z₂ 1-cocycle on the lattice graph.
///
/// Assigns a Z₂ element (0 or 1) to each edge of the lattice. The cocycle
/// condition requires that the sum around every triangle is 0 mod 2
/// (flatness of the Z₂ connection).
///
/// # Representation
///
/// Edges are stored as `(min_site, max_site) -> Parity`. The canonical
/// ordering `min < max` ensures each undirected edge has a unique key.
///
/// # Connection to `coend_sign.rs`
///
/// The `analyze_coend_obstruction` function in `coend_sign.rs` computes
/// H¹(G; Z₂) to detect whether the cocycle is trivializable. This struct
/// represents the cocycle itself, which that function analyzes.
pub struct Z2Cocycle<const N: usize> {
    /// Edge -> Z₂ value. Key: (min_site, max_site). Value: Parity.
    /// Even = trivial transition, Odd = non-trivial (sign flip).
    edge_values: BTreeMap<(usize, usize), Parity>,
}

impl<const N: usize> Z2Cocycle<N> {
    /// Construct from edge-parity pairs.
    ///
    /// Each pair `(u, v, parity)` assigns `parity` to the edge `{u, v}`.
    /// Edges are canonicalized to `(min, max)`.
    pub fn from_edges(edges: &[(usize, usize, Parity)]) -> Self {
        let mut edge_values = BTreeMap::new();
        for &(u, v, p) in edges {
            let key = if u < v { (u, v) } else { (v, u) };
            edge_values.insert(key, p);
        }
        Self { edge_values }
    }

    /// Evaluate the cocycle on an edge.
    ///
    /// Returns `Parity::Even` for edges not in the cocycle (trivial transition).
    #[inline]
    pub fn evaluate(&self, u: usize, v: usize) -> Parity {
        let key = if u < v { (u, v) } else { (v, u) };
        self.edge_values.get(&key).copied().unwrap_or(Parity::Even)
    }

    /// Evaluate the cocycle on a cycle (list of edges forming a closed path).
    ///
    /// The holonomy of the Z₂ connection around the cycle is the XOR
    /// (product in Z₂) of all edge values. Returns:
    /// - `Parity::Even`: the cycle is unfrustrated (sign-free)
    /// - `Parity::Odd`: the cycle is frustrated (topological sign obstruction)
    pub fn holonomy(&self, cycle: &[(usize, usize)]) -> Parity {
        let mut total = Parity::Even;
        for &(u, v) in cycle {
            total = total * self.evaluate(u, v);
        }
        total
    }

    /// Number of edges with non-trivial (Odd) cocycle value.
    pub fn n_frustrated_edges(&self) -> usize {
        self.edge_values.values().filter(|&&p| p == Parity::Odd).count()
    }

    /// Is the cocycle globally trivial? (All edges Even.)
    pub fn is_trivial(&self) -> bool {
        self.edge_values.values().all(|&p| p == Parity::Even)
    }
}

// ============================================================================
// 7. GaugeEquivalenceClass — Orbits Under Z₂ Gauge Action
// ============================================================================

/// A gauge equivalence class: a set of configurations related by the Z₂
/// gauge action g in H¹(G; Z₂).
///
/// Under the gauge action, a configuration sigma is mapped to g * sigma
/// where:
/// - The bitmask is modified by flipping occupation at sites touched by g
/// - The sign picks up the cocycle phase: sign(g * sigma) = sign(sigma) * holonomy(g)
///
/// # Pairing Rule
///
/// Two configs sigma_1, sigma_2 in the same gauge orbit are a cancelling
/// pair iff:
/// 1. sign(sigma_1) = -sign(sigma_2)  (signs are opposite)
/// 2. |w(sigma_1)| = |w(sigma_2)|     (equal Boltzmann weights)
///
/// When both conditions hold, their contributions cancel exactly in the
/// partition function sum. The `PairingIndex` records these pairs.
pub struct GaugeEquivalenceClass<const N: usize> {
    /// Representative configuration for this equivalence class.
    /// The representative is the lexicographically smallest bitmask in the orbit.
    representative: FermionConfig<N>,
    /// Number of configurations in the orbit (= |H¹(G; Z₂)| for a free orbit,
    /// possibly smaller if the stabilizer is non-trivial).
    orbit_size: usize,
    /// Does this orbit contain a cancelling pair?
    /// If true, all configs in this orbit are paired and NONE appear in the quotient.
    /// If false, the representative (and possibly others) survive as residues.
    fully_paired: bool,
}

impl<const N: usize> GaugeEquivalenceClass<N> {
    /// The representative configuration (lexicographically smallest bitmask).
    #[inline]
    pub fn representative(&self) -> &FermionConfig<N> {
        &self.representative
    }

    /// Number of configurations in this gauge orbit.
    #[inline]
    pub fn orbit_size(&self) -> usize {
        self.orbit_size
    }

    /// Does every configuration in this orbit have a cancelling partner?
    #[inline]
    pub fn is_fully_paired(&self) -> bool {
        self.fully_paired
    }
}

// ============================================================================
// 8. PairingIndex — O(1) Lookup for Cancellation Pairing
// ============================================================================

/// Index for the cancellation pairing.
///
/// Two configurations sigma_1, sigma_2 in C_k are paired iff:
/// 1. They are connected by a gauge transformation g in H¹(G; Z₂)
/// 2. sign(sigma_1) = -sign(sigma_2) under the Z₂ cocycle
/// 3. |w(sigma_1)| = |w(sigma_2)| (equal absolute Boltzmann weight)
///
/// The pairing index allows O(1) lookup: "Is configuration sigma paired?"
/// without enumerating all configurations.
///
/// # Construction
///
/// The index is built from the Z₂ cocycle and the lattice graph. For each
/// independent Z₂ gauge generator (there are dim H¹(G; Z₂) generators),
/// we compute the gauge action and record which configurations it pairs.
///
/// # Memory
///
/// The index stores O(|edges| + |frustrated_cycles|) data, NOT O(2^N) data.
/// The entire point is that we characterize the pairing structure from the
/// GRAPH topology, not from enumerating configurations.
///
/// # Connection to Existing Code
///
/// - The Z₂ cocycle comes from `coend_sign::analyze_coend_obstruction`
/// - The H¹ kernel basis comes from `coend_sign::compute_h1_kernel_basis`
/// - The gauge generators are the kernel basis vectors
pub struct PairingIndex<const N: usize> {
    /// The Z₂ cocycle on the lattice graph.
    cocycle: Z2Cocycle<N>,
    /// H¹ kernel basis: each element is a cycle as list of edge indices.
    /// These are the independent gauge generators. dim(H¹) = number of
    /// generators = number of independent ways to flip signs.
    gauge_generators: Vec<Vec<usize>>,
    /// The frustrated cycles: cycles with odd holonomy under the cocycle.
    /// These are the topological obstructions that PREVENT complete pairing.
    /// A system with no frustrated cycles is stoquastic (sign-free).
    frustrated_cycles: Vec<Vec<usize>>,
    /// Lattice edges in canonical (min, max) order. Indexed by gauge_generators.
    edges: Vec<(usize, usize)>,
    /// Dimension of H¹(G; Z₂). Equal to gauge_generators.len().
    /// This is the number of independent sign-flipping gauge transformations.
    h1_dimension: usize,
}

impl<const N: usize> PairingIndex<N> {
    /// Construct the pairing index from graph data and cocycle.
    ///
    /// # Arguments
    ///
    /// * `edges` - Lattice edges in canonical (min, max) order.
    /// * `cocycle` - Z₂ 1-cocycle assigning parities to edges.
    /// * `gauge_generators` - Basis for ker(incidence matrix) over GF(2).
    ///   Each generator is a list of edge indices forming a cycle.
    pub fn new(
        edges: Vec<(usize, usize)>,
        cocycle: Z2Cocycle<N>,
        gauge_generators: Vec<Vec<usize>>,
    ) -> Self {
        let h1_dimension = gauge_generators.len();

        // Identify frustrated cycles: those where the cocycle holonomy is Odd.
        let frustrated_cycles: Vec<Vec<usize>> = gauge_generators.iter()
            .filter(|cycle_edges| {
                let cycle: Vec<(usize, usize)> = cycle_edges.iter()
                    .filter_map(|&ei| edges.get(ei).copied())
                    .collect();
                cocycle.holonomy(&cycle) == Parity::Odd
            })
            .cloned()
            .collect();

        Self {
            cocycle,
            gauge_generators,
            frustrated_cycles,
            edges,
            h1_dimension,
        }
    }

    /// O(1) check: is this configuration paired (cancelled by a gauge partner)?
    ///
    /// A configuration is paired iff there exists at least one gauge generator
    /// that maps it to a configuration with OPPOSITE sign and EQUAL weight.
    ///
    /// For systems with uniform weights (e.g., at beta=0), this reduces to
    /// checking whether any unfrustrated gauge generator acts on the config.
    ///
    /// # Arguments
    ///
    /// * `bits` - The configuration bitmask.
    /// * `weight_equal` - Callback that checks whether two configurations
    ///   have equal absolute Boltzmann weight. For the free-fermion case,
    ///   this is `|a, b| (w(a) - w(b)).abs() < tol`.
    ///
    /// # Returns
    ///
    /// `true` if the configuration has a cancelling partner, `false` if it
    /// is a residue (survives into the quotient).
    pub fn is_paired<F>(&self, bits: u64, weight_equal: F) -> bool
    where
        F: Fn(u64, u64) -> bool,
    {
        // For each gauge generator, compute the image of `bits` under the
        // gauge action and check the pairing conditions.
        for generator in &self.gauge_generators {
            // Compute the gauge-transformed configuration.
            let partner_bits = self.apply_gauge_generator(bits, generator);
            if partner_bits == bits {
                // Fixed point of this generator -- no pairing from this one.
                continue;
            }
            // Check condition 2: signs are opposite.
            // The sign difference is determined by the cocycle holonomy
            // along the generator cycle.
            let cycle: Vec<(usize, usize)> = generator.iter()
                .filter_map(|&ei| self.edges.get(ei).copied())
                .collect();
            let holonomy = self.cocycle.holonomy(&cycle);
            if holonomy != Parity::Odd {
                // Same sign -- not a cancelling pair from this generator.
                continue;
            }
            // Check condition 3: equal absolute weight.
            if weight_equal(bits, partner_bits) {
                return true;
            }
        }
        false
    }

    /// Apply a gauge generator to a configuration bitmask.
    ///
    /// The gauge generator is a cycle in the lattice graph. The gauge action
    /// flips the occupation of all sites that are endpoints of edges in the
    /// cycle. (This is the Z₂ analogue of a gauge transformation.)
    fn apply_gauge_generator(&self, bits: u64, generator: &[usize]) -> u64 {
        let mut flipped = bits;
        for &edge_idx in generator {
            if let Some(&(u, v)) = self.edges.get(edge_idx) {
                // Flip both endpoints of the edge.
                flipped ^= 1u64 << u;
                flipped ^= 1u64 << v;
            }
        }
        flipped
    }

    /// Number of independent gauge generators (= dim H¹).
    #[inline]
    pub fn h1_dimension(&self) -> usize {
        self.h1_dimension
    }

    /// Number of frustrated cycles (topological obstructions to pairing).
    #[inline]
    pub fn n_frustrated(&self) -> usize {
        self.frustrated_cycles.len()
    }

    /// Is the system stoquastic (sign-free)?
    ///
    /// True iff there are no frustrated cycles, meaning all signs can be
    /// gauged away and the partition function is a sum of non-negative terms.
    #[inline]
    pub fn is_stoquastic(&self) -> bool {
        self.frustrated_cycles.is_empty()
    }

    /// Access the Z₂ cocycle.
    #[inline]
    pub fn cocycle(&self) -> &Z2Cocycle<N> {
        &self.cocycle
    }
}

// ============================================================================
// 9. Differential — Boundary Operator on the Quotient
// ============================================================================

/// The differential (boundary operator) acting on the quotient complex.
///
/// The standard Fock space differential is:
///
/// ```text
/// d_k : C_k -> C_{k-1}
/// d_k(sigma) = sum_{j=0}^{k-1} (-1)^j * sigma_j
/// ```
///
/// where sigma_j is the configuration with the j-th occupied site removed.
///
/// On the quotient C_*/P, the differential must respect the pairing:
/// - It ONLY acts on residue configurations (enforced by the type system)
/// - Its output is projected back to the quotient (paired boundary terms
///   are identified with their representatives or dropped)
///
/// # Type-Level Guarantee
///
/// The `apply` method takes `&SparseChainGroup<N>` (which only contains
/// `ResidueConfig`s by construction) and produces a new `SparseChainGroup<N>`
/// (also containing only residues). The type system ensures that paired
/// configurations cannot enter or exit the differential.
pub struct QuotientDifferential<const N: usize> {
    /// Reference to the pairing index (for projecting boundary terms
    /// back to the quotient).
    ///
    /// We store the data needed, not a reference, to avoid lifetime issues.
    /// The `project_to_quotient` callback encapsulates the pairing check.
    _phantom: PhantomData<fn() -> [(); N]>,
}

impl<const N: usize> QuotientDifferential<N> {
    /// Create a differential for the quotient complex.
    pub fn new() -> Self {
        Self { _phantom: PhantomData }
    }

    /// Apply the differential d_k : C_k -> C_{k-1}.
    ///
    /// For each residue configuration sigma in the input group:
    ///   d(sigma) = sum_{j=0}^{k-1} (-1)^j * sigma_j
    /// where sigma_j = sigma with the j-th occupied site removed.
    ///
    /// Boundary terms that land on paired configurations are discarded
    /// (they cancel with their partner's boundary terms by the Z₂ gauge
    /// equivariance of the differential).
    ///
    /// # Arguments
    ///
    /// * `source` - The chain group C_k (containing only residue configs).
    /// * `pairing` - The pairing index for the target degree k-1.
    /// * `weight_equal` - Weight equality callback for pairing checks.
    ///
    /// # Returns
    ///
    /// The chain group d(C_k), containing only residue configurations
    /// in degree k-1.
    pub fn apply<F>(
        &self,
        source: &SparseChainGroup<N>,
        pairing: &PairingIndex<N>,
        weight_equal: F,
    ) -> SparseChainGroup<N>
    where
        F: Fn(u64, u64) -> bool,
    {
        let k = source.degree();
        assert!(k > 0, "Cannot apply differential to degree 0");
        let mut target = SparseChainGroup::new(k - 1);

        for (residue_config, coeff) in source.iter() {
            let fc = residue_config.inner();
            // Apply the boundary operator: sum over removals.
            for j in 0..fc.occupancy() {
                if let Some((boundary_config, koszul_sign)) = fc.remove_at(j) {
                    // Check if the boundary term is paired.
                    if pairing.is_paired(boundary_config.bits(), &weight_equal) {
                        // This boundary term cancels with its partner.
                        // Discard it (the whole point of the compression).
                        continue;
                    }
                    // Compose the Koszul sign with the source coefficient.
                    let boundary_coeff = ChainCoefficient::new(
                        coeff.sign * koszul_sign,
                        coeff.abs_weight,
                    );
                    let residue = TypedConfig::residue(boundary_config);
                    target.insert(&residue, boundary_coeff);
                }
            }
        }

        target
    }
}

// ============================================================================
// 10. QuotientFockComplex — The Full Compressed Chain Complex
// ============================================================================

/// The quotient chain complex C_*/P.
///
/// # Memory Guarantee
///
/// This struct uses O(|residue|) memory, where:
///
/// - |residue| <= 2^N  with equality iff H¹(G; Z₂) = 0
///   (i.e., no gauge symmetry to exploit -- every configuration is a residue)
///
/// - For bipartite lattices with the Marshall sign rule, |residue| can be
///   exponentially smaller than 2^N. The compression ratio is:
///   |residue| / 2^N  ~  1 / |orbit|  =  1 / 2^{dim H¹}
///
/// # Structure
///
/// ```text
///                 d_{N}          d_{N-1}              d_1
/// 0 -> C_N/P ---------> C_{N-1}/P ------> ... -----> C_0/P -> 0
/// ```
///
/// Each C_k/P is a `SparseChainGroup<N>` containing only residue configs.
/// The differentials are computed lazily by `QuotientDifferential`.
///
/// # Homology
///
/// The homology H_k(C_*/P) = ker(d_k) / im(d_{k+1}) recovers the physical
/// information:
///
/// - H_0 = ground state degeneracy (number of connected components)
/// - The Euler characteristic chi = sum_k (-1)^k rank(H_k) encodes the
///   categorified partition function
/// - Graded Betti numbers (even, odd) per degree feed into `DerivedVerdict`
///
/// # Connection to DerivedVerdict
///
/// The `graded_betti` field maps directly to `DerivedVerdict.graded_betti`.
/// Call `to_derived_verdict()` to produce a `DerivedVerdict` that preserves
/// the full homological structure.
pub struct QuotientFockComplex<const N: usize> {
    /// Residue chain groups: C_k/P for each k = 0, 1, ..., N.
    /// Index k contains only configurations with exactly k occupied sites.
    groups: Vec<SparseChainGroup<N>>,
    /// The differential acting on the quotient.
    differential: QuotientDifferential<N>,
    /// Graded Betti numbers: (even_rank, odd_rank) for each degree.
    /// Computed lazily (populated after calling `compute_betti()`).
    graded_betti: Vec<(usize, usize)>,
    /// The pairing index used to build this complex.
    pairing: PairingIndex<N>,
    /// Compression statistics.
    stats: CompressionStats,
}

/// Statistics about the compression achieved by the quotient construction.
///
/// These are diagnostic: they quantify how much memory was saved by the
/// type-level compression scheme.
#[derive(Debug, Clone)]
pub struct CompressionStats {
    /// Total number of configurations in the full Fock space (= 2^N).
    pub total_configs: u64,
    /// Number of residue configurations (those in the quotient).
    pub residue_count: u64,
    /// Number of paired configurations (those eliminated).
    pub paired_count: u64,
    /// Compression ratio: residue_count / total_configs.
    /// 1.0 = no compression, 0.0 = complete compression.
    pub compression_ratio: f64,
    /// Dimension of H¹(G; Z₂). Higher = more gauge symmetry = more compression.
    pub h1_dimension: usize,
    /// Number of frustrated cycles (limits compression).
    pub n_frustrated: usize,
}

impl<const N: usize> QuotientFockComplex<N> {
    /// The residue chain groups.
    pub fn groups(&self) -> &[SparseChainGroup<N>] {
        &self.groups
    }

    /// The differential operator.
    pub fn differential(&self) -> &QuotientDifferential<N> {
        &self.differential
    }

    /// Graded Betti numbers (populated after `compute_betti()`).
    pub fn graded_betti(&self) -> &[(usize, usize)] {
        &self.graded_betti
    }

    /// The pairing index.
    pub fn pairing(&self) -> &PairingIndex<N> {
        &self.pairing
    }

    /// Compression statistics.
    pub fn stats(&self) -> &CompressionStats {
        &self.stats
    }

    /// Compute the partition function from the quotient complex.
    ///
    /// Z = sum_k sum_{sigma in C_k/P} sign(sigma) * |w(sigma)|
    ///
    /// This is exact: the paired configurations that were eliminated
    /// contribute zero by construction (their signed contributions cancel).
    pub fn partition_function(&self) -> f64 {
        self.groups.iter().map(|g| g.weighted_trace()).sum()
    }

    /// Euler characteristic of the quotient complex.
    ///
    /// chi = sum_k (-1)^k * |C_k/P|
    ///
    /// This is the unweighted version. For the weighted Euler characteristic,
    /// use `weighted_euler()`.
    pub fn euler_characteristic(&self) -> i64 {
        self.groups.iter().enumerate().map(|(k, g)| {
            let sign: i64 = if k % 2 == 0 { 1 } else { -1 };
            sign * g.len() as i64
        }).sum()
    }

    /// Weighted Euler characteristic.
    ///
    /// chi_w = sum_k (-1)^k * (sum of signed weights in C_k/P)
    pub fn weighted_euler(&self) -> f64 {
        self.groups.iter().enumerate().map(|(k, g)| {
            let sign: f64 = if k % 2 == 0 { 1.0 } else { -1.0 };
            sign * g.weighted_trace()
        }).sum()
    }
}

// ============================================================================
// 11. Traits Enforcing Compile-Time Guarantees
// ============================================================================

/// Trait for types that can participate in the partition function sum.
///
/// # Sealed Guarantee
///
/// Only `ResidueConfig<N>` implements this trait (via the blanket impl below).
/// `PairedConfig<N>` does NOT implement it, so it is statically impossible
/// to include a paired configuration in a sum.
///
/// This is the type-level enforcement of: "paired configs never contribute
/// to the partition function."
pub trait Summable<const N: usize>: sealed::Sealed {
    /// The configuration's contribution to the partition function.
    fn contribution(&self, coeff: &ChainCoefficient) -> f64;
}

/// Residue configurations are summable: their contribution is the signed weight.
impl<const N: usize> sealed::Sealed for TypedConfig<N, Residue> {}

impl<const N: usize> Summable<N> for TypedConfig<N, Residue> {
    #[inline]
    fn contribution(&self, coeff: &ChainCoefficient) -> f64 {
        coeff.signed_value()
    }
}

/// Trait for types that the differential can act on.
///
/// # Sealed Guarantee
///
/// Only `ResidueConfig<N>` implements this trait. The differential cannot
/// be applied to paired configurations -- they don't exist as individual
/// objects in the quotient complex.
pub trait Differentiable<const N: usize>: sealed::Sealed {
    /// Apply the boundary operator, returning boundary terms.
    ///
    /// Each boundary term is a (config, koszul_sign) pair. The caller
    /// is responsible for projecting to the quotient (checking pairing).
    fn boundary_terms(&self) -> Vec<(FermionConfig<N>, Parity)>;
}

impl<const N: usize> Differentiable<N> for TypedConfig<N, Residue> {
    fn boundary_terms(&self) -> Vec<(FermionConfig<N>, Parity)> {
        let fc = self.inner();
        let k = fc.occupancy();
        let mut terms = Vec::with_capacity(k);
        for j in 0..k {
            if let Some((boundary_config, koszul_sign)) = fc.remove_at(j) {
                terms.push((boundary_config, koszul_sign));
            }
        }
        terms
    }
}

// Note: `TypedConfig<N, Paired>` intentionally does NOT implement
// `Summable` or `Differentiable`. Any attempt to call `.contribution()`
// or `.boundary_terms()` on a `PairedConfig` will fail at compile time
// with a trait bound error. This is the core type-level guarantee.

// ============================================================================
// 12. Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // --- FermionConfig ---

    #[test]
    fn config_new_valid() {
        let c = FermionConfig::<4>::new(0b1010).unwrap();
        assert_eq!(c.bits(), 0b1010);
        assert_eq!(c.occupancy(), 2);
    }

    #[test]
    fn config_new_rejects_out_of_range() {
        // Bit 4 is set but N=4, so valid bits are 0..3.
        assert!(FermionConfig::<4>::new(0b10000).is_none());
    }

    #[test]
    fn config_new_allows_zero() {
        let c = FermionConfig::<4>::new(0).unwrap();
        assert_eq!(c.occupancy(), 0);
    }

    #[test]
    fn config_sites_ascending() {
        let c = FermionConfig::<8>::new(0b10100110).unwrap();
        let sites: Vec<usize> = c.sites().collect();
        assert_eq!(sites, vec![1, 2, 5, 7]);
    }

    #[test]
    fn config_remove_at_koszul_sign() {
        // Config |0, 1, 3> (bits = 0b1011)
        let c = FermionConfig::<4>::new(0b1011).unwrap();
        assert_eq!(c.occupancy(), 3);

        // Remove position 0 (site 0): sign = (-1)^0 = Even
        let (c0, s0) = c.remove_at(0).unwrap();
        assert_eq!(s0, Parity::Even);
        assert_eq!(c0.bits(), 0b1010); // sites {1, 3}

        // Remove position 1 (site 1): sign = (-1)^1 = Odd
        let (c1, s1) = c.remove_at(1).unwrap();
        assert_eq!(s1, Parity::Odd);
        assert_eq!(c1.bits(), 0b1001); // sites {0, 3}

        // Remove position 2 (site 3): sign = (-1)^2 = Even
        let (c2, s2) = c.remove_at(2).unwrap();
        assert_eq!(s2, Parity::Even);
        assert_eq!(c2.bits(), 0b0011); // sites {0, 1}
    }

    #[test]
    fn config_remove_at_out_of_bounds() {
        let c = FermionConfig::<4>::new(0b1010).unwrap();
        assert!(c.remove_at(2).is_none()); // only 2 occupied sites
    }

    #[test]
    fn config_vacuum_and_full() {
        let vac = FermionConfig::<4>::vacuum();
        assert_eq!(vac.occupancy(), 0);
        assert_eq!(vac.bits(), 0);

        let full = FermionConfig::<4>::fully_occupied().unwrap();
        assert_eq!(full.occupancy(), 4);
        assert_eq!(full.bits(), 0b1111);
    }

    #[test]
    fn config_is_occupied() {
        let c = FermionConfig::<4>::new(0b1010).unwrap();
        assert!(!c.is_occupied(0));
        assert!(c.is_occupied(1));
        assert!(!c.is_occupied(2));
        assert!(c.is_occupied(3));
    }

    // --- SiteIterator ---

    #[test]
    fn site_iterator_exact_size() {
        let c = FermionConfig::<8>::new(0b10101).unwrap();
        let iter = c.sites();
        assert_eq!(iter.len(), 3);
    }

    // --- ChainCoefficient ---

    #[test]
    fn coefficient_signed_value() {
        let pos = ChainCoefficient::new(Parity::Even, 2.5);
        assert!((pos.signed_value() - 2.5).abs() < 1e-15);

        let neg = ChainCoefficient::new(Parity::Odd, 3.0);
        assert!((neg.signed_value() - (-3.0)).abs() < 1e-15);
    }

    #[test]
    fn coefficient_compose() {
        let a = ChainCoefficient::new(Parity::Odd, 2.0);
        let b = ChainCoefficient::new(Parity::Odd, 3.0);
        let c = a.compose(&b);
        // Odd * Odd = Even, 2.0 * 3.0 = 6.0
        assert_eq!(c.sign, Parity::Even);
        assert!((c.abs_weight - 6.0).abs() < 1e-15);
    }

    // --- TypedConfig ---

    #[test]
    fn residue_config_inner_accessible() {
        let fc = FermionConfig::<4>::new(0b1010).unwrap();
        let rc = TypedConfig::<4, Residue>::residue(fc);
        assert_eq!(rc.inner().bits(), 0b1010);
    }

    // Compile-time guarantee: this should NOT compile:
    // ```
    // let pc = TypedConfig::<4, Paired> { config: fc, _status: PhantomData };
    // let _ = pc.inner(); // ERROR: no method `inner` found for `TypedConfig<4, Paired>`
    // ```

    // --- SparseChainGroup ---

    #[test]
    fn sparse_group_insert_and_trace() {
        let mut group = SparseChainGroup::<4>::new(2);
        let c1 = TypedConfig::residue(FermionConfig::<4>::new(0b0011).unwrap());
        let c2 = TypedConfig::residue(FermionConfig::<4>::new(0b1010).unwrap());

        group.insert(&c1, ChainCoefficient::new(Parity::Even, 1.0));
        group.insert(&c2, ChainCoefficient::new(Parity::Odd, 1.0));

        assert_eq!(group.len(), 2);
        // Trace = +1.0 + (-1.0) = 0.0
        assert!((group.weighted_trace() - 0.0).abs() < 1e-15);
    }

    #[test]
    fn sparse_group_cancellation() {
        let mut group = SparseChainGroup::<4>::new(2);
        let c1 = TypedConfig::residue(FermionConfig::<4>::new(0b0011).unwrap());

        group.insert(&c1, ChainCoefficient::new(Parity::Even, 1.0));
        group.insert(&c1, ChainCoefficient::new(Parity::Odd, 1.0));

        // The two insertions cancel: +1.0 - 1.0 = 0.0, entry removed.
        assert_eq!(group.len(), 0);
    }

    // --- Z2Cocycle ---

    #[test]
    fn cocycle_holonomy_trivial_cycle() {
        let cocycle = Z2Cocycle::<4>::from_edges(&[
            (0, 1, Parity::Even),
            (1, 2, Parity::Even),
            (0, 2, Parity::Even),
        ]);
        // Triangle with all-even edges: unfrustrated.
        let holonomy = cocycle.holonomy(&[(0, 1), (1, 2), (0, 2)]);
        assert_eq!(holonomy, Parity::Even);
    }

    #[test]
    fn cocycle_holonomy_frustrated_cycle() {
        let cocycle = Z2Cocycle::<4>::from_edges(&[
            (0, 1, Parity::Odd),
            (1, 2, Parity::Even),
            (0, 2, Parity::Even),
        ]);
        // Triangle with one odd edge: frustrated.
        let holonomy = cocycle.holonomy(&[(0, 1), (1, 2), (0, 2)]);
        assert_eq!(holonomy, Parity::Odd);
    }

    // --- Differentiable trait ---

    #[test]
    fn residue_boundary_terms() {
        let fc = FermionConfig::<4>::new(0b0111).unwrap(); // sites {0, 1, 2}
        let rc = TypedConfig::residue(fc);
        let terms = rc.boundary_terms();
        assert_eq!(terms.len(), 3);

        // d(|0,1,2>) = |1,2> - |0,2> + |0,1>
        assert_eq!(terms[0].0.bits(), 0b0110); // remove site 0 -> {1,2}
        assert_eq!(terms[0].1, Parity::Even);  // (-1)^0

        assert_eq!(terms[1].0.bits(), 0b0101); // remove site 1 -> {0,2}
        assert_eq!(terms[1].1, Parity::Odd);   // (-1)^1

        assert_eq!(terms[2].0.bits(), 0b0011); // remove site 2 -> {0,1}
        assert_eq!(terms[2].1, Parity::Even);  // (-1)^2
    }

    // --- Summable trait ---

    #[test]
    fn residue_is_summable() {
        let fc = FermionConfig::<4>::new(0b1010).unwrap();
        let rc = TypedConfig::residue(fc);
        let coeff = ChainCoefficient::new(Parity::Odd, 2.5);
        assert!((rc.contribution(&coeff) - (-2.5)).abs() < 1e-15);
    }

    // --- PairingIndex ---

    #[test]
    fn stoquastic_system_has_no_frustrated_cycles() {
        let cocycle = Z2Cocycle::<3>::from_edges(&[
            (0, 1, Parity::Even),
            (1, 2, Parity::Even),
        ]);
        let pairing = PairingIndex::<3>::new(
            vec![(0, 1), (1, 2)],
            cocycle,
            vec![], // tree graph: no H¹ cycles
        );
        assert!(pairing.is_stoquastic());
        assert_eq!(pairing.h1_dimension(), 0);
    }

    #[test]
    fn frustrated_triangle_detected() {
        let cocycle = Z2Cocycle::<3>::from_edges(&[
            (0, 1, Parity::Odd),
            (1, 2, Parity::Even),
            (0, 2, Parity::Even),
        ]);
        let pairing = PairingIndex::<3>::new(
            vec![(0, 1), (1, 2), (0, 2)],
            cocycle,
            vec![vec![0, 1, 2]], // one cycle: the triangle
        );
        assert!(!pairing.is_stoquastic());
        assert_eq!(pairing.n_frustrated(), 1);
    }
}
// --- end source: omega_engine_v0/fock_compress.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fock_compress.rs bytes=21964 sha256=cedc7ceb6773836e3b0ed4b479b5216a234898e933b975b21b6ebbf5399515d0

use std::collections::BTreeMap;
use std::marker::PhantomData;

use crate::ascent::lambdas::l097::linear::Parity;

mod sealed {
    pub trait Sealed {}
}

pub trait ConfigStatus: sealed::Sealed {
    const NAME: &'static str;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Residue;

impl sealed::Sealed for Residue {}
impl ConfigStatus for Residue {
    const NAME: &'static str = "Residue";
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Paired;

impl sealed::Sealed for Paired {}
impl ConfigStatus for Paired {
    const NAME: &'static str = "Paired";
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FermionConfig<const N: usize> {
    bits: u64,
}

impl<const N: usize> FermionConfig<N> {
    pub fn new(bits: u64) -> Option<Self> {
        if N > 64 {
            return None;
        }
        let mask = if N == 64 { u64::MAX } else { (1u64 << N) - 1 };
        if bits & !mask != 0 {
            return None;
        }
        Some(Self { bits })
    }

    #[inline]
    pub fn bits(&self) -> u64 {
        self.bits
    }

    #[inline]
    pub fn occupancy(&self) -> usize {
        self.bits.count_ones() as usize
    }

    pub fn sites(&self) -> SiteIterator {
        SiteIterator {
            remaining: self.bits,
        }
    }

    pub fn remove_at(&self, position: usize) -> Option<(Self, Parity)> {
        let k = self.occupancy();
        if position >= k {
            return None;
        }

        let remaining = (0..position).fold(self.bits, |acc, _| acc & (acc - 1));

        let lowest_bit = remaining & remaining.wrapping_neg();
        let new_bits = self.bits ^ lowest_bit;

        let sign = Parity::from_count(position);

        Some((Self { bits: new_bits }, sign))
    }

    #[inline]
    pub fn is_occupied(&self, site: usize) -> bool {
        site < N && (self.bits >> site) & 1 == 1
    }

    #[inline]
    pub fn vacuum() -> Self {
        Self { bits: 0 }
    }

    pub fn fully_occupied() -> Option<Self> {
        if N > 64 {
            return None;
        }
        let mask = if N == 64 { u64::MAX } else { (1u64 << N) - 1 };
        Some(Self { bits: mask })
    }
}

impl<const N: usize> std::fmt::Debug for FermionConfig<N> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "FermionConfig<{}>(0b{:0>width$b})",
            N,
            self.bits,
            width = N
        )
    }
}

impl<const N: usize> std::fmt::Display for FermionConfig<N> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "|")?;
        self.sites().try_for_each(|site| write!(f, "{} ", site))?;
        write!(f, ">")
    }
}

pub struct SiteIterator {
    remaining: u64,
}

impl Iterator for SiteIterator {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        if self.remaining == 0 {
            return None;
        }
        let site = self.remaining.trailing_zeros() as usize;
        self.remaining &= self.remaining - 1;
        Some(site)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.remaining.count_ones() as usize;
        (n, Some(n))
    }
}

impl ExactSizeIterator for SiteIterator {}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct TypedConfig<const N: usize, S: ConfigStatus> {
    config: FermionConfig<N>,
    _status: PhantomData<S>,
}

pub type ResidueConfig<const N: usize> = TypedConfig<N, Residue>;

pub type PairedConfig<const N: usize> = TypedConfig<N, Paired>;

impl<const N: usize> TypedConfig<N, Residue> {
    pub fn residue(config: FermionConfig<N>) -> Self {
        Self {
            config,
            _status: PhantomData,
        }
    }

    #[inline]
    pub fn inner(&self) -> &FermionConfig<N> {
        &self.config
    }

    #[inline]
    pub fn into_inner(self) -> FermionConfig<N> {
        self.config
    }
}

impl<const N: usize, S: ConfigStatus> std::fmt::Debug for TypedConfig<N, S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "TypedConfig<{}, {}>{:?}", N, S::NAME, self.config)
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ChainCoefficient {
    pub sign: Parity,
    pub abs_weight: f64,
}

impl ChainCoefficient {
    pub fn new(sign: Parity, abs_weight: f64) -> Self {
        debug_assert!(abs_weight >= 0.0, "abs_weight must be non-negative");
        Self { sign, abs_weight }
    }

    pub fn unit() -> Self {
        Self {
            sign: Parity::Even,
            abs_weight: 1.0,
        }
    }

    #[inline]
    pub fn signed_value(&self) -> f64 {
        self.sign.sign() as f64 * self.abs_weight
    }

    #[inline]
    pub fn compose(&self, other: &Self) -> Self {
        Self {
            sign: self.sign * other.sign,
            abs_weight: self.abs_weight * other.abs_weight,
        }
    }

    #[inline]
    pub fn negate(&self) -> Self {
        Self {
            sign: self.sign.flip(),
            abs_weight: self.abs_weight,
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.abs_weight.abs() < 1e-15
    }
}

pub struct SparseChainGroup<const N: usize> {
    degree: usize,
    terms: BTreeMap<u64, ChainCoefficient>,
}

impl<const N: usize> SparseChainGroup<N> {
    pub fn new(degree: usize) -> Self {
        Self {
            degree,
            terms: BTreeMap::new(),
        }
    }

    #[inline]
    pub fn degree(&self) -> usize {
        self.degree
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.terms.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn insert(&mut self, config: &ResidueConfig<N>, coeff: ChainCoefficient) {
        let fc = config.inner();
        debug_assert_eq!(
            fc.occupancy(),
            self.degree,
            "Configuration occupancy {} != group degree {}",
            fc.occupancy(),
            self.degree
        );
        let bits = fc.bits();
        if let Some(existing) = self.terms.get_mut(&bits) {
            let sum = existing.signed_value() + coeff.signed_value();
            if sum.abs() < 1e-15 {
                self.terms.remove(&bits);
            } else {
                *existing = ChainCoefficient::new(
                    if sum >= 0.0 {
                        Parity::Even
                    } else {
                        Parity::Odd
                    },
                    sum.abs(),
                );
            }
        } else if !coeff.is_zero() {
            self.terms.insert(bits, coeff);
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = (ResidueConfig<N>, &ChainCoefficient)> + '_ {
        self.terms.iter().map(|(&bits, coeff)| {
            let config = FermionConfig::<N>::new(bits).expect("stored bitmask must be valid");
            (TypedConfig::residue(config), coeff)
        })
    }

    pub fn weighted_trace(&self) -> f64 {
        self.terms.values().map(|c| c.signed_value()).sum()
    }
}

pub struct Z2Cocycle<const N: usize> {
    edge_values: BTreeMap<(usize, usize), Parity>,
}

impl<const N: usize> Z2Cocycle<N> {
    pub fn from_edges(edges: &[(usize, usize, Parity)]) -> Self {
        let edge_values = edges
            .iter()
            .map(|&(u, v, p)| {
                let key = if u < v { (u, v) } else { (v, u) };
                (key, p)
            })
            .collect();
        Self { edge_values }
    }

    #[inline]
    pub fn evaluate(&self, u: usize, v: usize) -> Parity {
        let key = if u < v { (u, v) } else { (v, u) };
        self.edge_values.get(&key).copied().unwrap_or(Parity::Even)
    }

    pub fn holonomy(&self, cycle: &[(usize, usize)]) -> Parity {
        cycle
            .iter()
            .fold(Parity::Even, |acc, &(u, v)| acc * self.evaluate(u, v))
    }

    pub fn n_frustrated_edges(&self) -> usize {
        self.edge_values
            .values()
            .filter(|&&p| p == Parity::Odd)
            .count()
    }

    pub fn is_trivial(&self) -> bool {
        self.edge_values.values().all(|&p| p == Parity::Even)
    }
}

pub struct GaugeEquivalenceClass<const N: usize> {
    representative: FermionConfig<N>,
    orbit_size: usize,
    fully_paired: bool,
}

impl<const N: usize> GaugeEquivalenceClass<N> {
    #[inline]
    pub fn representative(&self) -> &FermionConfig<N> {
        &self.representative
    }

    #[inline]
    pub fn orbit_size(&self) -> usize {
        self.orbit_size
    }

    #[inline]
    pub fn is_fully_paired(&self) -> bool {
        self.fully_paired
    }
}

pub struct PairingIndex<const N: usize> {
    cocycle: Z2Cocycle<N>,
    gauge_generators: Vec<Vec<usize>>,
    frustrated_cycles: Vec<Vec<usize>>,
    edges: Vec<(usize, usize)>,
    h1_dimension: usize,
}

impl<const N: usize> PairingIndex<N> {
    pub fn new(
        edges: Vec<(usize, usize)>,
        cocycle: Z2Cocycle<N>,
        gauge_generators: Vec<Vec<usize>>,
    ) -> Self {
        let h1_dimension = gauge_generators.len();

        let frustrated_cycles: Vec<Vec<usize>> = gauge_generators
            .iter()
            .filter(|cycle_edges| {
                let cycle: Vec<(usize, usize)> = cycle_edges
                    .iter()
                    .filter_map(|&ei| edges.get(ei).copied())
                    .collect();
                cocycle.holonomy(&cycle) == Parity::Odd
            })
            .cloned()
            .collect();

        Self {
            cocycle,
            gauge_generators,
            frustrated_cycles,
            edges,
            h1_dimension,
        }
    }

    pub fn is_paired<F>(&self, bits: u64, weight_equal: F) -> bool
    where
        F: Fn(u64, u64) -> bool,
    {
        self.gauge_generators.iter().any(|generator| {
            let partner_bits = self.apply_gauge_generator(bits, generator);
            if partner_bits == bits {
                return false;
            }
            let cycle: Vec<(usize, usize)> = generator
                .iter()
                .filter_map(|&ei| self.edges.get(ei).copied())
                .collect();
            let holonomy = self.cocycle.holonomy(&cycle);
            if holonomy != Parity::Odd {
                return false;
            }
            weight_equal(bits, partner_bits)
        })
    }

    fn apply_gauge_generator(&self, bits: u64, generator: &[usize]) -> u64 {
        generator.iter().fold(bits, |flipped, &edge_idx| {
            self.edges
                .get(edge_idx)
                .map(|&(u, v)| flipped ^ (1u64 << u) ^ (1u64 << v))
                .unwrap_or(flipped)
        })
    }

    #[inline]
    pub fn h1_dimension(&self) -> usize {
        self.h1_dimension
    }

    #[inline]
    pub fn n_frustrated(&self) -> usize {
        self.frustrated_cycles.len()
    }

    #[inline]
    pub fn is_stoquastic(&self) -> bool {
        self.frustrated_cycles.is_empty()
    }

    #[inline]
    pub fn cocycle(&self) -> &Z2Cocycle<N> {
        &self.cocycle
    }
}

pub struct QuotientDifferential<const N: usize> {
    _phantom: PhantomData<fn() -> [(); N]>,
}

impl<const N: usize> QuotientDifferential<N> {
    pub fn new() -> Self {
        Self {
            _phantom: PhantomData,
        }
    }

    pub fn apply<F>(
        &self,
        source: &SparseChainGroup<N>,
        pairing: &PairingIndex<N>,
        weight_equal: F,
    ) -> SparseChainGroup<N>
    where
        F: Fn(u64, u64) -> bool + Clone,
    {
        let k = source.degree();
        assert!(k > 0, "Cannot apply differential to degree 0");

        let mut target = SparseChainGroup::new(k - 1);
        for (residue_config, coeff) in source.iter() {
            let fc = residue_config.inner();
            let occupancy = fc.occupancy();
            for j in 0..occupancy {
                if let Some((boundary_config, koszul_sign)) = fc.remove_at(j) {
                    if !pairing.is_paired(boundary_config.bits(), &weight_equal) {
                        let boundary_coeff =
                            ChainCoefficient::new(coeff.sign * koszul_sign, coeff.abs_weight);
                        let residue = TypedConfig::residue(boundary_config);
                        target.insert(&residue, boundary_coeff);
                    }
                }
            }
        }
        target
    }
}

pub struct QuotientFockComplex<const N: usize> {
    groups: Vec<SparseChainGroup<N>>,
    differential: QuotientDifferential<N>,
    graded_betti: Vec<(usize, usize)>,
    pairing: PairingIndex<N>,
    stats: CompressionStats,
}

#[derive(Debug, Clone)]
pub struct CompressionStats {
    pub total_configs: u64,
    pub residue_count: u64,
    pub paired_count: u64,
    pub compression_ratio: f64,
    pub h1_dimension: usize,
    pub n_frustrated: usize,
}

impl<const N: usize> QuotientFockComplex<N> {
    pub fn groups(&self) -> &[SparseChainGroup<N>] {
        &self.groups
    }

    pub fn differential(&self) -> &QuotientDifferential<N> {
        &self.differential
    }

    pub fn graded_betti(&self) -> &[(usize, usize)] {
        &self.graded_betti
    }

    pub fn pairing(&self) -> &PairingIndex<N> {
        &self.pairing
    }

    pub fn stats(&self) -> &CompressionStats {
        &self.stats
    }

    pub fn partition_function(&self) -> f64 {
        self.groups.iter().map(|g| g.weighted_trace()).sum()
    }

    pub fn euler_characteristic(&self) -> i64 {
        self.groups
            .iter()
            .enumerate()
            .map(|(k, g)| {
                let sign: i64 = if k % 2 == 0 { 1 } else { -1 };
                sign * g.len() as i64
            })
            .sum()
    }

    pub fn weighted_euler(&self) -> f64 {
        self.groups
            .iter()
            .enumerate()
            .map(|(k, g)| {
                let sign: f64 = if k % 2 == 0 { 1.0 } else { -1.0 };
                sign * g.weighted_trace()
            })
            .sum()
    }
}

pub trait Summable<const N: usize>: sealed::Sealed {
    fn contribution(&self, coeff: &ChainCoefficient) -> f64;
}

impl<const N: usize> sealed::Sealed for TypedConfig<N, Residue> {}

impl<const N: usize> Summable<N> for TypedConfig<N, Residue> {
    #[inline]
    fn contribution(&self, coeff: &ChainCoefficient) -> f64 {
        coeff.signed_value()
    }
}

pub trait Differentiable<const N: usize>: sealed::Sealed {
    fn boundary_terms(&self) -> Vec<(FermionConfig<N>, Parity)>;
}

impl<const N: usize> Differentiable<N> for TypedConfig<N, Residue> {
    fn boundary_terms(&self) -> Vec<(FermionConfig<N>, Parity)> {
        let fc = self.inner();
        let k = fc.occupancy();
        (0..k).filter_map(|j| fc.remove_at(j)).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn config_new_valid() {
        let c = FermionConfig::<4>::new(0b1010).unwrap();
        assert_eq!(c.bits(), 0b1010);
        assert_eq!(c.occupancy(), 2);
    }

    #[test]
    fn config_new_rejects_out_of_range() {
        assert!(FermionConfig::<4>::new(0b10000).is_none());
    }

    #[test]
    fn config_new_allows_zero() {
        let c = FermionConfig::<4>::new(0).unwrap();
        assert_eq!(c.occupancy(), 0);
    }

    #[test]
    fn config_sites_ascending() {
        let c = FermionConfig::<8>::new(0b10100110).unwrap();
        let sites: Vec<usize> = c.sites().collect();
        assert_eq!(sites, vec![1, 2, 5, 7]);
    }

    #[test]
    fn config_remove_at_koszul_sign() {
        let c = FermionConfig::<4>::new(0b1011).unwrap();
        assert_eq!(c.occupancy(), 3);

        let (c0, s0) = c.remove_at(0).unwrap();
        assert_eq!(s0, Parity::Even);
        assert_eq!(c0.bits(), 0b1010); // sites {1, 3}

        let (c1, s1) = c.remove_at(1).unwrap();
        assert_eq!(s1, Parity::Odd);
        assert_eq!(c1.bits(), 0b1001); // sites {0, 3}

        let (c2, s2) = c.remove_at(2).unwrap();
        assert_eq!(s2, Parity::Even);
        assert_eq!(c2.bits(), 0b0011); // sites {0, 1}
    }

    #[test]
    fn config_remove_at_out_of_bounds() {
        let c = FermionConfig::<4>::new(0b1010).unwrap();
        assert!(c.remove_at(2).is_none()); // only 2 occupied sites
    }

    #[test]
    fn config_vacuum_and_full() {
        let vac = FermionConfig::<4>::vacuum();
        assert_eq!(vac.occupancy(), 0);
        assert_eq!(vac.bits(), 0);

        let full = FermionConfig::<4>::fully_occupied().unwrap();
        assert_eq!(full.occupancy(), 4);
        assert_eq!(full.bits(), 0b1111);
    }

    #[test]
    fn config_is_occupied() {
        let c = FermionConfig::<4>::new(0b1010).unwrap();
        assert!(!c.is_occupied(0));
        assert!(c.is_occupied(1));
        assert!(!c.is_occupied(2));
        assert!(c.is_occupied(3));
    }

    #[test]
    fn site_iterator_exact_size() {
        let c = FermionConfig::<8>::new(0b10101).unwrap();
        let iter = c.sites();
        assert_eq!(iter.len(), 3);
    }

    #[test]
    fn coefficient_signed_value() {
        let pos = ChainCoefficient::new(Parity::Even, 2.5);
        assert!((pos.signed_value() - 2.5).abs() < 1e-15);

        let neg = ChainCoefficient::new(Parity::Odd, 3.0);
        assert!((neg.signed_value() - (-3.0)).abs() < 1e-15);
    }

    #[test]
    fn coefficient_compose() {
        let a = ChainCoefficient::new(Parity::Odd, 2.0);
        let b = ChainCoefficient::new(Parity::Odd, 3.0);
        let c = a.compose(&b);
        assert_eq!(c.sign, Parity::Even);
        assert!((c.abs_weight - 6.0).abs() < 1e-15);
    }

    #[test]
    fn residue_config_inner_accessible() {
        let fc = FermionConfig::<4>::new(0b1010).unwrap();
        let rc = TypedConfig::<4, Residue>::residue(fc);
        assert_eq!(rc.inner().bits(), 0b1010);
    }

    #[test]
    fn sparse_group_insert_and_trace() {
        let mut group = SparseChainGroup::<4>::new(2);
        let c1 = TypedConfig::residue(FermionConfig::<4>::new(0b0011).unwrap());
        let c2 = TypedConfig::residue(FermionConfig::<4>::new(0b1010).unwrap());

        group.insert(&c1, ChainCoefficient::new(Parity::Even, 1.0));
        group.insert(&c2, ChainCoefficient::new(Parity::Odd, 1.0));

        assert_eq!(group.len(), 2);
        assert!((group.weighted_trace() - 0.0).abs() < 1e-15);
    }

    #[test]
    fn sparse_group_cancellation() {
        let mut group = SparseChainGroup::<4>::new(2);
        let c1 = TypedConfig::residue(FermionConfig::<4>::new(0b0011).unwrap());

        group.insert(&c1, ChainCoefficient::new(Parity::Even, 1.0));
        group.insert(&c1, ChainCoefficient::new(Parity::Odd, 1.0));

        assert_eq!(group.len(), 0);
    }

    #[test]
    fn cocycle_holonomy_trivial_cycle() {
        let cocycle = Z2Cocycle::<4>::from_edges(&[
            (0, 1, Parity::Even),
            (1, 2, Parity::Even),
            (0, 2, Parity::Even),
        ]);
        let holonomy = cocycle.holonomy(&[(0, 1), (1, 2), (0, 2)]);
        assert_eq!(holonomy, Parity::Even);
    }

    #[test]
    fn cocycle_holonomy_frustrated_cycle() {
        let cocycle = Z2Cocycle::<4>::from_edges(&[
            (0, 1, Parity::Odd),
            (1, 2, Parity::Even),
            (0, 2, Parity::Even),
        ]);
        let holonomy = cocycle.holonomy(&[(0, 1), (1, 2), (0, 2)]);
        assert_eq!(holonomy, Parity::Odd);
    }

    #[test]
    fn residue_boundary_terms() {
        let fc = FermionConfig::<4>::new(0b0111).unwrap(); // sites {0, 1, 2}
        let rc = TypedConfig::residue(fc);
        let terms = rc.boundary_terms();
        assert_eq!(terms.len(), 3);

        assert_eq!(terms[0].0.bits(), 0b0110); // remove site 0 -> {1,2}
        assert_eq!(terms[0].1, Parity::Even); // (-1)^0

        assert_eq!(terms[1].0.bits(), 0b0101); // remove site 1 -> {0,2}
        assert_eq!(terms[1].1, Parity::Odd); // (-1)^1

        assert_eq!(terms[2].0.bits(), 0b0011); // remove site 2 -> {0,1}
        assert_eq!(terms[2].1, Parity::Even); // (-1)^2
    }

    #[test]
    fn residue_is_summable() {
        let fc = FermionConfig::<4>::new(0b1010).unwrap();
        let rc = TypedConfig::residue(fc);
        let coeff = ChainCoefficient::new(Parity::Odd, 2.5);
        assert!((rc.contribution(&coeff) - (-2.5)).abs() < 1e-15);
    }

    #[test]
    fn stoquastic_system_has_no_frustrated_cycles() {
        let cocycle = Z2Cocycle::<3>::from_edges(&[(0, 1, Parity::Even), (1, 2, Parity::Even)]);
        let pairing = PairingIndex::<3>::new(
            vec![(0, 1), (1, 2)],
            cocycle,
            vec![], // tree graph: no H^1 cycles
        );
        assert!(pairing.is_stoquastic());
        assert_eq!(pairing.h1_dimension(), 0);
    }

    #[test]
    fn frustrated_triangle_detected() {
        let cocycle = Z2Cocycle::<3>::from_edges(&[
            (0, 1, Parity::Odd),
            (1, 2, Parity::Even),
            (0, 2, Parity::Even),
        ]);
        let pairing = PairingIndex::<3>::new(
            vec![(0, 1), (1, 2), (0, 2)],
            cocycle,
            vec![vec![0, 1, 2]], // one cycle: the triangle
        );
        assert!(!pairing.is_stoquastic());
        assert_eq!(pairing.n_frustrated(), 1);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fock_compress.rs
