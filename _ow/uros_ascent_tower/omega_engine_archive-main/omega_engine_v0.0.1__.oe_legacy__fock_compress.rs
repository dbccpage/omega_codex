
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
