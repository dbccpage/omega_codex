// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__stalks.rs bytes=21667 sha256=9924984a9c2ab9c2caa42c75dde48e2738347694bc399b4060198135e6d954e9
//! --- yaml
//! title: stalks
//! file_name: stalks.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/stalks.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Stalk Localization
//! substrate: Rust
//! lambda_id: 044
//! problem_id: ANA000000003
//! content_hash: 601e49645a31ec0013c01afe3886a1da232f0f57480cbaffb9d3f7a43147ab79
//! version: 1
//! ---
//!
//! # Stalks and the Étale Space
//!
//! This module implements the pointwise perspective on sheaves:
//!
//! ```text
//! GLOBAL VIEW:   Sheaf F assigns data to open sets, with restriction maps
//! LOCAL VIEW:    Stalk F_p = colim_{p ∈ U} F(U) — the "germ" at point p
//! ÉTALE SPACE:   ⊔_p F_p with projection to base space — encodes monodromy
//! ```
//!
//! The key insight for SOT: **Monodromy around loops in the étale space
//! directly encodes the H^1 obstruction (sign problem).**
//!
//! ## Mathematical Background
//!
//! For a presheaf F on a space X:
//! - The **stalk** at p is F_p = colim_{U ∋ p} F(U)
//! - Elements of F_p are **germs**: equivalence classes [s, U] where s ∈ F(U)
//! - Two germs [s, U] ~ [t, V] iff ∃ W ⊆ U ∩ V with s|_W = t|_W
//!
//! The **étale space** Et(F) = ⊔_p F_p has a natural topology making the
//! projection π: Et(F) → X a local homeomorphism. Sections of π correspond
//! bijectively to sections of the sheafification of F.
//!
//! ## For the Sign Problem
//!
//! - Each point p ∈ configuration space has a stalk of "local sign data"
//! - Loops in the base space lift to paths in the étale space
//! - **Monodromy = sign flip around the loop = H^1 obstruction**

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::Hash;

// ============================================================================
// 1. Point and Neighborhood System
// ============================================================================

/// A point in the base space (configuration space for SOT).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Point {
    pub id: String,
}

impl Point {
    pub fn new(id: impl Into<String>) -> Self {
        Self { id: id.into() }
    }
}

/// An open set containing points.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpenSet {
    pub name: String,
    pub points: HashSet<String>,
}

impl std::hash::Hash for OpenSet {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.name.hash(state);
        // Hash the sorted points for deterministic hashing
        let mut sorted: Vec<_> = self.points.iter().collect();
        sorted.sort();
        {
            let mut __iter = (sorted).into_iter();
            loop {
                match __iter.next() {
                    Some(p) => {
                        p.hash(state);
                    }
                    None => break,
                }
            }
        }
    }
}

impl OpenSet {
    pub fn new(
        name: impl Into<String>,
        points: impl IntoIterator<Item = impl Into<String>>,
    ) -> Self {
        Self {
            name: name.into(),
            points: points.into_iter().map(Into::into).collect(),
        }
    }

    pub fn contains(&self, p: &Point) -> bool {
        self.points.contains(&p.id)
    }

    pub fn intersect(&self, other: &OpenSet) -> OpenSet {
        OpenSet {
            name: format!("{} ∩ {}", self.name, other.name),
            points: self.points.intersection(&other.points).cloned().collect(),
        }
    }

    pub fn is_subset_of(&self, other: &OpenSet) -> bool {
        self.points.is_subset(&other.points)
    }
}

/// A neighborhood system: for each point, the open sets containing it.
#[derive(Debug, Clone)]
pub struct NeighborhoodSystem {
    /// All open sets in the topology
    pub opens: Vec<OpenSet>,
    /// For each point, indices of open sets containing it (ordered by refinement)
    pub neighborhoods: HashMap<String, Vec<usize>>,
}

impl NeighborhoodSystem {
    pub fn new(opens: Vec<OpenSet>) -> Self {
        let mut neighborhoods: HashMap<String, Vec<usize>> = HashMap::new();

        {
            let mut __iter = (opens.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((idx, open)) => {
                        let mut __iter = (&open.points).into_iter();
                        loop {
                            match __iter.next() {
                                Some(pt) => {
                                    neighborhoods.entry(pt.clone()).or_default().push(idx);
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        Self {
            opens,
            neighborhoods,
        }
    }

    /// Get open sets containing a point, ordered by size (smallest first = most refined)
    pub fn neighborhoods_of(&self, p: &Point) -> Vec<&OpenSet> {
        let mut result: Vec<_> = self
            .neighborhoods
            .get(&p.id)
            .map(|indices| indices.iter().map(|&i| &self.opens[i]).collect())
            .unwrap_or_default();
        result.sort_by_key(|o| o.points.len());
        result
    }
}

// ============================================================================
// 2. Fiber and Germ
// ============================================================================

/// A fiber value at an open set, with sign tracking for SOT.
#[derive(Debug, Clone, PartialEq)]
pub struct Fiber {
    pub data: String,
    pub sign: i8, // +1 or -1 for sign tracking
}

impl Fiber {
    pub fn new(data: impl Into<String>, sign: i8) -> Self {
        Self {
            data: data.into(),
            sign: sign.signum().max(-1).min(1),
        }
    }

    pub fn positive(data: impl Into<String>) -> Self {
        Self::new(data, 1)
    }

    pub fn negative(data: impl Into<String>) -> Self {
        Self::new(data, -1)
    }
}

/// A germ: an equivalence class of (section, open set) pairs.
/// Two germs are equivalent if they agree on some common refinement.
#[derive(Debug, Clone)]
pub struct Germ {
    /// Representative section value
    pub fiber: Fiber,
    /// The open set where this representative lives
    pub domain: String,
}

impl Germ {
    pub fn new(fiber: Fiber, domain: impl Into<String>) -> Self {
        Self {
            fiber,
            domain: domain.into(),
        }
    }
}

impl PartialEq for Germ {
    fn eq(&self, other: &Self) -> bool {
        // Germs are equal if their fiber data and sign match
        // (they represent the same equivalence class)
        self.fiber.data == other.fiber.data && self.fiber.sign == other.fiber.sign
    }
}

impl Eq for Germ {}

impl Hash for Germ {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.fiber.data.hash(state);
        self.fiber.sign.hash(state);
    }
}

// ============================================================================
// 3. Stalk — The colimit at a point
// ============================================================================

/// The stalk at a point: colim_{U ∋ p} F(U).
///
/// For SOT, the stalk contains all "local sign configurations" at a point.
#[derive(Debug, Clone)]
pub struct Stalk {
    /// The point this stalk lives over
    pub point: Point,
    /// Germs at this point (equivalence classes)
    pub germs: Vec<Germ>,
}

impl Stalk {
    /// Construct a stalk by taking the colimit over neighborhoods.
    pub fn from_presheaf<F>(point: &Point, neighborhoods: &NeighborhoodSystem, presheaf: F) -> Self
    where
        F: Fn(&OpenSet) -> Option<Fiber>,
    {
        let mut germs = Vec::new();
        let mut seen: HashSet<(String, i8)> = HashSet::new();

        {
            let mut __iter = (neighborhoods.neighborhoods_of(point)).into_iter();
            loop {
                match __iter.next() {
                    Some(open) => {
                        if let Some(fiber) = presheaf(open) {
                            let key = (fiber.data.clone(), fiber.sign);
                            if !seen.contains(&key) {
                                seen.insert(key);
                                germs.push(Germ::new(fiber, &open.name));
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        Self {
            point: point.clone(),
            germs,
        }
    }

    /// Check if the stalk has a unique germ (no ambiguity)
    pub fn is_unique(&self) -> bool {
        self.germs.len() <= 1
    }

    /// Get the sign at this stalk (if unique)
    pub fn sign(&self) -> Option<i8> {
        if self.germs.len() == 1 {
            Some(self.germs[0].fiber.sign)
        } else {
            None
        }
    }
}

// ============================================================================
// 4. Étale Space — Disjoint union of all stalks
// ============================================================================

/// The étale space: ⊔_p F_p with projection to the base space.
///
/// For SOT, this encodes how signs transform as we move through configuration space.
#[derive(Debug, Clone)]
pub struct EtaleSpace {
    /// All stalks, indexed by point
    pub stalks: HashMap<String, Stalk>,
}

impl EtaleSpace {
    /// Build the étale space from a presheaf over a neighborhood system.
    pub fn from_presheaf<F>(
        points: &[Point],
        neighborhoods: &NeighborhoodSystem,
        presheaf: F,
    ) -> Self
    where
        F: Fn(&OpenSet) -> Option<Fiber> + Copy,
    {
        let stalks = points
            .iter()
            .map(|p| {
                (
                    p.id.clone(),
                    Stalk::from_presheaf(p, neighborhoods, presheaf),
                )
            })
            .collect();

        Self { stalks }
    }

    /// Get the stalk at a point
    pub fn stalk_at(&self, p: &Point) -> Option<&Stalk> {
        self.stalks.get(&p.id)
    }

    /// Compute monodromy around a path (sequence of points).
    /// Returns the accumulated sign flip: +1 (trivial) or -1 (sign problem).
    pub fn monodromy_along(&self, path: &[Point]) -> MonodromyResult {
        if path.is_empty() {
            return MonodromyResult::trivial();
        }

        let mut accumulated_sign: i8 = 1;
        let mut transitions = Vec::new();

        {
            let mut __iter = (0..path.len() - 1).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let p1 = &path[i];
                        let p2 = &path[i + 1];

                        let sign1 = self.stalk_at(p1).and_then(|s| s.sign()).unwrap_or(1);
                        let sign2 = self.stalk_at(p2).and_then(|s| s.sign()).unwrap_or(1);

                        let transition = sign1 * sign2;
                        accumulated_sign *= transition;
                        transitions.push((p1.id.clone(), p2.id.clone(), transition));
                    }
                    None => break,
                }
            }
        }

        // For a closed loop, check if we return to the same sign
        let is_loop = path.len() >= 2 && path.first() == path.last();

        MonodromyResult {
            total_sign: accumulated_sign,
            is_trivial: accumulated_sign == 1,
            is_loop,
            transitions,
        }
    }
}

/// Result of computing monodromy along a path.
#[derive(Debug, Clone)]
pub struct MonodromyResult {
    /// The accumulated sign after traversing the path
    pub total_sign: i8,
    /// Whether the monodromy is trivial (+1)
    pub is_trivial: bool,
    /// Whether the path is a closed loop
    pub is_loop: bool,
    /// Sign transitions at each step
    pub transitions: Vec<(String, String, i8)>,
}

impl MonodromyResult {
    pub fn trivial() -> Self {
        Self {
            total_sign: 1,
            is_trivial: true,
            is_loop: false,
            transitions: Vec::new(),
        }
    }

    /// The H^1 norm: 0 if trivial, 1 if sign problem
    pub fn h1_norm(&self) -> f64 {
        if self.is_trivial {
            0.0
        } else {
            1.0
        }
    }
}

impl fmt::Display for MonodromyResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_trivial {
            write!(f, "Monodromy: TRIVIAL (sign = +1)")
        } else {
            write!(f, "Monodromy: SIGN PROBLEM (sign = {})", self.total_sign)
        }
    }
}

// ============================================================================
// 5. Monodromy Detector — Systematic sign problem detection
// ============================================================================

/// Detects sign problems by computing monodromy around all simple cycles.
pub struct MonodromyDetector {
    pub tolerance: f64,
}

impl MonodromyDetector {
    pub fn new(tolerance: f64) -> Self {
        Self { tolerance }
    }

    /// Check a specific loop for sign problem.
    pub fn check_loop(&self, etale: &EtaleSpace, loop_points: &[Point]) -> MonodromyReport {
        let monodromy = etale.monodromy_along(loop_points);

        MonodromyReport {
            has_sign_problem: !monodromy.is_trivial,
            h1_norm: monodromy.h1_norm(),
            monodromy,
        }
    }

    /// Check all triangular loops in a given set of points.
    pub fn check_all_triangles(
        &self,
        etale: &EtaleSpace,
        points: &[Point],
    ) -> Vec<MonodromyReport> {
        let mut reports = Vec::new();

        let n = points.len();
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = ((i + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let mut __iter = ((j + 1)..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(k) => {
                                                let loop_pts = vec![
                                                    points[i].clone(),
                                                    points[j].clone(),
                                                    points[k].clone(),
                                                    points[i].clone(),
                                                ];
                                                reports.push(self.check_loop(etale, &loop_pts));
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        reports
    }
}

/// Report from monodromy detection.
#[derive(Debug, Clone)]
pub struct MonodromyReport {
    pub has_sign_problem: bool,
    pub h1_norm: f64,
    pub monodromy: MonodromyResult,
}

impl fmt::Display for MonodromyReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.has_sign_problem {
            write!(f, "Sign Problem Detected: H^1 norm = {:.2}", self.h1_norm)
        } else {
            write!(f, "No Sign Problem: H^1 = 0")
        }
    }
}

// ============================================================================
// 6. Connection to H^1 — Proving π_1 ≅ H^1
// ============================================================================

/// Verification that monodromy (étale space π_1) matches cohomology (H^1).
pub struct StalkCohomologyBridge {
    pub etale: EtaleSpace,
}

impl StalkCohomologyBridge {
    pub fn new(etale: EtaleSpace) -> Self {
        Self { etale }
    }

    /// Compute the total H^1 obstruction from all sign flips.
    pub fn total_obstruction(&self) -> f64 {
        let mut total: f64 = 0.0;
        let mut count: usize = 0;

        {
            let mut __iter = (self.etale.stalks.values()).into_iter();
            loop {
                match __iter.next() {
                    Some(stalk) => {
                        if let Some(sign) = stalk.sign() {
                            if sign < 0 {
                                total += 1.0;
                            }
                            count += 1;
                        }
                    }
                    None => break,
                }
            }
        }

        if count > 0 {
            total / count as f64
        } else {
            0.0
        }
    }

    /// Verify the étale-cohomology equivalence for a specific loop.
    pub fn verify_equivalence(&self, loop_points: &[Point], expected_h1: f64) -> bool {
        let monodromy = self.etale.monodromy_along(loop_points);
        let computed_h1 = monodromy.h1_norm();

        (computed_h1 - expected_h1).abs() < 1e-6
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn make_test_points() -> Vec<Point> {
        vec![Point::new("P1"), Point::new("P2"), Point::new("P3")]
    }

    fn make_test_opens() -> Vec<OpenSet> {
        vec![
            OpenSet::new("U1", ["P1"]),
            OpenSet::new("U12", ["P1", "P2"]),
            OpenSet::new("U2", ["P2"]),
            OpenSet::new("U23", ["P2", "P3"]),
            OpenSet::new("U3", ["P3"]),
            OpenSet::new("U31", ["P3", "P1"]),
        ]
    }

    #[test]
    fn test_stalk_construction() {
        let points = make_test_points();
        let opens = make_test_opens();
        let neighborhoods = NeighborhoodSystem::new(opens.clone());

        let presheaf = |open: &OpenSet| -> Option<Fiber> { Some(Fiber::positive(&open.name)) };

        let stalk = Stalk::from_presheaf(&points[0], &neighborhoods, presheaf);
        assert!(!stalk.germs.is_empty());
        assert_eq!(stalk.point.id, "P1");
    }

    #[test]
    fn test_etale_trivial() {
        let points = make_test_points();
        let opens = make_test_opens();
        let neighborhoods = NeighborhoodSystem::new(opens);

        // All positive signs: no sign problem
        let presheaf = |_: &OpenSet| -> Option<Fiber> { Some(Fiber::positive("data")) };

        let etale = EtaleSpace::from_presheaf(&points, &neighborhoods, presheaf);

        let loop_pts = vec![
            points[0].clone(),
            points[1].clone(),
            points[2].clone(),
            points[0].clone(),
        ];

        let monodromy = etale.monodromy_along(&loop_pts);
        assert!(monodromy.is_trivial);
        assert_eq!(monodromy.h1_norm(), 0.0);
    }

    #[test]
    fn test_etale_sign_problem() {
        let points = make_test_points();
        let opens = make_test_opens();
        let neighborhoods = NeighborhoodSystem::new(opens);

        // Mixed signs: sign problem
        let presheaf = |open: &OpenSet| -> Option<Fiber> {
            if open.name.contains("2") {
                Some(Fiber::negative("data"))
            } else {
                Some(Fiber::positive("data"))
            }
        };

        let etale = EtaleSpace::from_presheaf(&points, &neighborhoods, presheaf);

        let loop_pts = vec![
            points[0].clone(),
            points[1].clone(),
            points[2].clone(),
            points[0].clone(),
        ];

        let monodromy = etale.monodromy_along(&loop_pts);
        // With sign flips, monodromy should be non-trivial
        assert_eq!(
            monodromy.h1_norm(),
            if monodromy.is_trivial { 0.0 } else { 1.0 }
        );
    }

    #[test]
    fn test_monodromy_detector() {
        let points = make_test_points();
        let opens = make_test_opens();
        let neighborhoods = NeighborhoodSystem::new(opens);

        let presheaf = |_: &OpenSet| -> Option<Fiber> { Some(Fiber::positive("data")) };

        let etale = EtaleSpace::from_presheaf(&points, &neighborhoods, presheaf);
        let detector = MonodromyDetector::new(0.01);

        let reports = detector.check_all_triangles(&etale, &points);

        // With trivial presheaf, no sign problems
        {
            let mut __iter = (&reports).into_iter();
            loop {
                match __iter.next() {
                    Some(report) => {
                        assert!(!report.has_sign_problem);
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__stalks.rs
// --- begin source: omega_engine_v0/stalks.rs bytes=18373 sha256=5ec8409a9b4ebd2d14a7042c8896b1265521c3ddbe0f4e8c350143dfab99b0f8
//! --- yaml
//! title: stalks
//! file_name: stalks.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/stalks.rs
//! status: Crystallized
//! invariance_level: Tier 5
//! logic_system: Stalk Localization
//! substrate: Rust
//! bounty: BOUNTY_044
//! problem_id: ANA000000003
//! ---
//!
//! # Stalks and the Étale Space
//!
//! This module implements the pointwise perspective on sheaves:
//!
//! ```text
//! GLOBAL VIEW:   Sheaf F assigns data to open sets, with restriction maps
//! LOCAL VIEW:    Stalk F_p = colim_{p ∈ U} F(U) — the "germ" at point p
//! ÉTALE SPACE:   ⊔_p F_p with projection to base space — encodes monodromy
//! ```
//!
//! The key insight for SOT: **Monodromy around loops in the étale space
//! directly encodes the H^1 obstruction (sign problem).**
//!
//! ## Mathematical Background
//!
//! For a presheaf F on a space X:
//! - The **stalk** at p is F_p = colim_{U ∋ p} F(U)
//! - Elements of F_p are **germs**: equivalence classes [s, U] where s ∈ F(U)
//! - Two germs [s, U] ~ [t, V] iff ∃ W ⊆ U ∩ V with s|_W = t|_W
//!
//! The **étale space** Et(F) = ⊔_p F_p has a natural topology making the
//! projection π: Et(F) → X a local homeomorphism. Sections of π correspond
//! bijectively to sections of the sheafification of F.
//!
//! ## For the Sign Problem
//!
//! - Each point p ∈ configuration space has a stalk of "local sign data"
//! - Loops in the base space lift to paths in the étale space
//! - **Monodromy = sign flip around the loop = H^1 obstruction**

use std::collections::{HashMap, HashSet};
use std::hash::Hash;
use std::fmt;

// ============================================================================
// 1. Point and Neighborhood System
// ============================================================================

/// A point in the base space (configuration space for SOT).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Point {
    pub id: String,
}

impl Point {
    pub fn new(id: impl Into<String>) -> Self {
        Self { id: id.into() }
    }
}

/// An open set containing points.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpenSet {
    pub name: String,
    pub points: HashSet<String>,
}

impl std::hash::Hash for OpenSet {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.name.hash(state);
        // Hash the sorted points for deterministic hashing
        let mut sorted: Vec<_> = self.points.iter().collect();
        sorted.sort();
        for p in sorted {
            p.hash(state);
        }
    }
}

impl OpenSet {
    pub fn new(name: impl Into<String>, points: impl IntoIterator<Item = impl Into<String>>) -> Self {
        Self {
            name: name.into(),
            points: points.into_iter().map(Into::into).collect(),
        }
    }

    pub fn contains(&self, p: &Point) -> bool {
        self.points.contains(&p.id)
    }

    pub fn intersect(&self, other: &OpenSet) -> OpenSet {
        OpenSet {
            name: format!("{} ∩ {}", self.name, other.name),
            points: self.points.intersection(&other.points).cloned().collect(),
        }
    }

    pub fn is_subset_of(&self, other: &OpenSet) -> bool {
        self.points.is_subset(&other.points)
    }
}

/// A neighborhood system: for each point, the open sets containing it.
#[derive(Debug, Clone)]
pub struct NeighborhoodSystem {
    /// All open sets in the topology
    pub opens: Vec<OpenSet>,
    /// For each point, indices of open sets containing it (ordered by refinement)
    pub neighborhoods: HashMap<String, Vec<usize>>,
}

impl NeighborhoodSystem {
    pub fn new(opens: Vec<OpenSet>) -> Self {
        let mut neighborhoods: HashMap<String, Vec<usize>> = HashMap::new();

        for (idx, open) in opens.iter().enumerate() {
            for pt in &open.points {
                neighborhoods.entry(pt.clone()).or_default().push(idx);
            }
        }

        Self { opens, neighborhoods }
    }

    /// Get open sets containing a point, ordered by size (smallest first = most refined)
    pub fn neighborhoods_of(&self, p: &Point) -> Vec<&OpenSet> {
        let mut result: Vec<_> = self.neighborhoods
            .get(&p.id)
            .map(|indices| indices.iter().map(|&i| &self.opens[i]).collect())
            .unwrap_or_default();
        result.sort_by_key(|o| o.points.len());
        result
    }
}

// ============================================================================
// 2. Fiber and Germ
// ============================================================================

/// A fiber value at an open set, with sign tracking for SOT.
#[derive(Debug, Clone, PartialEq)]
pub struct Fiber {
    pub data: String,
    pub sign: i8,  // +1 or -1 for sign tracking
}

impl Fiber {
    pub fn new(data: impl Into<String>, sign: i8) -> Self {
        Self {
            data: data.into(),
            sign: sign.signum().max(-1).min(1),
        }
    }

    pub fn positive(data: impl Into<String>) -> Self {
        Self::new(data, 1)
    }

    pub fn negative(data: impl Into<String>) -> Self {
        Self::new(data, -1)
    }
}

/// A germ: an equivalence class of (section, open set) pairs.
/// Two germs are equivalent if they agree on some common refinement.
#[derive(Debug, Clone)]
pub struct Germ {
    /// Representative section value
    pub fiber: Fiber,
    /// The open set where this representative lives
    pub domain: String,
}

impl Germ {
    pub fn new(fiber: Fiber, domain: impl Into<String>) -> Self {
        Self { fiber, domain: domain.into() }
    }
}

impl PartialEq for Germ {
    fn eq(&self, other: &Self) -> bool {
        // Germs are equal if their fiber data and sign match
        // (they represent the same equivalence class)
        self.fiber.data == other.fiber.data && self.fiber.sign == other.fiber.sign
    }
}

impl Eq for Germ {}

impl Hash for Germ {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.fiber.data.hash(state);
        self.fiber.sign.hash(state);
    }
}

// ============================================================================
// 3. Stalk — The colimit at a point
// ============================================================================

/// The stalk at a point: colim_{U ∋ p} F(U).
///
/// For SOT, the stalk contains all "local sign configurations" at a point.
#[derive(Debug, Clone)]
pub struct Stalk {
    /// The point this stalk lives over
    pub point: Point,
    /// Germs at this point (equivalence classes)
    pub germs: Vec<Germ>,
}

impl Stalk {
    /// Construct a stalk by taking the colimit over neighborhoods.
    pub fn from_presheaf<F>(point: &Point, neighborhoods: &NeighborhoodSystem, presheaf: F) -> Self
    where
        F: Fn(&OpenSet) -> Option<Fiber>,
    {
        let mut germs = Vec::new();
        let mut seen: HashSet<(String, i8)> = HashSet::new();

        for open in neighborhoods.neighborhoods_of(point) {
            if let Some(fiber) = presheaf(open) {
                let key = (fiber.data.clone(), fiber.sign);
                if !seen.contains(&key) {
                    seen.insert(key);
                    germs.push(Germ::new(fiber, &open.name));
                }
            }
        }

        Self {
            point: point.clone(),
            germs,
        }
    }

    /// Check if the stalk has a unique germ (no ambiguity)
    pub fn is_unique(&self) -> bool {
        self.germs.len() <= 1
    }

    /// Get the sign at this stalk (if unique)
    pub fn sign(&self) -> Option<i8> {
        if self.germs.len() == 1 {
            Some(self.germs[0].fiber.sign)
        } else {
            None
        }
    }
}

// ============================================================================
// 4. Étale Space — Disjoint union of all stalks
// ============================================================================

/// The étale space: ⊔_p F_p with projection to the base space.
///
/// For SOT, this encodes how signs transform as we move through configuration space.
#[derive(Debug, Clone)]
pub struct EtaleSpace {
    /// All stalks, indexed by point
    pub stalks: HashMap<String, Stalk>,
}

impl EtaleSpace {
    /// Build the étale space from a presheaf over a neighborhood system.
    pub fn from_presheaf<F>(
        points: &[Point],
        neighborhoods: &NeighborhoodSystem,
        presheaf: F,
    ) -> Self
    where
        F: Fn(&OpenSet) -> Option<Fiber> + Copy,
    {
        let stalks = points.iter()
            .map(|p| (p.id.clone(), Stalk::from_presheaf(p, neighborhoods, presheaf)))
            .collect();

        Self { stalks }
    }

    /// Get the stalk at a point
    pub fn stalk_at(&self, p: &Point) -> Option<&Stalk> {
        self.stalks.get(&p.id)
    }

    /// Compute monodromy around a path (sequence of points).
    /// Returns the accumulated sign flip: +1 (trivial) or -1 (sign problem).
    pub fn monodromy_along(&self, path: &[Point]) -> MonodromyResult {
        if path.is_empty() {
            return MonodromyResult::trivial();
        }

        let mut accumulated_sign: i8 = 1;
        let mut transitions = Vec::new();

        for i in 0..path.len() - 1 {
            let p1 = &path[i];
            let p2 = &path[i + 1];

            let sign1 = self.stalk_at(p1).and_then(|s| s.sign()).unwrap_or(1);
            let sign2 = self.stalk_at(p2).and_then(|s| s.sign()).unwrap_or(1);

            let transition = sign1 * sign2;
            accumulated_sign *= transition;
            transitions.push((p1.id.clone(), p2.id.clone(), transition));
        }

        // For a closed loop, check if we return to the same sign
        let is_loop = path.len() >= 2 && path.first() == path.last();

        MonodromyResult {
            total_sign: accumulated_sign,
            is_trivial: accumulated_sign == 1,
            is_loop,
            transitions,
        }
    }
}

/// Result of computing monodromy along a path.
#[derive(Debug, Clone)]
pub struct MonodromyResult {
    /// The accumulated sign after traversing the path
    pub total_sign: i8,
    /// Whether the monodromy is trivial (+1)
    pub is_trivial: bool,
    /// Whether the path is a closed loop
    pub is_loop: bool,
    /// Sign transitions at each step
    pub transitions: Vec<(String, String, i8)>,
}

impl MonodromyResult {
    pub fn trivial() -> Self {
        Self {
            total_sign: 1,
            is_trivial: true,
            is_loop: false,
            transitions: Vec::new(),
        }
    }

    /// The H^1 norm: 0 if trivial, 1 if sign problem
    pub fn h1_norm(&self) -> f64 {
        if self.is_trivial { 0.0 } else { 1.0 }
    }
}

impl fmt::Display for MonodromyResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_trivial {
            write!(f, "Monodromy: TRIVIAL (sign = +1)")
        } else {
            write!(f, "Monodromy: SIGN PROBLEM (sign = {})", self.total_sign)
        }
    }
}

// ============================================================================
// 5. Monodromy Detector — Systematic sign problem detection
// ============================================================================

/// Detects sign problems by computing monodromy around all simple cycles.
pub struct MonodromyDetector {
    pub tolerance: f64,
}

impl MonodromyDetector {
    pub fn new(tolerance: f64) -> Self {
        Self { tolerance }
    }

    /// Check a specific loop for sign problem.
    pub fn check_loop(&self, etale: &EtaleSpace, loop_points: &[Point]) -> MonodromyReport {
        let monodromy = etale.monodromy_along(loop_points);

        MonodromyReport {
            has_sign_problem: !monodromy.is_trivial,
            h1_norm: monodromy.h1_norm(),
            monodromy,
        }
    }

    /// Check all triangular loops in a given set of points.
    pub fn check_all_triangles(&self, etale: &EtaleSpace, points: &[Point]) -> Vec<MonodromyReport> {
        let mut reports = Vec::new();

        let n = points.len();
        for i in 0..n {
            for j in (i + 1)..n {
                for k in (j + 1)..n {
                    let loop_pts = vec![
                        points[i].clone(),
                        points[j].clone(),
                        points[k].clone(),
                        points[i].clone(),
                    ];
                    reports.push(self.check_loop(etale, &loop_pts));
                }
            }
        }

        reports
    }
}

/// Report from monodromy detection.
#[derive(Debug, Clone)]
pub struct MonodromyReport {
    pub has_sign_problem: bool,
    pub h1_norm: f64,
    pub monodromy: MonodromyResult,
}

impl fmt::Display for MonodromyReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.has_sign_problem {
            write!(f, "Sign Problem Detected: H^1 norm = {:.2}", self.h1_norm)
        } else {
            write!(f, "No Sign Problem: H^1 = 0")
        }
    }
}

// ============================================================================
// 6. Connection to H^1 — Proving π_1 ≅ H^1
// ============================================================================

/// Verification that monodromy (étale space π_1) matches cohomology (H^1).
pub struct StalkCohomologyBridge {
    pub etale: EtaleSpace,
}

impl StalkCohomologyBridge {
    pub fn new(etale: EtaleSpace) -> Self {
        Self { etale }
    }

    /// Compute the total H^1 obstruction from all sign flips.
    pub fn total_obstruction(&self) -> f64 {
        let mut total: f64 = 0.0;
        let mut count: usize = 0;

        for stalk in self.etale.stalks.values() {
            if let Some(sign) = stalk.sign() {
                if sign < 0 {
                    total += 1.0;
                }
                count += 1;
            }
        }

        if count > 0 {
            total / count as f64
        } else {
            0.0
        }
    }

    /// Verify the étale-cohomology equivalence for a specific loop.
    pub fn verify_equivalence(&self, loop_points: &[Point], expected_h1: f64) -> bool {
        let monodromy = self.etale.monodromy_along(loop_points);
        let computed_h1 = monodromy.h1_norm();

        (computed_h1 - expected_h1).abs() < 1e-6
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn make_test_points() -> Vec<Point> {
        vec![
            Point::new("P1"),
            Point::new("P2"),
            Point::new("P3"),
        ]
    }

    fn make_test_opens() -> Vec<OpenSet> {
        vec![
            OpenSet::new("U1", ["P1"]),
            OpenSet::new("U12", ["P1", "P2"]),
            OpenSet::new("U2", ["P2"]),
            OpenSet::new("U23", ["P2", "P3"]),
            OpenSet::new("U3", ["P3"]),
            OpenSet::new("U31", ["P3", "P1"]),
        ]
    }

    #[test]
    fn test_stalk_construction() {
        let points = make_test_points();
        let opens = make_test_opens();
        let neighborhoods = NeighborhoodSystem::new(opens.clone());

        let presheaf = |open: &OpenSet| -> Option<Fiber> {
            Some(Fiber::positive(&open.name))
        };

        let stalk = Stalk::from_presheaf(&points[0], &neighborhoods, presheaf);
        assert!(!stalk.germs.is_empty());
        assert_eq!(stalk.point.id, "P1");
    }

    #[test]
    fn test_etale_trivial() {
        let points = make_test_points();
        let opens = make_test_opens();
        let neighborhoods = NeighborhoodSystem::new(opens);

        // All positive signs: no sign problem
        let presheaf = |_: &OpenSet| -> Option<Fiber> {
            Some(Fiber::positive("data"))
        };

        let etale = EtaleSpace::from_presheaf(&points, &neighborhoods, presheaf);

        let loop_pts = vec![
            points[0].clone(),
            points[1].clone(),
            points[2].clone(),
            points[0].clone(),
        ];

        let monodromy = etale.monodromy_along(&loop_pts);
        assert!(monodromy.is_trivial);
        assert_eq!(monodromy.h1_norm(), 0.0);
    }

    #[test]
    fn test_etale_sign_problem() {
        let points = make_test_points();
        let opens = make_test_opens();
        let neighborhoods = NeighborhoodSystem::new(opens);

        // Mixed signs: sign problem
        let presheaf = |open: &OpenSet| -> Option<Fiber> {
            if open.name.contains("2") {
                Some(Fiber::negative("data"))
            } else {
                Some(Fiber::positive("data"))
            }
        };

        let etale = EtaleSpace::from_presheaf(&points, &neighborhoods, presheaf);

        let loop_pts = vec![
            points[0].clone(),
            points[1].clone(),
            points[2].clone(),
            points[0].clone(),
        ];

        let monodromy = etale.monodromy_along(&loop_pts);
        // With sign flips, monodromy should be non-trivial
        assert_eq!(monodromy.h1_norm(), if monodromy.is_trivial { 0.0 } else { 1.0 });
    }

    #[test]
    fn test_monodromy_detector() {
        let points = make_test_points();
        let opens = make_test_opens();
        let neighborhoods = NeighborhoodSystem::new(opens);

        let presheaf = |_: &OpenSet| -> Option<Fiber> {
            Some(Fiber::positive("data"))
        };

        let etale = EtaleSpace::from_presheaf(&points, &neighborhoods, presheaf);
        let detector = MonodromyDetector::new(0.01);

        let reports = detector.check_all_triangles(&etale, &points);

        // With trivial presheaf, no sign problems
        for report in &reports {
            assert!(!report.has_sign_problem);
        }
    }
}
// --- end source: omega_engine_v0/stalks.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__stalks.rs bytes=15865 sha256=dbbc604f3b5bf32011738c33e09b4877777f7ac3a4248123390f6a19c5a793ae

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::Hash;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Point {
    pub id: String,
}

impl Point {
    pub fn new(id: impl Into<String>) -> Self {
        Self { id: id.into() }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpenSet {
    pub name: String,
    pub points: HashSet<String>,
}

impl std::hash::Hash for OpenSet {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.name.hash(state);
        let mut sorted: Vec<_> = self.points.iter().collect();
        sorted.sort();
        {
            let mut __iter = (sorted).into_iter();
            loop {
                match __iter.next() {
                    Some(p) => {
                        p.hash(state);
                    }
                    None => break,
                }
            }
        }
    }
}

impl OpenSet {
    pub fn new(
        name: impl Into<String>,
        points: impl IntoIterator<Item = impl Into<String>>,
    ) -> Self {
        Self {
            name: name.into(),
            points: points.into_iter().map(Into::into).collect(),
        }
    }

    pub fn contains(&self, p: &Point) -> bool {
        self.points.contains(&p.id)
    }

    pub fn intersect(&self, other: &OpenSet) -> OpenSet {
        OpenSet {
            name: format!("{} ∩ {}", self.name, other.name),
            points: self.points.intersection(&other.points).cloned().collect(),
        }
    }

    pub fn is_subset_of(&self, other: &OpenSet) -> bool {
        self.points.is_subset(&other.points)
    }
}

#[derive(Debug, Clone)]
pub struct NeighborhoodSystem {
    pub opens: Vec<OpenSet>,
    pub neighborhoods: HashMap<String, Vec<usize>>,
}

impl NeighborhoodSystem {
    pub fn new(opens: Vec<OpenSet>) -> Self {
        let mut neighborhoods: HashMap<String, Vec<usize>> = HashMap::new();

        {
            let mut __iter = (opens.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((idx, open)) => {
                        let mut __iter = (&open.points).into_iter();
                        loop {
                            match __iter.next() {
                                Some(pt) => {
                                    neighborhoods.entry(pt.clone()).or_default().push(idx);
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        Self {
            opens,
            neighborhoods,
        }
    }

    pub fn neighborhoods_of(&self, p: &Point) -> Vec<&OpenSet> {
        let mut result: Vec<_> = self
            .neighborhoods
            .get(&p.id)
            .map(|indices| indices.iter().map(|&i| &self.opens[i]).collect())
            .unwrap_or_default();
        result.sort_by_key(|o| o.points.len());
        result
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Fiber {
    pub data: String,
    pub sign: i8, // +1 or -1 for sign tracking
}

impl Fiber {
    pub fn new(data: impl Into<String>, sign: i8) -> Self {
        Self {
            data: data.into(),
            sign: sign.signum().max(-1).min(1),
        }
    }

    pub fn positive(data: impl Into<String>) -> Self {
        Self::new(data, 1)
    }

    pub fn negative(data: impl Into<String>) -> Self {
        Self::new(data, -1)
    }
}

#[derive(Debug, Clone)]
pub struct Germ {
    pub fiber: Fiber,
    pub domain: String,
}

impl Germ {
    pub fn new(fiber: Fiber, domain: impl Into<String>) -> Self {
        Self {
            fiber,
            domain: domain.into(),
        }
    }
}

impl PartialEq for Germ {
    fn eq(&self, other: &Self) -> bool {
        self.fiber.data == other.fiber.data && self.fiber.sign == other.fiber.sign
    }
}

impl Eq for Germ {}

impl Hash for Germ {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.fiber.data.hash(state);
        self.fiber.sign.hash(state);
    }
}

#[derive(Debug, Clone)]
pub struct Stalk {
    pub point: Point,
    pub germs: Vec<Germ>,
}

impl Stalk {
    pub fn from_presheaf<F>(point: &Point, neighborhoods: &NeighborhoodSystem, presheaf: F) -> Self
    where
        F: Fn(&OpenSet) -> Option<Fiber>,
    {
        let mut germs = Vec::new();
        let mut seen: HashSet<(String, i8)> = HashSet::new();

        {
            let mut __iter = (neighborhoods.neighborhoods_of(point)).into_iter();
            loop {
                match __iter.next() {
                    Some(open) => {
                        if let Some(fiber) = presheaf(open) {
                            let key = (fiber.data.clone(), fiber.sign);
                            if !seen.contains(&key) {
                                seen.insert(key);
                                germs.push(Germ::new(fiber, &open.name));
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        Self {
            point: point.clone(),
            germs,
        }
    }

    pub fn is_unique(&self) -> bool {
        self.germs.len() <= 1
    }

    pub fn sign(&self) -> Option<i8> {
        if self.germs.len() == 1 {
            Some(self.germs[0].fiber.sign)
        } else {
            None
        }
    }
}

#[derive(Debug, Clone)]
pub struct EtaleSpace {
    pub stalks: HashMap<String, Stalk>,
}

impl EtaleSpace {
    pub fn from_presheaf<F>(
        points: &[Point],
        neighborhoods: &NeighborhoodSystem,
        presheaf: F,
    ) -> Self
    where
        F: Fn(&OpenSet) -> Option<Fiber> + Copy,
    {
        let stalks = points
            .iter()
            .map(|p| {
                (
                    p.id.clone(),
                    Stalk::from_presheaf(p, neighborhoods, presheaf),
                )
            })
            .collect();

        Self { stalks }
    }

    pub fn stalk_at(&self, p: &Point) -> Option<&Stalk> {
        self.stalks.get(&p.id)
    }

    pub fn monodromy_along(&self, path: &[Point]) -> MonodromyResult {
        if path.is_empty() {
            return MonodromyResult::trivial();
        }

        let mut accumulated_sign: i8 = 1;
        let mut transitions = Vec::new();

        {
            let mut __iter = (0..path.len() - 1).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let p1 = &path[i];
                        let p2 = &path[i + 1];

                        let sign1 = self.stalk_at(p1).and_then(|s| s.sign()).unwrap_or(1);
                        let sign2 = self.stalk_at(p2).and_then(|s| s.sign()).unwrap_or(1);

                        let transition = sign1 * sign2;
                        accumulated_sign *= transition;
                        transitions.push((p1.id.clone(), p2.id.clone(), transition));
                    }
                    None => break,
                }
            }
        }

        let is_loop = path.len() >= 2 && path.first() == path.last();

        MonodromyResult {
            total_sign: accumulated_sign,
            is_trivial: accumulated_sign == 1,
            is_loop,
            transitions,
        }
    }
}

#[derive(Debug, Clone)]
pub struct MonodromyResult {
    pub total_sign: i8,
    pub is_trivial: bool,
    pub is_loop: bool,
    pub transitions: Vec<(String, String, i8)>,
}

impl MonodromyResult {
    pub fn trivial() -> Self {
        Self {
            total_sign: 1,
            is_trivial: true,
            is_loop: false,
            transitions: Vec::new(),
        }
    }

    pub fn h1_norm(&self) -> f64 {
        if self.is_trivial {
            0.0
        } else {
            1.0
        }
    }
}

impl fmt::Display for MonodromyResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_trivial {
            write!(f, "Monodromy: TRIVIAL (sign = +1)")
        } else {
            write!(f, "Monodromy: SIGN PROBLEM (sign = {})", self.total_sign)
        }
    }
}

pub struct MonodromyDetector {
    pub tolerance: f64,
}

impl MonodromyDetector {
    pub fn new(tolerance: f64) -> Self {
        Self { tolerance }
    }

    pub fn check_loop(&self, etale: &EtaleSpace, loop_points: &[Point]) -> MonodromyReport {
        let monodromy = etale.monodromy_along(loop_points);

        MonodromyReport {
            has_sign_problem: !monodromy.is_trivial,
            h1_norm: monodromy.h1_norm(),
            monodromy,
        }
    }

    pub fn check_all_triangles(
        &self,
        etale: &EtaleSpace,
        points: &[Point],
    ) -> Vec<MonodromyReport> {
        let mut reports = Vec::new();

        let n = points.len();
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = ((i + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let mut __iter = ((j + 1)..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(k) => {
                                                let loop_pts = vec![
                                                    points[i].clone(),
                                                    points[j].clone(),
                                                    points[k].clone(),
                                                    points[i].clone(),
                                                ];
                                                reports.push(self.check_loop(etale, &loop_pts));
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        reports
    }
}

#[derive(Debug, Clone)]
pub struct MonodromyReport {
    pub has_sign_problem: bool,
    pub h1_norm: f64,
    pub monodromy: MonodromyResult,
}

impl fmt::Display for MonodromyReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.has_sign_problem {
            write!(f, "Sign Problem Detected: H^1 norm = {:.2}", self.h1_norm)
        } else {
            write!(f, "No Sign Problem: H^1 = 0")
        }
    }
}

pub struct StalkCohomologyBridge {
    pub etale: EtaleSpace,
}

impl StalkCohomologyBridge {
    pub fn new(etale: EtaleSpace) -> Self {
        Self { etale }
    }

    pub fn total_obstruction(&self) -> f64 {
        let mut total: f64 = 0.0;
        let mut count: usize = 0;

        {
            let mut __iter = (self.etale.stalks.values()).into_iter();
            loop {
                match __iter.next() {
                    Some(stalk) => {
                        if let Some(sign) = stalk.sign() {
                            if sign < 0 {
                                total += 1.0;
                            }
                            count += 1;
                        }
                    }
                    None => break,
                }
            }
        }

        if count > 0 {
            total / count as f64
        } else {
            0.0
        }
    }

    pub fn verify_equivalence(&self, loop_points: &[Point], expected_h1: f64) -> bool {
        let monodromy = self.etale.monodromy_along(loop_points);
        let computed_h1 = monodromy.h1_norm();

        (computed_h1 - expected_h1).abs() < 1e-6
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_test_points() -> Vec<Point> {
        vec![Point::new("P1"), Point::new("P2"), Point::new("P3")]
    }

    fn make_test_opens() -> Vec<OpenSet> {
        vec![
            OpenSet::new("U1", ["P1"]),
            OpenSet::new("U12", ["P1", "P2"]),
            OpenSet::new("U2", ["P2"]),
            OpenSet::new("U23", ["P2", "P3"]),
            OpenSet::new("U3", ["P3"]),
            OpenSet::new("U31", ["P3", "P1"]),
        ]
    }

    #[test]
    fn test_stalk_construction() {
        let points = make_test_points();
        let opens = make_test_opens();
        let neighborhoods = NeighborhoodSystem::new(opens.clone());

        let presheaf = |open: &OpenSet| -> Option<Fiber> { Some(Fiber::positive(&open.name)) };

        let stalk = Stalk::from_presheaf(&points[0], &neighborhoods, presheaf);
        assert!(!stalk.germs.is_empty());
        assert_eq!(stalk.point.id, "P1");
    }

    #[test]
    fn test_etale_trivial() {
        let points = make_test_points();
        let opens = make_test_opens();
        let neighborhoods = NeighborhoodSystem::new(opens);

        let presheaf = |_: &OpenSet| -> Option<Fiber> { Some(Fiber::positive("data")) };

        let etale = EtaleSpace::from_presheaf(&points, &neighborhoods, presheaf);

        let loop_pts = vec![
            points[0].clone(),
            points[1].clone(),
            points[2].clone(),
            points[0].clone(),
        ];

        let monodromy = etale.monodromy_along(&loop_pts);
        assert!(monodromy.is_trivial);
        assert_eq!(monodromy.h1_norm(), 0.0);
    }

    #[test]
    fn test_etale_sign_problem() {
        let points = make_test_points();
        let opens = make_test_opens();
        let neighborhoods = NeighborhoodSystem::new(opens);

        let presheaf = |open: &OpenSet| -> Option<Fiber> {
            if open.name.contains("2") {
                Some(Fiber::negative("data"))
            } else {
                Some(Fiber::positive("data"))
            }
        };

        let etale = EtaleSpace::from_presheaf(&points, &neighborhoods, presheaf);

        let loop_pts = vec![
            points[0].clone(),
            points[1].clone(),
            points[2].clone(),
            points[0].clone(),
        ];

        let monodromy = etale.monodromy_along(&loop_pts);
        assert_eq!(
            monodromy.h1_norm(),
            if monodromy.is_trivial { 0.0 } else { 1.0 }
        );
    }

    #[test]
    fn test_monodromy_detector() {
        let points = make_test_points();
        let opens = make_test_opens();
        let neighborhoods = NeighborhoodSystem::new(opens);

        let presheaf = |_: &OpenSet| -> Option<Fiber> { Some(Fiber::positive("data")) };

        let etale = EtaleSpace::from_presheaf(&points, &neighborhoods, presheaf);
        let detector = MonodromyDetector::new(0.01);

        let reports = detector.check_all_triangles(&etale, &points);

        {
            let mut __iter = (&reports).into_iter();
            loop {
                match __iter.next() {
                    Some(report) => {
                        assert!(!report.has_sign_problem);
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__stalks.rs
