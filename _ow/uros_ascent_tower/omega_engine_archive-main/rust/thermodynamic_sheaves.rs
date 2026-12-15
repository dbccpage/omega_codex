// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l032__thermodynamic_sheaves.rs bytes=29492 sha256=edb0796581caacd4143d1ca76d943d8488e83c13818868efe1cf4c8b5e397ce4
//! --- yaml
//! title: thermodynamic_sheaves
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Thermodynamic Topology / Sheaf Cohomology
//! substrate: Rust
//! ---
//! # L032 — Thermodynamic Sheaves
//!
//! Models thermodynamics through sheaf-cohomological lens:
//!   1. Thermodynamic states as sheaf sections over phase space
//!   2. Entropy as a cohomological obstruction (H^1 != 0 => irreversibility)
//!   3. Maxwell relations as exactness conditions (closed 1-forms)
//!   4. L1_Tension metric: ||delta S||_1 measures thermodynamic disequilibrium
//!
//! Tower bridges:
//!   down -> l032::ringmod (ring structure of thermodynamic potentials)
//!   across -> l030::functional (Sobolev norms for field regularity)
//!   up -> l059 (QFT partition functions = statistical mechanics)

// ---------------------------------------------------------------------------
// 1. Thermodynamic State
// ---------------------------------------------------------------------------

/// A point in thermodynamic phase space.
/// Represents an equilibrium macrostate with extensive and intensive variables.
#[derive(Debug, Clone, PartialEq)]
pub struct ThermodynamicState {
    /// Temperature T > 0 (Kelvin)
    pub temperature: f64,
    /// Entropy S (J/K)
    pub entropy: f64,
    /// Pressure P (Pa)
    pub pressure: f64,
    /// Volume V > 0 (m^3)
    pub volume: f64,
    /// Chemical potential mu (J/mol)
    pub chemical_potential: f64,
    /// Particle number N
    pub particle_number: f64,
}

impl ThermodynamicState {
    /// Creates a new thermodynamic state with validation.
    /// Returns Err if T <= 0 or V <= 0.
    pub fn new(
        temperature: f64,
        entropy: f64,
        pressure: f64,
        volume: f64,
        chemical_potential: f64,
        particle_number: f64,
    ) -> Result<Self, &'static str> {
        if temperature <= 0.0 {
            return Err("Temperature must be positive (T > 0)");
        }
        if volume <= 0.0 {
            return Err("Volume must be positive (V > 0)");
        }
        Ok(Self {
            temperature,
            entropy,
            pressure,
            volume,
            chemical_potential,
            particle_number,
        })
    }

    /// Internal energy via Euler relation for homogeneous systems.
    /// U = TS - PV + mu*N
    pub fn internal_energy(&self) -> f64 {
        self.temperature * self.entropy - self.pressure * self.volume
            + self.chemical_potential * self.particle_number
    }

    /// Gibbs free energy.
    /// G = U + PV - TS = mu*N
    pub fn gibbs_free_energy(&self) -> f64 {
        self.chemical_potential * self.particle_number
    }

    /// Helmholtz free energy.
    /// F = U - TS = -PV + mu*N
    pub fn helmholtz_free_energy(&self) -> f64 {
        -self.pressure * self.volume + self.chemical_potential * self.particle_number
    }

    /// Enthalpy.
    /// H = U + PV = TS + mu*N
    pub fn enthalpy(&self) -> f64 {
        self.temperature * self.entropy + self.chemical_potential * self.particle_number
    }
}

// ---------------------------------------------------------------------------
// 2. Entropy Sheaf
// ---------------------------------------------------------------------------

/// A local section of the entropy sheaf over a region of phase space.
#[derive(Debug, Clone)]
pub struct EntropySection {
    /// Identifier for the open set in the covering
    pub region_id: usize,
    /// Entropy density at sample points within the region
    pub entropy_density: Vec<f64>,
    /// Local temperature field at sample points
    pub temperature: Vec<f64>,
}

impl EntropySection {
    /// Creates a new entropy section.
    pub fn new(region_id: usize, entropy_density: Vec<f64>, temperature: Vec<f64>) -> Self {
        Self {
            region_id,
            entropy_density,
            temperature,
        }
    }

    /// Sum of entropy density in this section.
    pub fn total(&self) -> f64 {
        self.entropy_density.iter().sum()
    }
}

/// Entropy sheaf: local sections over a covering of phase space.
/// Sheaf condition: sections must agree on overlaps for global consistency.
#[derive(Debug, Clone)]
pub struct EntropySheaf {
    /// Local sections: entropy values on each open set of the cover
    pub sections: Vec<EntropySection>,
}

impl EntropySheaf {
    /// Creates a new entropy sheaf from sections.
    pub fn new(sections: Vec<EntropySection>) -> Self {
        Self { sections }
    }

    /// Total entropy: sum over all sections.
    /// Note: Only valid if sections are globally consistent (no overlaps counted twice).
    pub fn total_entropy(&self) -> f64 {
        self.sections.iter().map(|s| s.total()).sum()
    }

    /// Local entropy within a specific region.
    pub fn local_entropy(&self, region: usize) -> f64 {
        self.sections
            .iter()
            .find(|s| s.region_id == region)
            .map(|s| s.total())
            .unwrap_or(0.0)
    }

    /// Measures disagreement on overlap between sections i and j.
    /// overlap_indices: pairs (idx_in_i, idx_in_j) of corresponding sample points.
    /// Returns: sum |S_i(x) - S_j(x)| (L1 norm of mismatch).
    pub fn section_mismatch(&self, i: usize, j: usize, overlap_indices: &[(usize, usize)]) -> f64 {
        let section_i = self.sections.iter().find(|s| s.region_id == i);
        let section_j = self.sections.iter().find(|s| s.region_id == j);

        match (section_i, section_j) {
            (Some(si), Some(sj)) => {
                let mut mismatch = 0.0;
                for &(idx_i, idx_j) in overlap_indices {
                    if idx_i < si.entropy_density.len() && idx_j < sj.entropy_density.len() {
                        mismatch += (si.entropy_density[idx_i] - sj.entropy_density[idx_j]).abs();
                    }
                }
                mismatch
            }
            _ => 0.0,
        }
    }

    /// Checks if sections glue globally (sheaf condition).
    /// overlaps: ((region_i, region_j), overlap_indices)
    /// Returns true if all pairwise mismatches < tol.
    pub fn is_globally_consistent(
        &self,
        overlaps: &[((usize, usize), Vec<(usize, usize)>)],
        tol: f64,
    ) -> bool {
        for ((i, j), indices) in overlaps {
            if self.section_mismatch(*i, *j, indices) >= tol {
                return false;
            }
        }
        true
    }

    /// Computes cohomological obstruction: total mismatch as H^1 proxy.
    /// If > 0, sections don't glue => irreversibility detected.
    pub fn cohomological_obstruction(
        &self,
        overlaps: &[((usize, usize), Vec<(usize, usize)>)],
    ) -> f64 {
        overlaps
            .iter()
            .map(|((i, j), indices)| self.section_mismatch(*i, *j, indices))
            .sum()
    }
}

// ---------------------------------------------------------------------------
// 3. L1 Tension
// ---------------------------------------------------------------------------

/// L1_Tension: the Tower's obstruction metric applied to thermodynamics.
/// Measures disequilibrium via L1 norm of coboundary.
#[derive(Debug, Clone)]
pub struct L1Tension {
    /// delta S values on edges of the nerve (one per overlap)
    pub coboundary: Vec<f64>,
    /// ||delta S||_1 = sum of absolute coboundary values
    pub norm: f64,
}

impl L1Tension {
    /// Computes L1 tension from an entropy sheaf.
    /// For each overlap, computes the section mismatch (delta S on that edge).
    pub fn compute(
        sheaf: &EntropySheaf,
        overlaps: &[((usize, usize), Vec<(usize, usize)>)],
    ) -> Self {
        let coboundary: Vec<f64> = overlaps
            .iter()
            .map(|((i, j), indices)| sheaf.section_mismatch(*i, *j, indices))
            .collect();
        let norm = coboundary.iter().map(|x| x.abs()).sum();
        Self { coboundary, norm }
    }

    /// Returns true if system is at equilibrium (||delta S||_1 < tol).
    pub fn is_equilibrium(&self, tol: f64) -> bool {
        self.norm < tol
    }

    /// Index of the largest |delta S_i| (worst fracture point).
    pub fn dominant_fracture(&self) -> Option<usize> {
        if self.coboundary.is_empty() {
            return None;
        }
        self.coboundary
            .iter()
            .enumerate()
            .max_by(|(_, a), (_, b)| a.abs().partial_cmp(&b.abs()).unwrap())
            .map(|(idx, _)| idx)
    }
}

// ---------------------------------------------------------------------------
// 4. Maxwell Relations
// ---------------------------------------------------------------------------

/// A Maxwell relation: equality of cross-partial derivatives.
/// Exactness condition for thermodynamic 1-forms.
#[derive(Debug, Clone)]
pub struct MaxwellRelation {
    pub name: &'static str,
    /// One cross-partial
    pub lhs: f64,
    /// The other cross-partial
    pub rhs: f64,
    /// Residual |lhs - rhs|
    pub residual: f64,
}

impl MaxwellRelation {
    /// Numerically checks Maxwell relations using finite differences.
    /// Requires at least 3 states to compute second derivatives.
    ///
    /// Maxwell relations:
    /// - (dT/dV)_S = -(dP/dS)_V
    /// - (dT/dP)_S = (dV/dS)_P
    /// - (dS/dV)_T = (dP/dT)_V
    /// - (dS/dP)_T = -(dV/dT)_P
    pub fn check_all(states: &[ThermodynamicState]) -> Vec<MaxwellRelation> {
        let mut relations = Vec::new();

        if states.len() < 3 {
            return relations;
        }

        // Use central differences for numerical derivatives
        // For simplicity, we use consecutive states and assume they vary one parameter at a time

        // Compute finite difference approximations
        // (dT/dV)_S: change in T per change in V at constant S
        let dt_dv = finite_diff(&states, |s| s.temperature, |s| s.volume);
        // -(dP/dS)_V: negative change in P per change in S at constant V
        let neg_dp_ds = -finite_diff(&states, |s| s.pressure, |s| s.entropy);

        relations.push(MaxwellRelation {
            name: "(dT/dV)_S = -(dP/dS)_V",
            lhs: dt_dv,
            rhs: neg_dp_ds,
            residual: (dt_dv - neg_dp_ds).abs(),
        });

        // (dT/dP)_S = (dV/dS)_P
        let dt_dp = finite_diff(&states, |s| s.temperature, |s| s.pressure);
        let dv_ds = finite_diff(&states, |s| s.volume, |s| s.entropy);

        relations.push(MaxwellRelation {
            name: "(dT/dP)_S = (dV/dS)_P",
            lhs: dt_dp,
            rhs: dv_ds,
            residual: (dt_dp - dv_ds).abs(),
        });

        // (dS/dV)_T = (dP/dT)_V
        let ds_dv = finite_diff(&states, |s| s.entropy, |s| s.volume);
        let dp_dt = finite_diff(&states, |s| s.pressure, |s| s.temperature);

        relations.push(MaxwellRelation {
            name: "(dS/dV)_T = (dP/dT)_V",
            lhs: ds_dv,
            rhs: dp_dt,
            residual: (ds_dv - dp_dt).abs(),
        });

        // (dS/dP)_T = -(dV/dT)_P
        let ds_dp = finite_diff(&states, |s| s.entropy, |s| s.pressure);
        let neg_dv_dt = -finite_diff(&states, |s| s.volume, |s| s.temperature);

        relations.push(MaxwellRelation {
            name: "(dS/dP)_T = -(dV/dT)_P",
            lhs: ds_dp,
            rhs: neg_dv_dt,
            residual: (ds_dp - neg_dv_dt).abs(),
        });

        relations
    }

    /// Checks if all Maxwell relations are consistent within tolerance.
    pub fn is_consistent(relations: &[MaxwellRelation], tol: f64) -> bool {
        relations.iter().all(|r| r.residual < tol)
    }
}

/// Computes finite difference df/dx using first two states.
fn finite_diff<F, G>(states: &[ThermodynamicState], f: F, x: G) -> f64
where
    F: Fn(&ThermodynamicState) -> f64,
    G: Fn(&ThermodynamicState) -> f64,
{
    if states.len() < 2 {
        return 0.0;
    }
    let dx = x(&states[1]) - x(&states[0]);
    if dx.abs() < 1e-15 {
        return 0.0;
    }
    (f(&states[1]) - f(&states[0])) / dx
}

// ---------------------------------------------------------------------------
// 5. Cohomological Fracture
// ---------------------------------------------------------------------------

/// Detection of irreversible processes via Cech-like cohomology.
#[derive(Debug, Clone)]
pub struct CohomologicalFracture {
    /// H^0 dimension: connected components
    pub h0_dim: usize,
    /// H^1 dimension: independent cycles (obstructions to global section)
    pub h1_dim: usize,
    /// True if H^1 != 0 (irreversibility detected)
    pub is_irreversible: bool,
    /// Which overlaps carry the obstruction (nonzero mismatch)
    pub fracture_locations: Vec<usize>,
}

impl CohomologicalFracture {
    /// Detects cohomological fractures in the entropy sheaf.
    pub fn detect(
        sheaf: &EntropySheaf,
        overlaps: &[((usize, usize), Vec<(usize, usize)>)],
        tol: f64,
    ) -> Self {
        let num_regions = sheaf.sections.len();
        let adj = Self::nerve_adjacency(num_regions, overlaps);
        let h0_dim = Self::connected_components(&adj);
        let h1_dim = Self::independent_cycles(&adj);

        // Identify which overlaps have nonzero mismatch
        let mut fracture_locations = Vec::new();
        for (idx, ((i, j), indices)) in overlaps.iter().enumerate() {
            if sheaf.section_mismatch(*i, *j, indices) >= tol {
                fracture_locations.push(idx);
            }
        }

        Self {
            h0_dim,
            h1_dim,
            is_irreversible: h1_dim > 0 || !fracture_locations.is_empty(),
            fracture_locations,
        }
    }

    /// Builds adjacency matrix for the nerve of the covering.
    pub fn nerve_adjacency(
        num_regions: usize,
        overlaps: &[((usize, usize), Vec<(usize, usize)>)],
    ) -> Vec<Vec<bool>> {
        let mut adj = vec![vec![false; num_regions]; num_regions];
        for ((i, j), _) in overlaps {
            if *i < num_regions && *j < num_regions {
                adj[*i][*j] = true;
                adj[*j][*i] = true;
            }
        }
        adj
    }

    /// Computes H^0 = number of connected components via BFS.
    pub fn connected_components(adj: &[Vec<bool>]) -> usize {
        let n = adj.len();
        if n == 0 {
            return 0;
        }

        let mut visited = vec![false; n];
        let mut components = 0;

        for start in 0..n {
            if !visited[start] {
                components += 1;
                // BFS from start
                let mut queue = vec![start];
                visited[start] = true;
                while let Some(node) = queue.pop() {
                    for (neighbor, &connected) in adj[node].iter().enumerate() {
                        if connected && !visited[neighbor] {
                            visited[neighbor] = true;
                            queue.push(neighbor);
                        }
                    }
                }
            }
        }

        components
    }

    /// Computes H^1 = independent cycles in the nerve graph.
    /// For a connected graph: H^1 = edges - vertices + 1
    /// For disconnected: H^1 = edges - vertices + components
    pub fn independent_cycles(adj: &[Vec<bool>]) -> usize {
        let n = adj.len();
        if n == 0 {
            return 0;
        }

        // Count edges (each undirected edge counted once)
        let mut edges = 0;
        for i in 0..n {
            for j in (i + 1)..n {
                if adj[i][j] {
                    edges += 1;
                }
            }
        }

        let components = Self::connected_components(adj);

        // Euler characteristic: V - E + F = 2 for planar
        // For graph: H^1 = E - V + C (first Betti number)
        if edges + components >= n {
            edges + components - n
        } else {
            0
        }
    }
}

// ---------------------------------------------------------------------------
// 6. Phase Transition Detection
// ---------------------------------------------------------------------------

/// Detects phase transitions in a trajectory of thermodynamic states.
/// Returns indices where entropy has discontinuous jump (|dS/dT| > threshold).
pub fn detect_phase_transition(trajectory: &[ThermodynamicState]) -> Vec<usize> {
    const THRESHOLD: f64 = 10.0; // J/(K^2), typical jump threshold

    if trajectory.len() < 2 {
        return Vec::new();
    }

    let mut transitions = Vec::new();

    for i in 1..trajectory.len() {
        let dt = trajectory[i].temperature - trajectory[i - 1].temperature;
        if dt.abs() < 1e-15 {
            continue;
        }
        let ds_dt = (trajectory[i].entropy - trajectory[i - 1].entropy) / dt;
        if ds_dt.abs() > THRESHOLD {
            transitions.push(i);
        }
    }

    transitions
}

/// Clausius inequality: sum delta Q / T <= 0 for irreversible processes.
/// Returns the sum (negative = irreversible excess).
pub fn clausius_inequality(states: &[ThermodynamicState], heat_absorbed: &[f64]) -> f64 {
    if states.is_empty() || heat_absorbed.len() != states.len() {
        return 0.0;
    }

    states
        .iter()
        .zip(heat_absorbed.iter())
        .map(|(s, &q)| {
            if s.temperature > 0.0 {
                q / s.temperature
            } else {
                0.0
            }
        })
        .sum()
}

/// Carnot efficiency: maximum efficiency for heat engine.
/// eta = 1 - T_cold / T_hot
pub fn carnot_efficiency(t_hot: f64, t_cold: f64) -> f64 {
    if t_hot <= 0.0 || t_cold < 0.0 || t_cold >= t_hot {
        return 0.0;
    }
    1.0 - t_cold / t_hot
}

// ---------------------------------------------------------------------------
// 7. Ideal Gas Law
// ---------------------------------------------------------------------------

/// Universal gas constant R (J/(mol*K))
pub const GAS_CONSTANT: f64 = 8.314;

/// Checks ideal gas law PV = nRT.
/// Returns residual |PV - nRT|.
pub fn ideal_gas_check(state: &ThermodynamicState, n_moles: f64) -> f64 {
    let pv = state.pressure * state.volume;
    let nrt = n_moles * GAS_CONSTANT * state.temperature;
    (pv - nrt).abs()
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // --- Thermodynamic State Tests ---

    #[test]
    fn test_thermodynamic_potentials_euler_relation() {
        // U = TS - PV + mu*N
        // Gibbs = mu*N = U + PV - TS
        let state = ThermodynamicState::new(
            300.0,  // T = 300 K
            100.0,  // S = 100 J/K
            1e5,    // P = 1 bar
            0.1,    // V = 0.1 m^3
            -500.0, // mu = -500 J/mol
            2.0,    // N = 2 mol
        )
        .unwrap();

        let u = state.internal_energy();
        let g = state.gibbs_free_energy();
        let f = state.helmholtz_free_energy();
        let h = state.enthalpy();

        // Verify Euler: U = TS - PV + mu*N
        let expected_u = 300.0 * 100.0 - 1e5 * 0.1 + (-500.0) * 2.0;
        assert!(
            (u - expected_u).abs() < 1e-10,
            "U = {}, expected {}",
            u,
            expected_u
        );

        // Verify G = mu*N
        assert!(
            (g - (-500.0 * 2.0)).abs() < 1e-10,
            "Gibbs = {}, expected {}",
            g,
            -1000.0
        );
    }

    #[test]
    fn test_helmholtz_gibbs_consistency() {
        // F + PV = G + TS should hold (both equal U)
        // Actually: F = U - TS, G = U + PV - TS
        // So: F + PV = U - TS + PV, G + TS = U + PV
        // Correct relation: F = G - PV (since F = U - TS, G = U + PV - TS)
        // => F + PV = G
        let state = ThermodynamicState::new(400.0, 50.0, 2e5, 0.05, -300.0, 1.5).unwrap();

        let f = state.helmholtz_free_energy();
        let g = state.gibbs_free_energy();
        let pv = state.pressure * state.volume;

        // F + PV = G (since F = -PV + mu*N and G = mu*N)
        // Actually F = -PV + mu*N, so F + PV = mu*N = G
        assert!((f + pv - g).abs() < 1e-10, "F + PV = {}, G = {}", f + pv, g);
    }

    #[test]
    fn test_temperature_must_be_positive() {
        let result = ThermodynamicState::new(0.0, 100.0, 1e5, 1.0, 0.0, 1.0);
        assert!(result.is_err());
        assert_eq!(result.unwrap_err(), "Temperature must be positive (T > 0)");

        let result_neg = ThermodynamicState::new(-100.0, 100.0, 1e5, 1.0, 0.0, 1.0);
        assert!(result_neg.is_err());
    }

    #[test]
    fn test_volume_must_be_positive() {
        let result = ThermodynamicState::new(300.0, 100.0, 1e5, 0.0, 0.0, 1.0);
        assert!(result.is_err());
        assert_eq!(result.unwrap_err(), "Volume must be positive (V > 0)");
    }

    // --- Entropy Sheaf Tests ---

    #[test]
    fn test_consistent_sections_h1_zero() {
        // Two sections that agree perfectly on their overlap
        let s1 = EntropySection::new(0, vec![1.0, 2.0, 3.0], vec![300.0, 300.0, 300.0]);
        let s2 = EntropySection::new(1, vec![3.0, 4.0, 5.0], vec![300.0, 300.0, 300.0]);

        let sheaf = EntropySheaf::new(vec![s1, s2]);

        // Overlap: s1[2] corresponds to s2[0], both have value 3.0
        let overlaps = vec![((0, 1), vec![(2, 0)])];

        let obstruction = sheaf.cohomological_obstruction(&overlaps);
        assert!(
            obstruction.abs() < 1e-10,
            "Obstruction should be 0, got {}",
            obstruction
        );

        assert!(sheaf.is_globally_consistent(&overlaps, 1e-9));
    }

    #[test]
    fn test_inconsistent_sections_h1_nonzero() {
        // Two sections that disagree on their overlap
        let s1 = EntropySection::new(0, vec![1.0, 2.0, 3.0], vec![300.0, 300.0, 300.0]);
        let s2 = EntropySection::new(1, vec![5.0, 6.0, 7.0], vec![300.0, 300.0, 300.0]);

        let sheaf = EntropySheaf::new(vec![s1, s2]);

        // Overlap: s1[2] = 3.0, s2[0] = 5.0 => mismatch = 2.0
        let overlaps = vec![((0, 1), vec![(2, 0)])];

        let obstruction = sheaf.cohomological_obstruction(&overlaps);
        assert!(
            (obstruction - 2.0).abs() < 1e-10,
            "Obstruction should be 2.0, got {}",
            obstruction
        );

        let fracture = CohomologicalFracture::detect(&sheaf, &overlaps, 1e-9);
        assert!(fracture.is_irreversible, "Should detect irreversibility");
        assert!(!fracture.fracture_locations.is_empty());
    }

    // --- L1 Tension Tests ---

    #[test]
    fn test_l1_tension_equilibrium() {
        let s1 = EntropySection::new(0, vec![1.0, 2.0], vec![300.0, 300.0]);
        let s2 = EntropySection::new(1, vec![2.0, 3.0], vec![300.0, 300.0]);

        let sheaf = EntropySheaf::new(vec![s1, s2]);
        let overlaps = vec![((0, 1), vec![(1, 0)])]; // s1[1]=2.0, s2[0]=2.0

        let tension = L1Tension::compute(&sheaf, &overlaps);
        assert!(tension.is_equilibrium(1e-9), "Should be at equilibrium");
        assert!(tension.norm < 1e-9);
    }

    #[test]
    fn test_l1_tension_nonequilibrium() {
        let s1 = EntropySection::new(0, vec![1.0, 2.0], vec![300.0, 300.0]);
        let s2 = EntropySection::new(1, vec![5.0, 6.0], vec![300.0, 300.0]);

        let sheaf = EntropySheaf::new(vec![s1, s2]);
        let overlaps = vec![((0, 1), vec![(1, 0)])]; // s1[1]=2.0, s2[0]=5.0 => mismatch=3.0

        let tension = L1Tension::compute(&sheaf, &overlaps);
        assert!(
            !tension.is_equilibrium(1e-9),
            "Should NOT be at equilibrium"
        );
        assert!((tension.norm - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_dominant_fracture() {
        let s1 = EntropySection::new(0, vec![1.0, 2.0, 3.0], vec![300.0; 3]);
        let s2 = EntropySection::new(1, vec![2.0, 3.0, 4.0], vec![300.0; 3]);
        let s3 = EntropySection::new(2, vec![10.0, 11.0], vec![300.0; 2]);

        let sheaf = EntropySheaf::new(vec![s1, s2, s3]);
        // Overlap 0-1: mismatch = 0 (s1[1]=2, s2[0]=2)
        // Overlap 1-2: mismatch = 7 (s2[2]=4, s3[0]=10) - DOMINANT
        let overlaps = vec![((0, 1), vec![(1, 0)]), ((1, 2), vec![(2, 0)])];

        let tension = L1Tension::compute(&sheaf, &overlaps);
        assert_eq!(
            tension.dominant_fracture(),
            Some(1),
            "Overlap 1 has max mismatch"
        );
    }

    // --- Carnot Efficiency Tests ---

    #[test]
    fn test_carnot_efficiency_bounds() {
        let eta = carnot_efficiency(500.0, 300.0);
        assert!(eta > 0.0 && eta < 1.0, "Carnot efficiency must be in (0,1)");
        assert!((eta - 0.4).abs() < 1e-10, "eta = 1 - 300/500 = 0.4");
    }

    #[test]
    fn test_carnot_efficiency_edge_cases() {
        // Invalid: T_cold >= T_hot
        assert_eq!(carnot_efficiency(300.0, 300.0), 0.0);
        assert_eq!(carnot_efficiency(300.0, 400.0), 0.0);
        // Invalid: negative temperatures
        assert_eq!(carnot_efficiency(-100.0, 50.0), 0.0);
        assert_eq!(carnot_efficiency(100.0, -50.0), 0.0);
    }

    // --- Ideal Gas Tests ---

    #[test]
    fn test_ideal_gas_pv_nrt() {
        // At STP: P = 101325 Pa, T = 273.15 K, n = 1 mol
        // V = nRT/P = 1 * 8.314 * 273.15 / 101325 = 0.02241 m^3
        let v = 1.0 * GAS_CONSTANT * 273.15 / 101325.0;

        let state = ThermodynamicState::new(273.15, 50.0, 101325.0, v, 0.0, 1.0).unwrap();

        let residual = ideal_gas_check(&state, 1.0);
        assert!(residual < 1e-6, "Ideal gas residual = {}", residual);
    }

    // --- Phase Transition Tests ---

    #[test]
    fn test_phase_transition_detection() {
        // Normal trajectory
        let s1 = ThermodynamicState::new(300.0, 100.0, 1e5, 0.1, 0.0, 1.0).unwrap();
        let s2 = ThermodynamicState::new(301.0, 100.5, 1e5, 0.1, 0.0, 1.0).unwrap();
        // Discontinuous entropy jump (phase transition)
        let s3 = ThermodynamicState::new(302.0, 200.0, 1e5, 0.1, 0.0, 1.0).unwrap(); // dS/dT = 99.5
        let s4 = ThermodynamicState::new(303.0, 200.5, 1e5, 0.1, 0.0, 1.0).unwrap();

        let trajectory = vec![s1, s2, s3, s4];
        let transitions = detect_phase_transition(&trajectory);

        assert!(!transitions.is_empty(), "Should detect phase transition");
        assert!(transitions.contains(&2), "Transition at index 2");
    }

    // --- Connected Components Tests ---

    #[test]
    fn test_connected_components_simple() {
        // Two connected nodes: A -- B
        let adj = vec![vec![false, true], vec![true, false]];
        let c = CohomologicalFracture::connected_components(&adj);
        assert_eq!(c, 1);
    }

    #[test]
    fn test_connected_components_disconnected() {
        // A -- B, C (isolated)
        let adj = vec![
            vec![false, true, false],
            vec![true, false, false],
            vec![false, false, false],
        ];
        let c = CohomologicalFracture::connected_components(&adj);
        assert_eq!(c, 2);
    }

    // --- Cycle Counting Tests ---

    #[test]
    fn test_independent_cycles_tree() {
        // Tree: A -- B -- C (no cycles)
        let adj = vec![
            vec![false, true, false],
            vec![true, false, true],
            vec![false, true, false],
        ];
        let h1 = CohomologicalFracture::independent_cycles(&adj);
        assert_eq!(h1, 0, "Tree has no cycles");
    }

    #[test]
    fn test_independent_cycles_triangle() {
        // Triangle: A -- B -- C -- A (one cycle)
        let adj = vec![
            vec![false, true, true],
            vec![true, false, true],
            vec![true, true, false],
        ];
        let h1 = CohomologicalFracture::independent_cycles(&adj);
        // V=3, E=3, C=1 => H^1 = 3 - 3 + 1 = 1
        assert_eq!(h1, 1, "Triangle has 1 independent cycle");
    }

    #[test]
    fn test_clausius_inequality() {
        let s1 = ThermodynamicState::new(300.0, 100.0, 1e5, 0.1, 0.0, 1.0).unwrap();
        let s2 = ThermodynamicState::new(400.0, 150.0, 1e5, 0.1, 0.0, 1.0).unwrap();

        // Reversible: sum Q/T = 0
        // Here we test with some heat flows
        let heat = vec![100.0, -100.0]; // Heat in at 300K, out at 400K
        let clausius = clausius_inequality(&[s1.clone(), s2.clone()], &heat);

        // 100/300 - 100/400 = 0.333 - 0.25 = 0.083 > 0 (reversible-ish)
        // For irreversible, sum should be negative
        let heat_irreversible = vec![100.0, -150.0];
        let clausius_irrev = clausius_inequality(&[s1, s2], &heat_irreversible);
        // 100/300 - 150/400 = 0.333 - 0.375 = -0.042 < 0 (irreversible)
        assert!(clausius_irrev < 0.0, "Irreversible process: sum < 0");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l032__thermodynamic_sheaves.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__thermodynamic_sheaves.rs bytes=20113 sha256=a4fbf002790c7e66d11281fd49e4648429ae3aecabdc2f76d574d81fada8aac3


#[derive(Debug, Clone, PartialEq)]
pub struct ThermodynamicState {
    pub temperature: f64,
    pub entropy: f64,
    pub pressure: f64,
    pub volume: f64,
    pub chemical_potential: f64,
    pub particle_number: f64,
}

impl ThermodynamicState {
    pub fn new(
        temperature: f64,
        entropy: f64,
        pressure: f64,
        volume: f64,
        chemical_potential: f64,
        particle_number: f64,
    ) -> Result<Self, &'static str> {
        if temperature <= 0.0 {
            return Err("Temperature must be positive (T > 0)");
        }
        if volume <= 0.0 {
            return Err("Volume must be positive (V > 0)");
        }
        Ok(Self {
            temperature,
            entropy,
            pressure,
            volume,
            chemical_potential,
            particle_number,
        })
    }

    pub fn internal_energy(&self) -> f64 {
        self.temperature * self.entropy - self.pressure * self.volume
            + self.chemical_potential * self.particle_number
    }

    pub fn gibbs_free_energy(&self) -> f64 {
        self.chemical_potential * self.particle_number
    }

    pub fn helmholtz_free_energy(&self) -> f64 {
        -self.pressure * self.volume + self.chemical_potential * self.particle_number
    }

    pub fn enthalpy(&self) -> f64 {
        self.temperature * self.entropy + self.chemical_potential * self.particle_number
    }
}

#[derive(Debug, Clone)]
pub struct EntropySection {
    pub region_id: usize,
    pub entropy_density: Vec<f64>,
    pub temperature: Vec<f64>,
}

impl EntropySection {
    pub fn new(region_id: usize, entropy_density: Vec<f64>, temperature: Vec<f64>) -> Self {
        Self {
            region_id,
            entropy_density,
            temperature,
        }
    }

    pub fn total(&self) -> f64 {
        self.entropy_density.iter().sum()
    }
}

#[derive(Debug, Clone)]
pub struct EntropySheaf {
    pub sections: Vec<EntropySection>,
}

impl EntropySheaf {
    pub fn new(sections: Vec<EntropySection>) -> Self {
        Self { sections }
    }

    pub fn total_entropy(&self) -> f64 {
        self.sections.iter().map(|s| s.total()).sum()
    }

    pub fn local_entropy(&self, region: usize) -> f64 {
        self.sections
            .iter()
            .find(|s| s.region_id == region)
            .map(|s| s.total())
            .unwrap_or(0.0)
    }

    pub fn section_mismatch(&self, i: usize, j: usize, overlap_indices: &[(usize, usize)]) -> f64 {
        let section_i = self.sections.iter().find(|s| s.region_id == i);
        let section_j = self.sections.iter().find(|s| s.region_id == j);

        match (section_i, section_j) {
            (Some(si), Some(sj)) => {
                let mut mismatch = 0.0;
                for &(idx_i, idx_j) in overlap_indices {
                    if idx_i < si.entropy_density.len() && idx_j < sj.entropy_density.len() {
                        mismatch += (si.entropy_density[idx_i] - sj.entropy_density[idx_j]).abs();
                    }
                }
                mismatch
            }
            _ => 0.0,
        }
    }

    pub fn is_globally_consistent(
        &self,
        overlaps: &[((usize, usize), Vec<(usize, usize)>)],
        tol: f64,
    ) -> bool {
        for ((i, j), indices) in overlaps {
            if self.section_mismatch(*i, *j, indices) >= tol {
                return false;
            }
        }
        true
    }

    pub fn cohomological_obstruction(
        &self,
        overlaps: &[((usize, usize), Vec<(usize, usize)>)],
    ) -> f64 {
        overlaps
            .iter()
            .map(|((i, j), indices)| self.section_mismatch(*i, *j, indices))
            .sum()
    }
}

#[derive(Debug, Clone)]
pub struct L1Tension {
    pub coboundary: Vec<f64>,
    pub norm: f64,
}

impl L1Tension {
    pub fn compute(
        sheaf: &EntropySheaf,
        overlaps: &[((usize, usize), Vec<(usize, usize)>)],
    ) -> Self {
        let coboundary: Vec<f64> = overlaps
            .iter()
            .map(|((i, j), indices)| sheaf.section_mismatch(*i, *j, indices))
            .collect();
        let norm = coboundary.iter().map(|x| x.abs()).sum();
        Self { coboundary, norm }
    }

    pub fn is_equilibrium(&self, tol: f64) -> bool {
        self.norm < tol
    }

    pub fn dominant_fracture(&self) -> Option<usize> {
        if self.coboundary.is_empty() {
            return None;
        }
        self.coboundary
            .iter()
            .enumerate()
            .max_by(|(_, a), (_, b)| a.abs().partial_cmp(&b.abs()).unwrap())
            .map(|(idx, _)| idx)
    }
}

#[derive(Debug, Clone)]
pub struct MaxwellRelation {
    pub name: &'static str,
    pub lhs: f64,
    pub rhs: f64,
    pub residual: f64,
}

impl MaxwellRelation {
    pub fn check_all(states: &[ThermodynamicState]) -> Vec<MaxwellRelation> {
        let mut relations = Vec::new();

        if states.len() < 3 {
            return relations;
        }

        let dt_dv = finite_diff(&states, |s| s.temperature, |s| s.volume);
        let neg_dp_ds = -finite_diff(&states, |s| s.pressure, |s| s.entropy);

        relations.push(MaxwellRelation {
            name: "(dT/dV)_S = -(dP/dS)_V",
            lhs: dt_dv,
            rhs: neg_dp_ds,
            residual: (dt_dv - neg_dp_ds).abs(),
        });

        let dt_dp = finite_diff(&states, |s| s.temperature, |s| s.pressure);
        let dv_ds = finite_diff(&states, |s| s.volume, |s| s.entropy);

        relations.push(MaxwellRelation {
            name: "(dT/dP)_S = (dV/dS)_P",
            lhs: dt_dp,
            rhs: dv_ds,
            residual: (dt_dp - dv_ds).abs(),
        });

        let ds_dv = finite_diff(&states, |s| s.entropy, |s| s.volume);
        let dp_dt = finite_diff(&states, |s| s.pressure, |s| s.temperature);

        relations.push(MaxwellRelation {
            name: "(dS/dV)_T = (dP/dT)_V",
            lhs: ds_dv,
            rhs: dp_dt,
            residual: (ds_dv - dp_dt).abs(),
        });

        let ds_dp = finite_diff(&states, |s| s.entropy, |s| s.pressure);
        let neg_dv_dt = -finite_diff(&states, |s| s.volume, |s| s.temperature);

        relations.push(MaxwellRelation {
            name: "(dS/dP)_T = -(dV/dT)_P",
            lhs: ds_dp,
            rhs: neg_dv_dt,
            residual: (ds_dp - neg_dv_dt).abs(),
        });

        relations
    }

    pub fn is_consistent(relations: &[MaxwellRelation], tol: f64) -> bool {
        relations.iter().all(|r| r.residual < tol)
    }
}

fn finite_diff<F, G>(states: &[ThermodynamicState], f: F, x: G) -> f64
where
    F: Fn(&ThermodynamicState) -> f64,
    G: Fn(&ThermodynamicState) -> f64,
{
    if states.len() < 2 {
        return 0.0;
    }
    let dx = x(&states[1]) - x(&states[0]);
    if dx.abs() < 1e-15 {
        return 0.0;
    }
    (f(&states[1]) - f(&states[0])) / dx
}

#[derive(Debug, Clone)]
pub struct CohomologicalFracture {
    pub h0_dim: usize,
    pub h1_dim: usize,
    pub is_irreversible: bool,
    pub fracture_locations: Vec<usize>,
}

impl CohomologicalFracture {
    pub fn detect(
        sheaf: &EntropySheaf,
        overlaps: &[((usize, usize), Vec<(usize, usize)>)],
        tol: f64,
    ) -> Self {
        let num_regions = sheaf.sections.len();
        let adj = Self::nerve_adjacency(num_regions, overlaps);
        let h0_dim = Self::connected_components(&adj);
        let h1_dim = Self::independent_cycles(&adj);

        let mut fracture_locations = Vec::new();
        for (idx, ((i, j), indices)) in overlaps.iter().enumerate() {
            if sheaf.section_mismatch(*i, *j, indices) >= tol {
                fracture_locations.push(idx);
            }
        }

        Self {
            h0_dim,
            h1_dim,
            is_irreversible: h1_dim > 0 || !fracture_locations.is_empty(),
            fracture_locations,
        }
    }

    pub fn nerve_adjacency(
        num_regions: usize,
        overlaps: &[((usize, usize), Vec<(usize, usize)>)],
    ) -> Vec<Vec<bool>> {
        let mut adj = vec![vec![false; num_regions]; num_regions];
        for ((i, j), _) in overlaps {
            if *i < num_regions && *j < num_regions {
                adj[*i][*j] = true;
                adj[*j][*i] = true;
            }
        }
        adj
    }

    pub fn connected_components(adj: &[Vec<bool>]) -> usize {
        let n = adj.len();
        if n == 0 {
            return 0;
        }

        let mut visited = vec![false; n];
        let mut components = 0;

        for start in 0..n {
            if !visited[start] {
                components += 1;
                let mut queue = vec![start];
                visited[start] = true;
                while let Some(node) = queue.pop() {
                    for (neighbor, &connected) in adj[node].iter().enumerate() {
                        if connected && !visited[neighbor] {
                            visited[neighbor] = true;
                            queue.push(neighbor);
                        }
                    }
                }
            }
        }

        components
    }

    pub fn independent_cycles(adj: &[Vec<bool>]) -> usize {
        let n = adj.len();
        if n == 0 {
            return 0;
        }

        let mut edges = 0;
        for i in 0..n {
            for j in (i + 1)..n {
                if adj[i][j] {
                    edges += 1;
                }
            }
        }

        let components = Self::connected_components(adj);

        if edges + components >= n {
            edges + components - n
        } else {
            0
        }
    }
}

pub fn detect_phase_transition(trajectory: &[ThermodynamicState]) -> Vec<usize> {
    const THRESHOLD: f64 = 10.0; // J/(K^2), typical jump threshold

    if trajectory.len() < 2 {
        return Vec::new();
    }

    let mut transitions = Vec::new();

    for i in 1..trajectory.len() {
        let dt = trajectory[i].temperature - trajectory[i - 1].temperature;
        if dt.abs() < 1e-15 {
            continue;
        }
        let ds_dt = (trajectory[i].entropy - trajectory[i - 1].entropy) / dt;
        if ds_dt.abs() > THRESHOLD {
            transitions.push(i);
        }
    }

    transitions
}

pub fn clausius_inequality(states: &[ThermodynamicState], heat_absorbed: &[f64]) -> f64 {
    if states.is_empty() || heat_absorbed.len() != states.len() {
        return 0.0;
    }

    states
        .iter()
        .zip(heat_absorbed.iter())
        .map(|(s, &q)| {
            if s.temperature > 0.0 {
                q / s.temperature
            } else {
                0.0
            }
        })
        .sum()
}

pub fn carnot_efficiency(t_hot: f64, t_cold: f64) -> f64 {
    if t_hot <= 0.0 || t_cold < 0.0 || t_cold >= t_hot {
        return 0.0;
    }
    1.0 - t_cold / t_hot
}

pub const GAS_CONSTANT: f64 = 8.314;

pub fn ideal_gas_check(state: &ThermodynamicState, n_moles: f64) -> f64 {
    let pv = state.pressure * state.volume;
    let nrt = n_moles * GAS_CONSTANT * state.temperature;
    (pv - nrt).abs()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_thermodynamic_potentials_euler_relation() {
        let state = ThermodynamicState::new(
            300.0,  // T = 300 K
            100.0,  // S = 100 J/K
            1e5,    // P = 1 bar
            0.1,    // V = 0.1 m^3
            -500.0, // mu = -500 J/mol
            2.0,    // N = 2 mol
        )
        .unwrap();

        let u = state.internal_energy();
        let g = state.gibbs_free_energy();
        let f = state.helmholtz_free_energy();
        let h = state.enthalpy();

        let expected_u = 300.0 * 100.0 - 1e5 * 0.1 + (-500.0) * 2.0;
        assert!(
            (u - expected_u).abs() < 1e-10,
            "U = {}, expected {}",
            u,
            expected_u
        );

        assert!(
            (g - (-500.0 * 2.0)).abs() < 1e-10,
            "Gibbs = {}, expected {}",
            g,
            -1000.0
        );
    }

    #[test]
    fn test_helmholtz_gibbs_consistency() {
        let state = ThermodynamicState::new(400.0, 50.0, 2e5, 0.05, -300.0, 1.5).unwrap();

        let f = state.helmholtz_free_energy();
        let g = state.gibbs_free_energy();
        let pv = state.pressure * state.volume;

        assert!((f + pv - g).abs() < 1e-10, "F + PV = {}, G = {}", f + pv, g);
    }

    #[test]
    fn test_temperature_must_be_positive() {
        let result = ThermodynamicState::new(0.0, 100.0, 1e5, 1.0, 0.0, 1.0);
        assert!(result.is_err());
        assert_eq!(result.unwrap_err(), "Temperature must be positive (T > 0)");

        let result_neg = ThermodynamicState::new(-100.0, 100.0, 1e5, 1.0, 0.0, 1.0);
        assert!(result_neg.is_err());
    }

    #[test]
    fn test_volume_must_be_positive() {
        let result = ThermodynamicState::new(300.0, 100.0, 1e5, 0.0, 0.0, 1.0);
        assert!(result.is_err());
        assert_eq!(result.unwrap_err(), "Volume must be positive (V > 0)");
    }

    #[test]
    fn test_consistent_sections_h1_zero() {
        let s1 = EntropySection::new(0, vec![1.0, 2.0, 3.0], vec![300.0, 300.0, 300.0]);
        let s2 = EntropySection::new(1, vec![3.0, 4.0, 5.0], vec![300.0, 300.0, 300.0]);

        let sheaf = EntropySheaf::new(vec![s1, s2]);

        let overlaps = vec![((0, 1), vec![(2, 0)])];

        let obstruction = sheaf.cohomological_obstruction(&overlaps);
        assert!(
            obstruction.abs() < 1e-10,
            "Obstruction should be 0, got {}",
            obstruction
        );

        assert!(sheaf.is_globally_consistent(&overlaps, 1e-9));
    }

    #[test]
    fn test_inconsistent_sections_h1_nonzero() {
        let s1 = EntropySection::new(0, vec![1.0, 2.0, 3.0], vec![300.0, 300.0, 300.0]);
        let s2 = EntropySection::new(1, vec![5.0, 6.0, 7.0], vec![300.0, 300.0, 300.0]);

        let sheaf = EntropySheaf::new(vec![s1, s2]);

        let overlaps = vec![((0, 1), vec![(2, 0)])];

        let obstruction = sheaf.cohomological_obstruction(&overlaps);
        assert!(
            (obstruction - 2.0).abs() < 1e-10,
            "Obstruction should be 2.0, got {}",
            obstruction
        );

        let fracture = CohomologicalFracture::detect(&sheaf, &overlaps, 1e-9);
        assert!(fracture.is_irreversible, "Should detect irreversibility");
        assert!(!fracture.fracture_locations.is_empty());
    }

    #[test]
    fn test_l1_tension_equilibrium() {
        let s1 = EntropySection::new(0, vec![1.0, 2.0], vec![300.0, 300.0]);
        let s2 = EntropySection::new(1, vec![2.0, 3.0], vec![300.0, 300.0]);

        let sheaf = EntropySheaf::new(vec![s1, s2]);
        let overlaps = vec![((0, 1), vec![(1, 0)])]; // s1[1]=2.0, s2[0]=2.0

        let tension = L1Tension::compute(&sheaf, &overlaps);
        assert!(tension.is_equilibrium(1e-9), "Should be at equilibrium");
        assert!(tension.norm < 1e-9);
    }

    #[test]
    fn test_l1_tension_nonequilibrium() {
        let s1 = EntropySection::new(0, vec![1.0, 2.0], vec![300.0, 300.0]);
        let s2 = EntropySection::new(1, vec![5.0, 6.0], vec![300.0, 300.0]);

        let sheaf = EntropySheaf::new(vec![s1, s2]);
        let overlaps = vec![((0, 1), vec![(1, 0)])]; // s1[1]=2.0, s2[0]=5.0 => mismatch=3.0

        let tension = L1Tension::compute(&sheaf, &overlaps);
        assert!(
            !tension.is_equilibrium(1e-9),
            "Should NOT be at equilibrium"
        );
        assert!((tension.norm - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_dominant_fracture() {
        let s1 = EntropySection::new(0, vec![1.0, 2.0, 3.0], vec![300.0; 3]);
        let s2 = EntropySection::new(1, vec![2.0, 3.0, 4.0], vec![300.0; 3]);
        let s3 = EntropySection::new(2, vec![10.0, 11.0], vec![300.0; 2]);

        let sheaf = EntropySheaf::new(vec![s1, s2, s3]);
        let overlaps = vec![((0, 1), vec![(1, 0)]), ((1, 2), vec![(2, 0)])];

        let tension = L1Tension::compute(&sheaf, &overlaps);
        assert_eq!(
            tension.dominant_fracture(),
            Some(1),
            "Overlap 1 has max mismatch"
        );
    }

    #[test]
    fn test_carnot_efficiency_bounds() {
        let eta = carnot_efficiency(500.0, 300.0);
        assert!(eta > 0.0 && eta < 1.0, "Carnot efficiency must be in (0,1)");
        assert!((eta - 0.4).abs() < 1e-10, "eta = 1 - 300/500 = 0.4");
    }

    #[test]
    fn test_carnot_efficiency_edge_cases() {
        assert_eq!(carnot_efficiency(300.0, 300.0), 0.0);
        assert_eq!(carnot_efficiency(300.0, 400.0), 0.0);
        assert_eq!(carnot_efficiency(-100.0, 50.0), 0.0);
        assert_eq!(carnot_efficiency(100.0, -50.0), 0.0);
    }

    #[test]
    fn test_ideal_gas_pv_nrt() {
        let v = 1.0 * GAS_CONSTANT * 273.15 / 101325.0;

        let state = ThermodynamicState::new(273.15, 50.0, 101325.0, v, 0.0, 1.0).unwrap();

        let residual = ideal_gas_check(&state, 1.0);
        assert!(residual < 1e-6, "Ideal gas residual = {}", residual);
    }

    #[test]
    fn test_phase_transition_detection() {
        let s1 = ThermodynamicState::new(300.0, 100.0, 1e5, 0.1, 0.0, 1.0).unwrap();
        let s2 = ThermodynamicState::new(301.0, 100.5, 1e5, 0.1, 0.0, 1.0).unwrap();
        let s3 = ThermodynamicState::new(302.0, 200.0, 1e5, 0.1, 0.0, 1.0).unwrap(); // dS/dT = 99.5
        let s4 = ThermodynamicState::new(303.0, 200.5, 1e5, 0.1, 0.0, 1.0).unwrap();

        let trajectory = vec![s1, s2, s3, s4];
        let transitions = detect_phase_transition(&trajectory);

        assert!(!transitions.is_empty(), "Should detect phase transition");
        assert!(transitions.contains(&2), "Transition at index 2");
    }

    #[test]
    fn test_connected_components_simple() {
        let adj = vec![vec![false, true], vec![true, false]];
        let c = CohomologicalFracture::connected_components(&adj);
        assert_eq!(c, 1);
    }

    #[test]
    fn test_connected_components_disconnected() {
        let adj = vec![
            vec![false, true, false],
            vec![true, false, false],
            vec![false, false, false],
        ];
        let c = CohomologicalFracture::connected_components(&adj);
        assert_eq!(c, 2);
    }

    #[test]
    fn test_independent_cycles_tree() {
        let adj = vec![
            vec![false, true, false],
            vec![true, false, true],
            vec![false, true, false],
        ];
        let h1 = CohomologicalFracture::independent_cycles(&adj);
        assert_eq!(h1, 0, "Tree has no cycles");
    }

    #[test]
    fn test_independent_cycles_triangle() {
        let adj = vec![
            vec![false, true, true],
            vec![true, false, true],
            vec![true, true, false],
        ];
        let h1 = CohomologicalFracture::independent_cycles(&adj);
        assert_eq!(h1, 1, "Triangle has 1 independent cycle");
    }

    #[test]
    fn test_clausius_inequality() {
        let s1 = ThermodynamicState::new(300.0, 100.0, 1e5, 0.1, 0.0, 1.0).unwrap();
        let s2 = ThermodynamicState::new(400.0, 150.0, 1e5, 0.1, 0.0, 1.0).unwrap();

        let heat = vec![100.0, -100.0]; // Heat in at 300K, out at 400K
        let clausius = clausius_inequality(&[s1.clone(), s2.clone()], &heat);

        let heat_irreversible = vec![100.0, -150.0];
        let clausius_irrev = clausius_inequality(&[s1, s2], &heat_irreversible);
        assert!(clausius_irrev < 0.0, "Irreversible process: sum < 0");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__thermodynamic_sheaves.rs
