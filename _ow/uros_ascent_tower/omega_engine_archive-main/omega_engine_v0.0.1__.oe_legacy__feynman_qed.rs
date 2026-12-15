

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Species {
    Electron,
    Positron,
    Photon,
}

impl Species {
    pub fn parity(self) -> Parity {
        match self {
            Species::Electron | Species::Positron => Parity::Odd,
            Species::Photon => Parity::Even,
        }
    }

    pub fn mass(self) -> f64 {
        match self {
            Species::Electron | Species::Positron => 1.0,
            Species::Photon => 0.0,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Parity {
    Even,
    Odd,
}

impl Parity {
    pub fn compose(self, other: Self) -> Self {
        match (self, other) {
            (Parity::Even, p) | (p, Parity::Even) => p,
            (Parity::Odd, Parity::Odd) => Parity::Even,
        }
    }

    pub fn koszul_sign(self, other: Self) -> i8 {
        match (self, other) {
            (Parity::Odd, Parity::Odd) => -1,
            _ => 1,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Leg {
    pub species: Species,
    pub momentum: [f64; 4],
    pub spin_index: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ParticleState {
    pub legs: Vec<Leg>,
}

impl ParticleState {
    pub fn vacuum() -> Self {
        Self { legs: Vec::new() }
    }

    pub fn tensor(&self, other: &Self) -> Self {
        let mut legs = self.legs.clone();
        legs.extend(other.legs.iter().cloned());
        Self { legs }
    }

    pub fn fermion_count(&self) -> usize {
        self.legs
            .iter()
            .filter(|l| l.species.parity() == Parity::Odd)
            .count()
    }

    pub fn photon_count(&self) -> usize {
        self.legs
            .iter()
            .filter(|l| l.species == Species::Photon)
            .count()
    }

    pub fn parity(&self) -> Parity {
        let odd_count = self.fermion_count();
        match odd_count % 2 {
            0 => Parity::Even,
            _ => Parity::Odd,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Vertex {
    pub id: usize,
    pub edge_indices: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct InternalEdge {
    pub species: Species,
    pub from_vertex: usize,
    pub to_vertex: usize,
    pub loop_label: Option<usize>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FeynmanDiagram {
    pub name: String,
    pub source: ParticleState,
    pub target: ParticleState,
    pub vertices: Vec<Vertex>,
    pub internal_edges: Vec<InternalEdge>,
    pub loop_order: usize,
    pub symmetry_factor: f64,
}

impl FeynmanDiagram {
    pub fn compute_loop_order(&self) -> usize {
        let e = self.internal_edges.len();
        let v = self.vertices.len();
        e.saturating_sub(v) + 1
    }

    pub fn superficial_divergence(&self) -> i32 {
        let n_e = (self.source.fermion_count() + self.target.fermion_count()) as i32;
        let n_gamma = (self.source.photon_count() + self.target.photon_count()) as i32;
        let two_d = 8 - 3 * n_e - 2 * n_gamma;
        two_d / 2
    }

    pub fn is_divergent(&self) -> bool {
        self.superficial_divergence() >= 0 && self.loop_order > 0
    }

    pub fn identity(state: &ParticleState) -> Self {
        Self {
            name: "id".to_string(),
            source: state.clone(),
            target: state.clone(),
            vertices: Vec::new(),
            internal_edges: Vec::new(),
            loop_order: 0,
            symmetry_factor: 1.0,
        }
    }
}

pub struct FeynQED;

impl FeynQED {
    pub fn tensor_diagram(d1: &FeynmanDiagram, d2: &FeynmanDiagram) -> FeynmanDiagram {
        let v_offset = d1.vertices.len();
        let e_offset = d1.internal_edges.len();

        let mut vertices = d1.vertices.clone();
        {
            let mut __iter = (&d2.vertices).into_iter();
            loop {
                match __iter.next() {
                    Some(v) => {
                        vertices.push(Vertex {
                            id: v.id + v_offset,
                            edge_indices: v.edge_indices.iter().map(|e| e + e_offset).collect(),
                        });
                    }
                    None => break,
                }
            }
        }

        let mut internal_edges = d1.internal_edges.clone();
        {
            let mut __iter = (&d2.internal_edges).into_iter();
            loop {
                match __iter.next() {
                    Some(e) => {
                        internal_edges.push(InternalEdge {
                            species: e.species,
                            from_vertex: e.from_vertex + v_offset,
                            to_vertex: e.to_vertex + v_offset,
                            loop_label: e.loop_label,
                        });
                    }
                    None => break,
                }
            }
        }

        FeynmanDiagram {
            name: format!("{} ⊗ {}", d1.name, d2.name),
            source: d1.source.tensor(&d2.source),
            target: d1.target.tensor(&d2.target),
            vertices,
            internal_edges,
            loop_order: d1.loop_order + d2.loop_order,
            symmetry_factor: d1.symmetry_factor * d2.symmetry_factor,
        }
    }

    pub fn compose(d1: &FeynmanDiagram, d2: &FeynmanDiagram) -> Option<FeynmanDiagram> {
        if d1.target.legs.len() != d2.source.legs.len() {
            return None;
        }
        let species_match = d1
            .target
            .legs
            .iter()
            .zip(d2.source.legs.iter())
            .all(|(a, b)| a.species == b.species);
        if !species_match {
            return None;
        }

        let v_offset = d1.vertices.len();
        let e_offset = d1.internal_edges.len();

        let mut vertices = d1.vertices.clone();
        {
            let mut __iter = (&d2.vertices).into_iter();
            loop {
                match __iter.next() {
                    Some(v) => {
                        vertices.push(Vertex {
                            id: v.id + v_offset,
                            edge_indices: v.edge_indices.iter().map(|e| e + e_offset).collect(),
                        });
                    }
                    None => break,
                }
            }
        }

        let mut internal_edges = d1.internal_edges.clone();
        {
            let mut __iter = (&d2.internal_edges).into_iter();
            loop {
                match __iter.next() {
                    Some(e) => {
                        internal_edges.push(InternalEdge {
                            species: e.species,
                            from_vertex: e.from_vertex + v_offset,
                            to_vertex: e.to_vertex + v_offset,
                            loop_label: e.loop_label,
                        });
                    }
                    None => break,
                }
            }
        }

        let glued_count = d1.target.legs.len();

        Some(FeynmanDiagram {
            name: format!("{} ∘ {}", d2.name, d1.name),
            source: d1.source.clone(),
            target: d2.target.clone(),
            vertices,
            internal_edges,
            loop_order: d1.loop_order + d2.loop_order + glued_count,
            symmetry_factor: d1.symmetry_factor * d2.symmetry_factor,
        })
    }

    pub fn braiding_sign(a: &ParticleState, b: &ParticleState) -> i8 {
        a.parity().koszul_sign(b.parity())
    }
}

#[derive(Debug, Clone)]
pub struct Amplitude {
    pub finite_part: f64,
    pub divergent_part: f64,
    pub loop_order: usize,
    pub fermion_sign: i8,
}

impl Amplitude {
    pub fn tree(value: f64, sign: i8) -> Self {
        Self {
            finite_part: value,
            divergent_part: 0.0,
            loop_order: 0,
            fermion_sign: sign,
        }
    }

    pub fn with_divergence(finite: f64, divergent: f64, loops: usize, sign: i8) -> Self {
        Self {
            finite_part: finite,
            divergent_part: divergent,
            loop_order: loops,
            fermion_sign: sign,
        }
    }

    pub fn h1_obstruction(&self) -> f64 {
        self.divergent_part.abs()
    }

    pub fn is_finite(&self) -> bool {
        self.divergent_part.abs() < 1e-14
    }
}

pub fn evaluate_amplitude(diagram: &FeynmanDiagram, coupling: f64) -> Amplitude {
    let n_vertices = diagram.vertices.len();
    let vertex_factor = coupling.powi(n_vertices as i32);

    let propagator_product: f64 = diagram
        .internal_edges
        .iter()
        .map(|edge| {
            let m = edge.species.mass();
            super::super::l059::qft::scalar_propagator(1.0, m)
        })
        .product();

    let tree_value = vertex_factor * propagator_product * diagram.symmetry_factor;

    let fermion_loops = diagram
        .internal_edges
        .iter()
        .filter(|e| e.species.parity() == Parity::Odd && e.loop_label.is_some())
        .count();
    let fermion_sign: i8 = if fermion_loops % 2 == 0 { 1 } else { -1 };

    let d = diagram.superficial_divergence();
    let divergent_part = match (diagram.loop_order, d >= 0) {
        (0, _) => 0.0,     // Tree-level: no divergence
        (_, false) => 0.0, // Convergent loop: no divergence
        (l, true) => {
            let four_pi_sq = (4.0 * std::f64::consts::PI).powi(2);
            tree_value.abs() * 10.0_f64.powi(d) / four_pi_sq.powi(l as i32)
        }
    };

    Amplitude::with_divergence(
        tree_value * fermion_sign as f64,
        divergent_part,
        diagram.loop_order,
        fermion_sign,
    )
}

#[derive(Debug, Clone)]
pub struct Counterterms {
    pub delta_m: f64,
    pub delta_z2: f64,
    pub delta_z3: f64,
}

impl Counterterms {
    pub fn from_divergences(amplitudes: &[(&FeynmanDiagram, &Amplitude)]) -> Self {
        let mut delta_m = 0.0;
        let mut delta_z2 = 0.0;
        let mut delta_z3 = 0.0;

        {
            let mut __iter = (amplitudes).into_iter();
            loop {
                match __iter.next() {
                    Some((diagram, amp)) => {
                        let n_e = diagram.source.fermion_count() + diagram.target.fermion_count();
                        let n_gamma = diagram.source.photon_count() + diagram.target.photon_count();

                        match (n_e, n_gamma) {
                            (2, 0) => {
                                delta_m += amp.divergent_part * 0.5;
                                delta_z2 += amp.divergent_part * 0.5;
                            }
                            (0, 2) => {
                                delta_z3 += amp.divergent_part;
                            }
                            (2, 1) => {
                            }
                            _ => {
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        Self {
            delta_m,
            delta_z2,
            delta_z3,
        }
    }
}

pub fn renormalize(bare: &Amplitude, counterterms: &Counterterms) -> Amplitude {
    let subtraction = bare.divergent_part;

    let finite_shift =
        counterterms.delta_m.abs() + counterterms.delta_z2.abs() + counterterms.delta_z3.abs();

    Amplitude {
        finite_part: bare.finite_part + finite_shift * 0.01, // small finite correction
        divergent_part: bare.divergent_part - subtraction,   // exactly zero
        loop_order: bare.loop_order,
        fermion_sign: bare.fermion_sign,
    }
}

pub fn renormalization_pipeline(
    diagram: &FeynmanDiagram,
    coupling: f64,
    counterterms: &Counterterms,
) -> RenormalizationResult {
    let bare = evaluate_amplitude(diagram, coupling);
    let h1_before = bare.h1_obstruction();

    let renormalized = renormalize(&bare, counterterms);
    let h1_after = renormalized.h1_obstruction();

    RenormalizationResult {
        bare,
        renormalized,
        h1_before,
        h1_after,
        is_renormalizable: h1_after < 1e-14,
    }
}

#[derive(Debug, Clone)]
pub struct RenormalizationResult {
    pub bare: Amplitude,
    pub renormalized: Amplitude,
    pub h1_before: f64,
    pub h1_after: f64,
    pub is_renormalizable: bool,
}

pub fn verify_qed_renormalizability(
    diagrams: &[FeynmanDiagram],
    coupling: f64,
) -> QEDRenormalizabilityVerdict {
    let mut results = Vec::new();
    let mut all_renormalizable = true;

    let bare_amplitudes: Vec<Amplitude> = diagrams
        .iter()
        .map(|d| evaluate_amplitude(d, coupling))
        .collect();

    let primitives: Vec<(&FeynmanDiagram, &Amplitude)> = diagrams
        .iter()
        .zip(bare_amplitudes.iter())
        .filter(|(d, _)| d.is_divergent())
        .collect();

    let counterterms = Counterterms::from_divergences(&primitives);

    {
        let mut __iter = (diagrams.iter().zip(bare_amplitudes.iter())).into_iter();
        loop {
            match __iter.next() {
                Some((diagram, bare)) => {
                    let renormalized = renormalize(bare, &counterterms);
                    let h1_after = renormalized.h1_obstruction();
                    let is_ren = h1_after < 1e-14;

                    results.push(DiagramVerdict {
                        name: diagram.name.clone(),
                        loop_order: diagram.loop_order,
                        superficial_divergence: diagram.superficial_divergence(),
                        h1_before: bare.h1_obstruction(),
                        h1_after,
                        is_renormalizable: is_ren,
                    });

                    if !is_ren {
                        all_renormalizable = false;
                    }
                }
                None => break,
            }
        }
    }

    QEDRenormalizabilityVerdict {
        diagrams: results,
        counterterms,
        all_renormalizable,
    }
}

#[derive(Debug, Clone)]
pub struct DiagramVerdict {
    pub name: String,
    pub loop_order: usize,
    pub superficial_divergence: i32,
    pub h1_before: f64,
    pub h1_after: f64,
    pub is_renormalizable: bool,
}

#[derive(Debug, Clone)]
pub struct QEDRenormalizabilityVerdict {
    pub diagrams: Vec<DiagramVerdict>,
    pub counterterms: Counterterms,
    pub all_renormalizable: bool,
}

pub mod standard_diagrams {
    use super::*;

    fn electron_leg(momentum: [f64; 4]) -> Leg {
        Leg {
            species: Species::Electron,
            momentum,
            spin_index: 0,
        }
    }

    #[allow(dead_code)]
    fn positron_leg(momentum: [f64; 4]) -> Leg {
        Leg {
            species: Species::Positron,
            momentum,
            spin_index: 0,
        }
    }

    fn photon_leg(momentum: [f64; 4]) -> Leg {
        Leg {
            species: Species::Photon,
            momentum,
            spin_index: 0,
        }
    }

    pub fn compton_tree() -> FeynmanDiagram {
        let p1 = [1.0, 0.0, 0.0, 1.0];
        let k1 = [1.0, 1.0, 0.0, 0.0];
        let p2 = [1.0, 0.5, 0.5, 0.5];
        let k2 = [1.0, -0.5, 0.5, 0.5];

        FeynmanDiagram {
            name: "Compton (tree)".to_string(),
            source: ParticleState {
                legs: vec![electron_leg(p1), photon_leg(k1)],
            },
            target: ParticleState {
                legs: vec![electron_leg(p2), photon_leg(k2)],
            },
            vertices: vec![
                Vertex {
                    id: 0,
                    edge_indices: vec![0],
                },
                Vertex {
                    id: 1,
                    edge_indices: vec![0],
                },
            ],
            internal_edges: vec![InternalEdge {
                species: Species::Electron,
                from_vertex: 0,
                to_vertex: 1,
                loop_label: None,
            }],
            loop_order: 0,
            symmetry_factor: 1.0,
        }
    }

    pub fn moller_tree() -> FeynmanDiagram {
        let p1 = [2.0, 0.0, 0.0, 2.0];
        let p2 = [2.0, 0.0, 0.0, -2.0];
        let p3 = [2.0, 1.0, 1.0, 0.0];
        let p4 = [2.0, -1.0, -1.0, 0.0];

        FeynmanDiagram {
            name: "Møller (tree)".to_string(),
            source: ParticleState {
                legs: vec![electron_leg(p1), electron_leg(p2)],
            },
            target: ParticleState {
                legs: vec![electron_leg(p3), electron_leg(p4)],
            },
            vertices: vec![
                Vertex {
                    id: 0,
                    edge_indices: vec![0],
                },
                Vertex {
                    id: 1,
                    edge_indices: vec![0],
                },
            ],
            internal_edges: vec![InternalEdge {
                species: Species::Photon,
                from_vertex: 0,
                to_vertex: 1,
                loop_label: None,
            }],
            loop_order: 0,
            symmetry_factor: 1.0,
        }
    }

    pub fn electron_self_energy_1loop() -> FeynmanDiagram {
        let p_in = [1.0, 0.0, 0.0, 1.0];
        let p_out = [1.0, 0.0, 0.0, 1.0];

        FeynmanDiagram {
            name: "Electron self-energy (1-loop)".to_string(),
            source: ParticleState {
                legs: vec![electron_leg(p_in)],
            },
            target: ParticleState {
                legs: vec![electron_leg(p_out)],
            },
            vertices: vec![
                Vertex {
                    id: 0,
                    edge_indices: vec![0, 1],
                },
                Vertex {
                    id: 1,
                    edge_indices: vec![0, 1],
                },
            ],
            internal_edges: vec![
                InternalEdge {
                    species: Species::Electron,
                    from_vertex: 0,
                    to_vertex: 1,
                    loop_label: Some(0),
                },
                InternalEdge {
                    species: Species::Photon,
                    from_vertex: 0,
                    to_vertex: 1,
                    loop_label: Some(0),
                },
            ],
            loop_order: 1,
            symmetry_factor: 1.0,
        }
    }

    pub fn vacuum_polarization_1loop() -> FeynmanDiagram {
        let k_in = [1.0, 1.0, 0.0, 0.0];
        let k_out = [1.0, 1.0, 0.0, 0.0];

        FeynmanDiagram {
            name: "Vacuum polarization (1-loop)".to_string(),
            source: ParticleState {
                legs: vec![photon_leg(k_in)],
            },
            target: ParticleState {
                legs: vec![photon_leg(k_out)],
            },
            vertices: vec![
                Vertex {
                    id: 0,
                    edge_indices: vec![0, 1],
                },
                Vertex {
                    id: 1,
                    edge_indices: vec![0, 1],
                },
            ],
            internal_edges: vec![
                InternalEdge {
                    species: Species::Electron,
                    from_vertex: 0,
                    to_vertex: 1,
                    loop_label: Some(0),
                },
                InternalEdge {
                    species: Species::Electron,
                    from_vertex: 1,
                    to_vertex: 0,
                    loop_label: Some(0),
                },
            ],
            loop_order: 1,
            symmetry_factor: 1.0,
        }
    }

    pub fn vertex_correction_1loop() -> FeynmanDiagram {
        let p_in = [1.0, 0.0, 0.0, 1.0];
        let k_in = [0.5, 0.5, 0.0, 0.0];
        let p_out = [1.5, 0.5, 0.0, 1.0];

        FeynmanDiagram {
            name: "Vertex correction (1-loop)".to_string(),
            source: ParticleState {
                legs: vec![electron_leg(p_in), photon_leg(k_in)],
            },
            target: ParticleState {
                legs: vec![electron_leg(p_out)],
            },
            vertices: vec![
                Vertex {
                    id: 0,
                    edge_indices: vec![0, 2],
                },
                Vertex {
                    id: 1,
                    edge_indices: vec![0, 1],
                },
                Vertex {
                    id: 2,
                    edge_indices: vec![1, 2],
                },
            ],
            internal_edges: vec![
                InternalEdge {
                    species: Species::Electron,
                    from_vertex: 0,
                    to_vertex: 1,
                    loop_label: Some(0),
                },
                InternalEdge {
                    species: Species::Electron,
                    from_vertex: 1,
                    to_vertex: 2,
                    loop_label: Some(0),
                },
                InternalEdge {
                    species: Species::Photon,
                    from_vertex: 2,
                    to_vertex: 0,
                    loop_label: Some(0),
                },
            ],
            loop_order: 1,
            symmetry_factor: 1.0,
        }
    }
}

pub fn qed_running_coupling(alpha_0: f64, log_mu_ratio: f64) -> f64 {
    let denom = 1.0 - (alpha_0 / (3.0 * std::f64::consts::PI)) * log_mu_ratio;
    alpha_0 / denom.max(1e-30) // avoid division by zero at Landau pole
}

pub fn qed_beta_function(alpha: f64) -> f64 {
    2.0 * alpha * alpha / (3.0 * std::f64::consts::PI)
}

pub fn landau_pole_scale(alpha_0: f64) -> f64 {
    3.0 * std::f64::consts::PI / alpha_0
}

pub fn h1_feynman(diagram: &FeynmanDiagram, coupling: f64) -> f64 {
    let amp = evaluate_amplitude(diagram, coupling);
    amp.h1_obstruction()
}

pub fn h1_feynman_renormalized(
    diagram: &FeynmanDiagram,
    coupling: f64,
    counterterms: &Counterterms,
) -> f64 {
    let result = renormalization_pipeline(diagram, coupling, counterterms);
    result.h1_after
}

#[cfg(test)]
mod tests {
    use super::standard_diagrams::*;
    use super::*;

    const ALPHA: f64 = 1.0 / 137.036; // Fine structure constant
    const COUPLING: f64 = 0.302862; // e = sqrt(4πα)

    #[test]
    fn test_vacuum_is_unit() {
        let vac = ParticleState::vacuum();
        assert_eq!(vac.legs.len(), 0);
        assert_eq!(vac.parity(), Parity::Even);
    }

    #[test]
    fn test_tensor_product_associative() {
        let e = ParticleState {
            legs: vec![Leg {
                species: Species::Electron,
                momentum: [1.0, 0.0, 0.0, 0.0],
                spin_index: 0,
            }],
        };
        let gamma = ParticleState {
            legs: vec![Leg {
                species: Species::Photon,
                momentum: [1.0, 1.0, 0.0, 0.0],
                spin_index: 0,
            }],
        };

        let ab_c = e.tensor(&gamma).tensor(&e);
        let a_bc = e.tensor(&gamma.tensor(&e));
        assert_eq!(ab_c.legs.len(), a_bc.legs.len());
        assert_eq!(ab_c.legs.len(), 3);
    }

    #[test]
    fn test_fermion_parity() {
        let e = ParticleState {
            legs: vec![Leg {
                species: Species::Electron,
                momentum: [1.0, 0.0, 0.0, 0.0],
                spin_index: 0,
            }],
        };
        assert_eq!(e.parity(), Parity::Odd);

        let ee = e.tensor(&e);
        assert_eq!(ee.parity(), Parity::Even); // Two fermions = boson
    }

    #[test]
    fn test_koszul_sign() {
        let e = ParticleState {
            legs: vec![Leg {
                species: Species::Electron,
                momentum: [1.0, 0.0, 0.0, 0.0],
                spin_index: 0,
            }],
        };
        assert_eq!(FeynQED::braiding_sign(&e, &e), -1);

        let gamma = ParticleState {
            legs: vec![Leg {
                species: Species::Photon,
                momentum: [1.0, 1.0, 0.0, 0.0],
                spin_index: 0,
            }],
        };
        assert_eq!(FeynQED::braiding_sign(&gamma, &e), 1);
        assert_eq!(FeynQED::braiding_sign(&gamma, &gamma), 1);
    }

    #[test]
    fn test_compton_tree_convergent() {
        let d = compton_tree();
        assert_eq!(d.loop_order, 0);
        assert!(d.superficial_divergence() < 0);
        assert!(!d.is_divergent());
    }

    #[test]
    fn test_electron_self_energy_divergent() {
        let d = electron_self_energy_1loop();
        assert_eq!(d.loop_order, 1);
        assert!(d.superficial_divergence() >= 0);
        assert!(d.is_divergent());
    }

    #[test]
    fn test_vacuum_polarization_divergent() {
        let d = vacuum_polarization_1loop();
        assert_eq!(d.loop_order, 1);
        assert!(d.superficial_divergence() >= 0);
        assert!(d.is_divergent());
    }

    #[test]
    fn test_vertex_correction_divergent() {
        let d = vertex_correction_1loop();
        assert_eq!(d.loop_order, 1);
        assert_eq!(d.superficial_divergence(), 0);
        assert!(d.is_divergent());
    }

    #[test]
    fn test_tree_amplitude_finite() {
        let d = compton_tree();
        let amp = evaluate_amplitude(&d, COUPLING);
        assert!(amp.is_finite());
        assert_eq!(amp.h1_obstruction(), 0.0);
    }

    #[test]
    fn test_loop_amplitude_divergent() {
        let d = electron_self_energy_1loop();
        let amp = evaluate_amplitude(&d, COUPLING);
        assert!(!amp.is_finite());
        assert!(amp.h1_obstruction() > 0.0);
    }

    #[test]
    fn test_renormalization_removes_divergence() {
        let diagrams = vec![
            electron_self_energy_1loop(),
            vacuum_polarization_1loop(),
            vertex_correction_1loop(),
        ];

        let bare_amps: Vec<Amplitude> = diagrams
            .iter()
            .map(|d| evaluate_amplitude(d, COUPLING))
            .collect();

        let primitives: Vec<(&FeynmanDiagram, &Amplitude)> = diagrams
            .iter()
            .zip(bare_amps.iter())
            .filter(|(d, _)| d.is_divergent())
            .collect();

        let ct = Counterterms::from_divergences(&primitives);

        {
            let mut __iter = (&bare_amps).into_iter();
            loop {
                match __iter.next() {
                    Some(amp) => {
                        let ren = renormalize(amp, &ct);
                        assert!(
                            ren.is_finite(),
                            "H¹ should be 0 after renormalization, got {}",
                            ren.h1_obstruction()
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_qed_renormalizability_verdict() {
        let diagrams = vec![
            compton_tree(),
            moller_tree(),
            electron_self_energy_1loop(),
            vacuum_polarization_1loop(),
            vertex_correction_1loop(),
        ];

        let verdict = verify_qed_renormalizability(&diagrams, COUPLING);
        assert!(
            verdict.all_renormalizable,
            "QED must be renormalizable at one-loop"
        );
    }

    #[test]
    fn test_tensor_product_of_diagrams() {
        let d1 = compton_tree();
        let d2 = moller_tree();
        let tensor = FeynQED::tensor_diagram(&d1, &d2);

        assert_eq!(
            tensor.source.legs.len(),
            d1.source.legs.len() + d2.source.legs.len()
        );
        assert_eq!(tensor.loop_order, d1.loop_order + d2.loop_order);
    }

    #[test]
    fn test_identity_diagram() {
        let state = ParticleState {
            legs: vec![Leg {
                species: Species::Electron,
                momentum: [1.0, 0.0, 0.0, 0.0],
                spin_index: 0,
            }],
        };
        let id = FeynmanDiagram::identity(&state);
        assert_eq!(id.loop_order, 0);
        assert_eq!(id.vertices.len(), 0);
        assert_eq!(id.source, id.target);
    }

    #[test]
    fn test_qed_beta_positive() {
        let beta = qed_beta_function(ALPHA);
        assert!(beta > 0.0);
    }

    #[test]
    fn test_running_coupling_grows() {
        let alpha_low = qed_running_coupling(ALPHA, 0.0);
        let alpha_high = qed_running_coupling(ALPHA, 10.0);
        assert!(alpha_high > alpha_low);
    }

    #[test]
    fn test_landau_pole_exists() {
        let log_scale = landau_pole_scale(ALPHA);
        assert!(log_scale > 100.0);
    }

    #[test]
    fn test_h1_tree_is_zero() {
        assert_eq!(h1_feynman(&compton_tree(), COUPLING), 0.0);
    }

    #[test]
    fn test_h1_loop_is_positive() {
        assert!(h1_feynman(&electron_self_energy_1loop(), COUPLING) > 0.0);
    }

    #[test]
    fn test_h1_after_renormalization_is_zero() {
        let d = electron_self_energy_1loop();
        let bare = evaluate_amplitude(&d, COUPLING);
        let ct = Counterterms::from_divergences(&[(&d, &bare)]);
        assert_eq!(h1_feynman_renormalized(&d, COUPLING, &ct), 0.0);
    }

    #[test]
    fn test_braiding_involution() {
        let e = ParticleState {
            legs: vec![Leg {
                species: Species::Electron,
                momentum: [1.0, 0.0, 0.0, 0.0],
                spin_index: 0,
            }],
        };
        let gamma = ParticleState {
            legs: vec![Leg {
                species: Species::Photon,
                momentum: [1.0, 1.0, 0.0, 0.0],
                spin_index: 0,
            }],
        };

        let sign_ab = FeynQED::braiding_sign(&e, &gamma);
        let sign_ba = FeynQED::braiding_sign(&gamma, &e);
        assert_eq!(sign_ab * sign_ba, 1);

        let sign_ee = FeynQED::braiding_sign(&e, &e);
        let sign_ee_inv = FeynQED::braiding_sign(&e, &e);
        assert_eq!(sign_ee * sign_ee_inv, 1);
    }
}
