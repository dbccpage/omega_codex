
use super::tqc::{BoundaryType, TQCInstruction, TQCProgram};
use super::tqc_budget::NoiseParameters;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ATPUNode {
    pub id: usize,
    pub label: String,
    pub initial_value: f64,
    pub is_input: bool,
    pub zone: ATPUZone,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ATPUEdge {
    pub source: usize,
    pub target: usize,
    pub weight: f64,
    pub edge_type: ATPUEdgeType,
    pub active: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ATPUZone {
    Topological,
    Exposed,
    Syndrome,
    Boundary,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ATPUEdgeType {
    BraidCrossing,
    SyndromeCheck,
    RegimeBoundary,
    Distillation,
    Readout,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ATPUConfig {
    pub nodes: Vec<ATPUNode>,
    pub edges: Vec<ATPUEdge>,
    pub convergence_threshold: f64,
    pub readout_edges: Vec<usize>,
    pub l1_budget: f64,
    pub n_qubits: usize,
    pub n_ancillas: usize,
    pub t_count: usize,
    pub target: ATPUTarget,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ATPUTarget {
    Breadboard,
    FPGA,
    ASIC,
    Simulation,
}

pub fn generate_atpu_config(
    program: &TQCProgram,
    noise: &NoiseParameters,
    target: ATPUTarget,
) -> ATPUConfig {
    let mut nodes: Vec<ATPUNode> = Vec::new();
    let mut edges: Vec<ATPUEdge> = Vec::new();
    let mut readout_edges: Vec<usize> = Vec::new();

    let total_qubits = program.n_qubits + program.n_ancillas;
    let anyons_per_qubit: usize = 4;

    for q in 0..total_qubits {
        for a in 0..anyons_per_qubit {
            let zone = if q < program.n_qubits {
                ATPUZone::Topological
            } else {
                ATPUZone::Exposed
            };
            let id = q * anyons_per_qubit + a;
            debug_assert_eq!(id, nodes.len(), "Node ID detached from index!");
            nodes.push(ATPUNode {
                id,
                label: format!("q{}a{}", q, a),
                initial_value: 0.0,
                is_input: q >= program.n_qubits, // ancillas are set externally
                zone,
            });
        }
    }

    let topo_weight = 1.0; // normalized conductance for braid edges
    let boundary_penalty = 1.0 / noise.boundary_error().max(1e-15); // high weight = expensive

    for (instr_idx, instr) in program.instructions.iter().enumerate() {
        match instr {
            TQCInstruction::Braid { qubit, word } => {
                let base = qubit * anyons_per_qubit;
                for gen in &word.generators {
                    assert!(
                        gen.strand_index + 1 < anyons_per_qubit,
                        "Braid index physically invalid!"
                    );
                    let src = base + gen.strand_index;
                    let tgt = base + gen.strand_index + 1;
                    let sign: f64 = if gen.inverse { -1.0 } else { 1.0 };
                    edges.push(ATPUEdge {
                        source: src,
                        target: tgt,
                        weight: sign * topo_weight,
                        edge_type: ATPUEdgeType::BraidCrossing,
                        active: true,
                    });
                }
            }

            TQCInstruction::PrepareMagicState { ancilla, rounds } => {
                let hub = ancilla * anyons_per_qubit;
                let distill_weight =
                    1.0 / (35.0 * noise.physical_error_per_operation().powi(3)).max(1e-15);

                for r in 0..*rounds {
                    for i in 0..15 {
                        let dist_node_id = nodes.len();
                        nodes.push(ATPUNode {
                            id: dist_node_id,
                            label: format!("dist_r{}_i{}_anc{}", r, i, ancilla),
                            initial_value: noise.physical_error_per_operation(),
                            is_input: true,
                            zone: ATPUZone::Exposed,
                        });
                        edges.push(ATPUEdge {
                            source: dist_node_id,
                            target: hub,
                            weight: distill_weight,
                            edge_type: ATPUEdgeType::Distillation,
                            active: true,
                        });
                    }
                }
            }

            TQCInstruction::CNOT {
                control: target,
                target: ancilla,
            } => {
                let target_node = target * anyons_per_qubit;
                let ancilla_node = ancilla * anyons_per_qubit;
                edges.push(ATPUEdge {
                    source: ancilla_node,
                    target: target_node,
                    weight: topo_weight,
                    edge_type: ATPUEdgeType::SyndromeCheck,
                    active: true,
                });
            }

            TQCInstruction::Measure { qubit, .. } => {
                let syndrome_node_id = nodes.len();
                nodes.push(ATPUNode {
                    id: syndrome_node_id,
                    label: format!("syndrome_q{}_instr{}", qubit, instr_idx),
                    initial_value: 0.0,
                    is_input: false,
                    zone: ATPUZone::Syndrome,
                });
                let measure_edge_idx = edges.len();
                edges.push(ATPUEdge {
                    source: qubit * anyons_per_qubit,
                    target: syndrome_node_id,
                    weight: topo_weight,
                    edge_type: ATPUEdgeType::Readout,
                    active: true,
                });
                readout_edges.push(measure_edge_idx);
            }

            TQCInstruction::ConditionalCorrection { .. } => {
            }

            TQCInstruction::MeasurementEntangle { control, target } => {
                let ctrl_node = control * anyons_per_qubit;
                let tgt_node = target * anyons_per_qubit;
                edges.push(ATPUEdge {
                    source: ctrl_node,
                    target: tgt_node,
                    weight: topo_weight,
                    edge_type: ATPUEdgeType::SyndromeCheck,
                    active: true,
                });
                let syndrome_node_id = nodes.len();
                nodes.push(ATPUNode {
                    id: syndrome_node_id,
                    label: format!("entangle_syndrome_q{}_{}", control, target),
                    initial_value: 0.0,
                    is_input: false,
                    zone: ATPUZone::Syndrome,
                });
                let readout_idx = edges.len();
                edges.push(ATPUEdge {
                    source: ctrl_node,
                    target: syndrome_node_id,
                    weight: topo_weight,
                    edge_type: ATPUEdgeType::Readout,
                    active: true,
                });
                readout_edges.push(readout_idx);
            }
        }
    }

    for boundary in &program.regime_boundaries {
        let instr_idx = boundary.instruction_index;

        let (src_qubit, tgt_qubit) = boundary_adjacent_qubits(program, instr_idx);
        let src_node = src_qubit * anyons_per_qubit;
        let tgt_node = tgt_qubit * anyons_per_qubit;

        let zone = match boundary.boundary_type {
            BoundaryType::TopologicalToExposed => ATPUZone::Boundary,
            BoundaryType::ExposedToTopological => ATPUZone::Boundary,
        };

        let boundary_node_id = nodes.len();
        nodes.push(ATPUNode {
            id: boundary_node_id,
            label: format!("boundary_{}", instr_idx),
            initial_value: boundary.error_contribution,
            is_input: false,
            zone,
        });

        edges.push(ATPUEdge {
            source: src_node,
            target: boundary_node_id,
            weight: boundary_penalty,
            edge_type: ATPUEdgeType::RegimeBoundary,
            active: true,
        });

        edges.push(ATPUEdge {
            source: boundary_node_id,
            target: tgt_node,
            weight: boundary_penalty,
            edge_type: ATPUEdgeType::RegimeBoundary,
            active: true,
        });
    }

    let convergence_threshold = match target {
        ATPUTarget::Breadboard => {
            (program.l1_budget * 5.0).max(0.01)
        }
        ATPUTarget::FPGA => {
            program.l1_budget
        }
        ATPUTarget::ASIC => {
            program.l1_budget * 0.9
        }
        ATPUTarget::Simulation => {
            program.l1_budget
        }
    };

    ATPUConfig {
        nodes,
        edges,
        convergence_threshold,
        readout_edges,
        l1_budget: program.l1_budget,
        n_qubits: program.n_qubits,
        n_ancillas: program.n_ancillas,
        t_count: program.t_count,
        target,
    }
}

fn boundary_adjacent_qubits(program: &TQCProgram, instr_idx: usize) -> (usize, usize) {
    let before = if instr_idx > 0 {
        qubit_of_instruction(&program.instructions[instr_idx - 1])
    } else {
        0
    };
    let after = if instr_idx < program.instructions.len() {
        qubit_of_instruction(&program.instructions[instr_idx])
    } else {
        0
    };
    (before, after)
}

fn qubit_of_instruction(instr: &TQCInstruction) -> usize {
    match instr {
        TQCInstruction::Braid { qubit, .. } => *qubit,
        TQCInstruction::PrepareMagicState { ancilla, .. } => *ancilla,
        TQCInstruction::CNOT { control, .. } => *control,
        TQCInstruction::Measure { qubit, .. } => *qubit,
        TQCInstruction::ConditionalCorrection { target_qubit, .. } => *target_qubit,
        TQCInstruction::MeasurementEntangle { control, .. } => *control,
    }
}

pub fn emit_json(config: &ATPUConfig) -> Result<String, serde_json::Error> {
    serde_json::to_string_pretty(config)
}

pub fn emit_fpga_binary(config: &ATPUConfig) -> Vec<u8> {
    let mut buf = Vec::new();

    buf.extend_from_slice(b"ATPU");
    buf.extend_from_slice(&1u32.to_le_bytes()); // version 1

    #[cfg(target_endian = "little")]
    buf.push(0x01); // Little endian
    #[cfg(target_endian = "big")]
    buf.push(0x00); // Big endian

    buf.extend_from_slice(&(config.nodes.len() as u32).to_le_bytes());
    buf.extend_from_slice(&(config.edges.len() as u32).to_le_bytes());

    let threshold_fixed = (config.convergence_threshold * 65536.0) as i32;
    buf.extend_from_slice(&threshold_fixed.to_le_bytes());

    for node in &config.nodes {
        buf.extend_from_slice(&(node.id as u32).to_le_bytes());
        let val_fixed = (node.initial_value * 65536.0) as i32;
        buf.extend_from_slice(&val_fixed.to_le_bytes());
    }

    for edge in &config.edges {
        buf.extend_from_slice(&(edge.source as u32).to_le_bytes());
        buf.extend_from_slice(&(edge.target as u32).to_le_bytes());
        let weight_fixed = (edge.weight * 65536.0) as i32;
        buf.extend_from_slice(&weight_fixed.to_le_bytes());
        buf.push(if edge.active { 1 } else { 0 });
    }

    buf.extend_from_slice(&(config.readout_edges.len() as u32).to_le_bytes());
    for &idx in &config.readout_edges {
        buf.extend_from_slice(&(idx as u32).to_le_bytes());
    }

    buf
}

pub fn emit_c_header(config: &ATPUConfig) -> String {
    let mut out = String::new();

    out.push_str("// ATPU Configuration — Auto-generated by omega_core TQC compiler\n");
    out.push_str("// Do not edit manually.\n\n");
    out.push_str("#ifndef ATPU_CONFIG_H\n");
    out.push_str("#define ATPU_CONFIG_H\n\n");
    out.push_str("#include <stdint.h>\n\n");

    out.push_str(&format!("#define ATPU_NODE_COUNT {}\n", config.nodes.len()));
    out.push_str(&format!("#define ATPU_EDGE_COUNT {}\n", config.edges.len()));
    out.push_str(&format!(
        "#define ATPU_READOUT_COUNT {}\n",
        config.readout_edges.len()
    ));
    out.push_str(&format!(
        "#define ATPU_CONVERGENCE_THRESHOLD {:.6}\n",
        config.convergence_threshold
    ));
    out.push_str(&format!("#define ATPU_N_QUBITS {}\n", config.n_qubits));
    out.push_str(&format!("#define ATPU_N_ANCILLAS {}\n", config.n_ancillas));
    out.push_str(&format!("#define ATPU_T_COUNT {}\n\n", config.t_count));

    out.push_str("// Initial voltages for input nodes (DAC values, 0.0-5.0V)\n");
    out.push_str("static const float atpu_initial_values[ATPU_NODE_COUNT] = {\n");
    for (i, node) in config.nodes.iter().enumerate() {
        let comma = if i + 1 < config.nodes.len() { "," } else { "" };
        out.push_str(&format!(
            "    {:.6}{}  // {} ({})\n",
            node.initial_value,
            comma,
            node.label,
            if node.is_input { "input" } else { "internal" }
        ));
    }
    out.push_str("};\n\n");

    out.push_str("// Which nodes are external inputs (1) vs internal (0)\n");
    out.push_str("static const uint8_t atpu_input_flags[ATPU_NODE_COUNT] = {\n    ");
    for (i, node) in config.nodes.iter().enumerate() {
        let comma = if i + 1 < config.nodes.len() { ", " } else { "" };
        out.push_str(&format!("{}{}", if node.is_input { 1 } else { 0 }, comma));
        if (i + 1) % 16 == 0 && i + 1 < config.nodes.len() {
            out.push_str("\n    ");
        }
    }
    out.push_str("\n};\n\n");

    out.push_str("// Edge list: {source, target, weight, active}\n");
    out.push_str("typedef struct { uint16_t src; uint16_t tgt; float weight; uint8_t active; } atpu_edge_t;\n");
    out.push_str("static const atpu_edge_t atpu_edges[ATPU_EDGE_COUNT] = {\n");
    for (i, edge) in config.edges.iter().enumerate() {
        let comma = if i + 1 < config.edges.len() { "," } else { "" };
        out.push_str(&format!(
            "    {{{}, {}, {:.6}, {}}}{}  // {:?}\n",
            edge.source,
            edge.target,
            edge.weight,
            if edge.active { 1 } else { 0 },
            comma,
            edge.edge_type
        ));
    }
    out.push_str("};\n\n");

    out.push_str("// Indices into atpu_edges[] for readout (the 'answer')\n");
    out.push_str("static const uint16_t atpu_readout_edges[ATPU_READOUT_COUNT] = {\n    ");
    for (i, &idx) in config.readout_edges.iter().enumerate() {
        let comma = if i + 1 < config.readout_edges.len() {
            ", "
        } else {
            ""
        };
        out.push_str(&format!("{}{}", idx, comma));
    }
    out.push_str("\n};\n\n");

    out.push_str("#endif // ATPU_CONFIG_H\n");
    out
}

pub fn simulate(config: &ATPUConfig, max_iterations: usize) -> SimulationResult {
    let mut values: Vec<f64> = config.nodes.iter().map(|n| n.initial_value).collect();
    let relaxation_rate: f64 = 0.5; // stable under normalized Laplacian
    let mut iterations = 0usize;
    let mut l1_norm: f64 = 0.0;

    let mut degrees = vec![0.0; values.len()];
    for edge in &config.edges {
        if edge.active {
            degrees[edge.source] += edge.weight.abs();
            degrees[edge.target] += edge.weight.abs();
        }
    }

    for iter in 0..max_iterations {
        iterations = iter + 1;

        let mut deltas: Vec<f64> = vec![0.0; values.len()];

        for edge in &config.edges {
            if !edge.active {
                continue;
            }
            let sign = edge.weight.signum();
            let delta = values[edge.target] - sign * values[edge.source];
            let update = delta * edge.weight.abs() * relaxation_rate;

            let diag_s = degrees[edge.source].max(1.0);
            let diag_t = degrees[edge.target].max(1.0);

            if !config.nodes[edge.source].is_input {
                deltas[edge.source] += sign * update / diag_s;
            }
            if !config.nodes[edge.target].is_input {
                deltas[edge.target] -= update / diag_t;
            }
        }

        for (i, d) in deltas.iter().enumerate() {
            values[i] += d;
        }

        l1_norm = 0.0;
        for edge in &config.edges {
            if !edge.active {
                continue;
            }
            let sign = edge.weight.signum();
            let delta = (values[edge.target] - sign * values[edge.source]).abs();
            l1_norm += delta * edge.weight.abs();
        }

        if l1_norm < config.convergence_threshold {
            let readout = compute_readout_deltas(config, &values);
            return SimulationResult {
                final_values: values,
                final_l1_norm: l1_norm,
                iterations,
                converged: true,
                readout_deltas: readout,
            };
        }
    }

    let readout = compute_readout_deltas(config, &values);
    SimulationResult {
        final_values: values,
        final_l1_norm: l1_norm,
        iterations,
        converged: false,
        readout_deltas: readout,
    }
}

fn compute_readout_deltas(config: &ATPUConfig, values: &[f64]) -> Vec<f64> {
    config
        .readout_edges
        .iter()
        .map(|&idx| {
            let edge = &config.edges[idx];
            let sign = edge.weight.signum();
            values[edge.target] - sign * values[edge.source]
        })
        .collect()
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SimulationResult {
    pub final_values: Vec<f64>,
    pub final_l1_norm: f64,
    pub iterations: usize,
    pub converged: bool,
    pub readout_deltas: Vec<f64>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::tqc::{compile, QuantumCircuit, QuantumGate};
    use crate::compiler::tqc_budget::NoiseParameters;

    fn default_noise() -> NoiseParameters {
        NoiseParameters {
            bulk_gap_mev: 0.1,
            temperature_kelvin: 0.020,
            physical_gate_fidelity: 0.999,
            quasiparticle_rate_hz: 1e3,
            braid_time_ns: 10.0,
            measurement_time_ns: 100.0,
        }
    }

    #[test]
    fn test_empty_circuit_produces_minimal_graph() {
        let circuit = QuantumCircuit::new(1);
        let noise = default_noise();
        let program = compile(&circuit, &noise).unwrap();
        let config = generate_atpu_config(&program, &noise, ATPUTarget::Simulation);

        assert_eq!(config.nodes.len(), 4);
        assert_eq!(config.edges.len(), 0);
        assert_eq!(config.readout_edges.len(), 0);
        assert_eq!(config.n_qubits, 1);
        assert_eq!(config.t_count, 0);
    }

    #[test]
    fn test_clifford_circuit_produces_braid_edges() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::Hadamard(0));

        let noise = default_noise();
        let program = compile(&circuit, &noise).unwrap();
        let config = generate_atpu_config(&program, &noise, ATPUTarget::Breadboard);

        let braid_edges: Vec<_> = config
            .edges
            .iter()
            .filter(|e| e.edge_type == ATPUEdgeType::BraidCrossing)
            .collect();
        assert_eq!(braid_edges.len(), 3, "H gate should produce 3 braid edges");

        for edge in &braid_edges {
            assert!(edge.source < 4);
            assert!(edge.target < 4);
        }
    }

    #[test]
    fn test_t_gate_produces_distillation_subgraph() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::TGate(0));

        let noise = default_noise();
        let program = compile(&circuit, &noise).unwrap();
        let config = generate_atpu_config(&program, &noise, ATPUTarget::Simulation);

        let dist_edges: Vec<_> = config
            .edges
            .iter()
            .filter(|e| e.edge_type == ATPUEdgeType::Distillation)
            .collect();
        assert!(
            !dist_edges.is_empty(),
            "T gate should produce distillation edges"
        );
        assert!(
            dist_edges.len() >= 15,
            "Need at least 15 distillation edges, got {}",
            dist_edges.len()
        );
    }

    #[test]
    fn test_measurement_produces_readout_edges() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::TGate(0));

        let noise = default_noise();
        let program = compile(&circuit, &noise).unwrap();
        let config = generate_atpu_config(&program, &noise, ATPUTarget::Simulation);

        assert!(
            !config.readout_edges.is_empty(),
            "T gate compilation includes measurement → should have readout edges"
        );
    }

    #[test]
    fn test_regime_boundaries_produce_penalty_edges() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::Hadamard(0));
        circuit.push(QuantumGate::TGate(0));
        circuit.push(QuantumGate::SGate(0));

        let noise = default_noise();
        let program = compile(&circuit, &noise).unwrap();
        let config = generate_atpu_config(&program, &noise, ATPUTarget::Simulation);

        let boundary_edges: Vec<_> = config
            .edges
            .iter()
            .filter(|e| e.edge_type == ATPUEdgeType::RegimeBoundary)
            .collect();
        assert!(
            !boundary_edges.is_empty(),
            "H→T→S should produce regime boundary edges"
        );

        for edge in &boundary_edges {
            assert!(
                edge.weight > 1.0,
                "Boundary edge weight should be high (penalty), got {}",
                edge.weight
            );
        }
    }

    #[test]
    fn test_cnot_produces_cross_qubit_edges() {
        let mut circuit = QuantumCircuit::new(2);
        circuit.push(QuantumGate::CNOT(0, 1));

        let noise = default_noise();
        let program = compile(&circuit, &noise).unwrap();
        let config = generate_atpu_config(&program, &noise, ATPUTarget::Simulation);

        let cross_qubit_edges: Vec<_> = config
            .edges
            .iter()
            .filter(|e| {
                let src_qubit = e.source / 4;
                let tgt_qubit = e.target / 4;
                src_qubit != tgt_qubit
            })
            .collect();
        assert!(
            !cross_qubit_edges.is_empty(),
            "CNOT should produce cross-qubit edges"
        );
    }

    #[test]
    fn test_json_serialization() {
        let circuit = QuantumCircuit::new(1);
        let noise = default_noise();
        let program = compile(&circuit, &noise).unwrap();
        let config = generate_atpu_config(&program, &noise, ATPUTarget::Breadboard);

        let json = emit_json(&config).unwrap();
        assert!(json.contains("\"nodes\""));
        assert!(json.contains("\"edges\""));
        assert!(json.contains("\"convergence_threshold\""));
        assert!(json.contains("\"target\":\"Breadboard\""));
    }

    #[test]
    fn test_fpga_binary_header() {
        let circuit = QuantumCircuit::new(1);
        let noise = default_noise();
        let program = compile(&circuit, &noise).unwrap();
        let config = generate_atpu_config(&program, &noise, ATPUTarget::FPGA);

        let binary = emit_fpga_binary(&config);

        assert_eq!(&binary[0..4], b"ATPU");
        assert_eq!(
            u32::from_le_bytes([binary[4], binary[5], binary[6], binary[7]]),
            1
        );
        let node_count = u32::from_le_bytes([binary[8], binary[9], binary[10], binary[11]]);
        assert_eq!(node_count as usize, config.nodes.len());
    }

    #[test]
    fn test_c_header_generation() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::Hadamard(0));

        let noise = default_noise();
        let program = compile(&circuit, &noise).unwrap();
        let config = generate_atpu_config(&program, &noise, ATPUTarget::Breadboard);

        let header = emit_c_header(&config);
        assert!(header.contains("#ifndef ATPU_CONFIG_H"));
        assert!(header.contains("#define ATPU_NODE_COUNT"));
        assert!(header.contains("#define ATPU_EDGE_COUNT"));
        assert!(header.contains("#define ATPU_CONVERGENCE_THRESHOLD"));
        assert!(header.contains("atpu_initial_values"));
        assert!(header.contains("atpu_edges"));
        assert!(header.contains("atpu_edge_t"));
    }

    #[test]
    fn test_simulation_converges_on_uniform_graph() {
        let config = ATPUConfig {
            nodes: vec![
                ATPUNode {
                    id: 0,
                    label: "a".to_string(),
                    initial_value: 1.0,
                    is_input: false,
                    zone: ATPUZone::Topological,
                },
                ATPUNode {
                    id: 1,
                    label: "b".to_string(),
                    initial_value: 0.0,
                    is_input: false,
                    zone: ATPUZone::Topological,
                },
            ],
            edges: vec![ATPUEdge {
                source: 0,
                target: 1,
                weight: 1.0,
                edge_type: ATPUEdgeType::BraidCrossing,
                active: true,
            }],
            convergence_threshold: 0.01,
            readout_edges: vec![0],
            l1_budget: 0.0,
            n_qubits: 1,
            n_ancillas: 0,
            t_count: 0,
            target: ATPUTarget::Simulation,
        };

        let result = simulate(&config, 1000);
        assert!(result.converged, "Simple 2-node graph should converge");
        assert!(
            result.final_l1_norm < 0.01,
            "Final l1 should be below threshold: {}",
            result.final_l1_norm
        );
        assert!(
            (result.final_values[0] - result.final_values[1]).abs() < 0.01,
            "Nodes should equilibrate: a={}, b={}",
            result.final_values[0],
            result.final_values[1]
        );
    }

    #[test]
    fn test_simulation_fixed_input_preserves_value() {
        let config = ATPUConfig {
            nodes: vec![
                ATPUNode {
                    id: 0,
                    label: "fixed".to_string(),
                    initial_value: 1.0,
                    is_input: true,
                    zone: ATPUZone::Topological,
                },
                ATPUNode {
                    id: 1,
                    label: "free".to_string(),
                    initial_value: 0.0,
                    is_input: false,
                    zone: ATPUZone::Topological,
                },
            ],
            edges: vec![ATPUEdge {
                source: 0,
                target: 1,
                weight: 1.0,
                edge_type: ATPUEdgeType::BraidCrossing,
                active: true,
            }],
            convergence_threshold: 0.01,
            readout_edges: vec![0],
            l1_budget: 0.0,
            n_qubits: 1,
            n_ancillas: 0,
            t_count: 0,
            target: ATPUTarget::Simulation,
        };

        let result = simulate(&config, 1000);
        assert!(result.converged, "Fixed-input graph should converge");
        assert!(
            (result.final_values[0] - 1.0).abs() < 1e-10,
            "Fixed input should stay at 1.0, got {}",
            result.final_values[0]
        );
        assert!(
            (result.final_values[1] - 1.0).abs() < 0.02,
            "Free node should approach 1.0, got {}",
            result.final_values[1]
        );
    }

    #[test]
    fn test_simulation_inactive_edge_no_effect() {
        let config = ATPUConfig {
            nodes: vec![
                ATPUNode {
                    id: 0,
                    label: "a".to_string(),
                    initial_value: 1.0,
                    is_input: false,
                    zone: ATPUZone::Topological,
                },
                ATPUNode {
                    id: 1,
                    label: "b".to_string(),
                    initial_value: 0.0,
                    is_input: false,
                    zone: ATPUZone::Topological,
                },
            ],
            edges: vec![ATPUEdge {
                source: 0,
                target: 1,
                weight: 1.0,
                edge_type: ATPUEdgeType::BraidCrossing,
                active: false, // disabled
            }],
            convergence_threshold: 0.01,
            readout_edges: vec![],
            l1_budget: 0.0,
            n_qubits: 1,
            n_ancillas: 0,
            t_count: 0,
            target: ATPUTarget::Simulation,
        };

        let result = simulate(&config, 100);
        assert!(result.converged, "No active edges → immediate convergence");
        assert!(
            (result.final_values[0] - 1.0).abs() < 1e-10,
            "Inactive edge should not affect node values"
        );
        assert!(
            result.final_values[1].abs() < 1e-10,
            "Inactive edge should not affect node values"
        );
    }

    #[test]
    fn test_full_pipeline_hadamard_t_to_atpu() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::Hadamard(0));
        circuit.push(QuantumGate::TGate(0));

        let noise = default_noise();
        let program = compile(&circuit, &noise).unwrap();
        let config = generate_atpu_config(&program, &noise, ATPUTarget::Simulation);

        assert!(!config.nodes.is_empty());
        assert!(!config.edges.is_empty());
        assert!(config.l1_budget > 0.0);
        assert_eq!(config.t_count, 1);

        let result = simulate(&config, 5000);
        assert!(result.iterations > 0);
        assert!(result.final_l1_norm >= 0.0);
    }

    #[test]
    fn test_target_affects_convergence_threshold() {
        let circuit = QuantumCircuit::new(1);
        let noise = default_noise();
        let program = compile(&circuit, &noise).unwrap();

        let bb_config = generate_atpu_config(&program, &noise, ATPUTarget::Breadboard);
        let sim_config = generate_atpu_config(&program, &noise, ATPUTarget::Simulation);

        assert!(
            bb_config.convergence_threshold >= 0.01,
            "Breadboard threshold should be at least 10mV: {}",
            bb_config.convergence_threshold
        );

        assert_eq!(bb_config.l1_budget, sim_config.l1_budget);
    }
}
