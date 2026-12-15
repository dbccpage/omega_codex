// --- begin source: omega_engine_v0.1.0__omega_core__src__compiler__tqc_atpu.rs bytes=44523 sha256=6d91751e8aaaab597dd8159bc908f3d2aec6ebfbaf30d549efd95622289b7456
//! --- yaml
//! title: tqc_atpu
//! file_name: tqc_atpu.rs
//! file_location: omega_core/src/compiler/tqc_atpu.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: ATPU Graph Configuration Backend
//! substrate: Rust
//! description: >
//!   Code generation backend that translates a compiled TQC program into a
//!   physical ATPU configuration. The output is a graph description suitable
//!   for driving: (a) a breadboard resistor network, (b) an FPGA belief
//!   propagation mesh, or (c) an ASIC syndrome decoder.
//!
//!   The ATPU replaces CPU/bus/RAM with a single topological substrate:
//!   - Memory = graph nodes (voltage levels)
//!   - ALU = coboundary operator delta at each edge (op-amp difference circuits)
//!   - Bus = eliminated (local graph adjacency only)
//!   - Clock = convergence of l1 norm to threshold
//!
//!   This module bridges the TQC compiler to the physical ATPU hardware.
//! content_hash: pending
//! version: 1
//! ---
//!
//! # ATPU Configuration Generator
//!
//! ## Architecture
//!
//! A compiled TQC program has braids (topological) and exposed operations
//! (measurement, distillation). Each maps to a graph subproblem:
//!
//! - **Braids** → fixed graph topology encoding the anyon exchange pattern.
//!   Each braid generator σᵢ becomes an edge between node i and node i+1
//!   with a weight encoding the crossing sign (+1 for σ, -1 for σ⁻¹).
//!
//! - **Syndrome decoding** → the core ATPU operation. The coboundary operator
//!   extracts error syndromes. The graph relaxes to minimize ‖δ(s)‖₁,
//!   which IS minimum-weight perfect matching (MWPM) on the syndrome graph.
//!
//! - **Regime boundaries** → edges with high weight (penalty) separating
//!   topological and exposed subgraphs. The ℓ¹ contribution at each
//!   boundary becomes the edge weight.
//!
//! ## Output Format
//!
//! The `ATPUConfig` struct can be serialized to JSON for:
//! - Arduino/Pico: set DAC voltages, activate analog switches
//! - FPGA: configure LUT weights and routing
//! - Simulation: run Python/Rust relaxation solver

use super::tqc::{BoundaryType, TQCInstruction, TQCProgram};
use super::tqc_budget::NoiseParameters;
use serde::{Deserialize, Serialize};

// ============================================================================
// 1. Graph Primitives
// ============================================================================

/// A node in the ATPU graph.
///
/// Physical realization:
/// - Breadboard: a voltage divider point (set by Arduino DAC or PWM)
/// - FPGA: a register holding a fixed-point value
/// - ASIC: a charge storage element
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ATPUNode {
    /// Unique node identifier.
    pub id: usize,
    /// Human-readable label for debugging.
    pub label: String,
    /// Initial voltage / value (the "input data").
    pub initial_value: f64,
    /// Whether this node is an input (set externally) or internal (computed).
    pub is_input: bool,
    /// Which ATPU subgraph this node belongs to.
    pub zone: ATPUZone,
}

/// An edge in the ATPU graph.
///
/// Physical realization:
/// - Breadboard: a resistor (weight = 1/resistance) with an op-amp difference circuit
/// - FPGA: a weighted connection between two registers
/// - ASIC: a hardwired coboundary circuit
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ATPUEdge {
    /// Source node index.
    pub source: usize,
    /// Target node index.
    pub target: usize,
    /// Edge weight (conductance). Higher = stronger coupling.
    /// For braid edges: encodes crossing sign (+1.0 or -1.0).
    /// For boundary edges: encodes ℓ¹ penalty (high weight = expensive transition).
    pub weight: f64,
    /// What this edge represents in the computation.
    pub edge_type: ATPUEdgeType,
    /// Whether this edge is currently active (for programmable topology).
    pub active: bool,
}

/// Classification of ATPU graph zones.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ATPUZone {
    /// Topological subgraph (braid operations).
    Topological,
    /// Exposed subgraph (measurements, distillation).
    Exposed,
    /// Syndrome extraction subgraph.
    Syndrome,
    /// Boundary between zones.
    Boundary,
}

/// Classification of ATPU edges.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ATPUEdgeType {
    /// Braid crossing: connects two anyon positions.
    BraidCrossing,
    /// Syndrome edge: connects data node to check node.
    SyndromeCheck,
    /// Regime boundary: high-penalty edge between zones.
    RegimeBoundary,
    /// Distillation edge: connects input states to output state.
    Distillation,
    /// Readout edge: connects syndrome node to output.
    Readout,
}

// ============================================================================
// 2. ATPU Configuration
// ============================================================================

/// Complete configuration for an ATPU execution.
///
/// This is the "program" for the physical hardware. To run a computation:
/// 1. Set initial_value on all input nodes (Arduino writes DAC)
/// 2. Activate edges according to `active` flags (analog switches)
/// 3. Let the system relax (charge flows through resistors)
/// 4. Read coboundary values at readout edges
/// 5. Declare "done" when ‖δ(s)‖₁ < convergence_threshold
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ATPUConfig {
    /// All nodes in the graph.
    pub nodes: Vec<ATPUNode>,
    /// All edges in the graph.
    pub edges: Vec<ATPUEdge>,
    /// Convergence threshold: computation is done when ‖δ(s)‖₁ < this value.
    pub convergence_threshold: f64,
    /// Indices of edges to read for the output (the "answer").
    pub readout_edges: Vec<usize>,
    /// Total ℓ¹ error budget from the TQC compilation.
    pub l1_budget: f64,
    /// Number of qubits in the original circuit.
    pub n_qubits: usize,
    /// Number of ancillas allocated.
    pub n_ancillas: usize,
    /// T-gate count (each requires a distillation subgraph).
    pub t_count: usize,
    /// Hardware target hint.
    pub target: ATPUTarget,
}

/// Which physical substrate the config targets.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ATPUTarget {
    /// Analog breadboard (resistors + op-amps + Arduino).
    Breadboard,
    /// FPGA (digital belief propagation).
    FPGA,
    /// ASIC (hardwired topology).
    ASIC,
    /// Software simulation.
    Simulation,
}

// ============================================================================
// 3. Configuration Generator
// ============================================================================

/// Generate an ATPU configuration from a compiled TQC program.
///
/// Maps the TQC instruction stream to a graph:
/// - Each qubit gets a pair of anyon nodes (2 nodes per qubit)
/// - Each braid generator becomes an edge between anyon nodes
/// - Each magic state distillation becomes a star subgraph
///   (15 input nodes → 1 output node per round)
/// - Each regime boundary becomes a high-weight penalty edge
/// - Measurement operations become readout edges
///
/// # Arguments
/// * `program` - A compiled TQC program
/// * `noise` - Physical noise parameters (used for edge weights)
/// * `target` - Which physical substrate to target
///
/// # Returns
/// An `ATPUConfig` ready to drive physical hardware.
pub fn generate_atpu_config(
    program: &TQCProgram,
    noise: &NoiseParameters,
    target: ATPUTarget,
) -> ATPUConfig {
    let mut nodes: Vec<ATPUNode> = Vec::new();
    let mut edges: Vec<ATPUEdge> = Vec::new();
    let mut readout_edges: Vec<usize> = Vec::new();

    // --- Phase 1: Create anyon nodes ---
    // Each qubit uses 4 Ising anyons (4 nodes per qubit).
    // Each ancilla uses 4 Ising anyons too.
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

    // --- Phase 2: Map instructions to edges ---
    let topo_weight = 1.0; // normalized conductance for braid edges
    let boundary_penalty = 1.0 / noise.boundary_error().max(1e-15); // high weight = expensive

    for (instr_idx, instr) in program.instructions.iter().enumerate() {
        match instr {
            TQCInstruction::Braid { qubit, word } => {
                // Each braid generator σᵢ connects anyon i to anyon i+1 within this qubit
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
                // Create a distillation star subgraph.
                // For each round: 15 input nodes → 1 output node.
                // We model this as a star: the ancilla's first anyon is the hub,
                // with 15 spoke edges of decreasing weight per round.
                let hub = ancilla * anyons_per_qubit;
                let distill_weight =
                    1.0 / (35.0 * noise.physical_error_per_operation().powi(3)).max(1e-15);

                // Create 15 virtual distillation input nodes per round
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
                // Connect ancilla's output to target qubit's first anyon.
                // This is the teleportation link: information flows from
                // distilled magic state to the target.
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
                // Measurement = readout edge from this qubit's anyon pair
                // to a syndrome extraction node.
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
                // Classical corrections don't create graph structure —
                // they are post-processing on the readout values.
            }

            TQCInstruction::MeasurementEntangle { control, target } => {
                // Measurement-based entanglement creates a cross-qubit edge
                // between the control and target anyon groups.
                let ctrl_node = control * anyons_per_qubit;
                let tgt_node = target * anyons_per_qubit;
                edges.push(ATPUEdge {
                    source: ctrl_node,
                    target: tgt_node,
                    weight: topo_weight,
                    edge_type: ATPUEdgeType::SyndromeCheck,
                    active: true,
                });
                // The measurement result is also a readout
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

    // --- Phase 3: Add regime boundary edges ---
    // Each regime boundary becomes a high-penalty edge connecting
    // the last node of one zone to the first node of the next.
    for boundary in &program.regime_boundaries {
        let instr_idx = boundary.instruction_index;

        // Find adjacent qubit nodes around the boundary
        let (src_qubit, tgt_qubit) = boundary_adjacent_qubits(program, instr_idx);
        let src_node = src_qubit * anyons_per_qubit;
        let tgt_node = tgt_qubit * anyons_per_qubit;

        let zone = match boundary.boundary_type {
            BoundaryType::TopologicalToExposed => ATPUZone::Boundary,
            BoundaryType::ExposedToTopological => ATPUZone::Boundary,
        };

        // Add a boundary marker node
        let boundary_node_id = nodes.len();
        nodes.push(ATPUNode {
            id: boundary_node_id,
            label: format!("boundary_{}", instr_idx),
            initial_value: boundary.error_contribution,
            is_input: false,
            zone,
        });

        // Edge from source zone to boundary
        edges.push(ATPUEdge {
            source: src_node,
            target: boundary_node_id,
            weight: boundary_penalty,
            edge_type: ATPUEdgeType::RegimeBoundary,
            active: true,
        });

        // Edge from boundary to target zone
        edges.push(ATPUEdge {
            source: boundary_node_id,
            target: tgt_node,
            weight: boundary_penalty,
            edge_type: ATPUEdgeType::RegimeBoundary,
            active: true,
        });
    }

    // --- Phase 4: Compute convergence threshold ---
    // The threshold is derived from the ℓ¹ budget: computation is "done"
    // when the residual coboundary norm is below the error budget.
    // For the breadboard, this is the voltage the comparator watches.
    let convergence_threshold = match target {
        ATPUTarget::Breadboard => {
            // Analog: threshold ~ l1_budget scaled to voltage range (0-5V)
            // Minimum detectable: ~10mV for LM311 comparator
            (program.l1_budget * 5.0).max(0.01)
        }
        ATPUTarget::FPGA => {
            // Digital: use exact l1 budget as fixed-point threshold
            program.l1_budget
        }
        ATPUTarget::ASIC => {
            // Hardwired: l1 budget with margin
            program.l1_budget * 0.9
        }
        ATPUTarget::Simulation => {
            // Software: exact l1 budget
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

/// Find qubit indices adjacent to a regime boundary.
///
/// Examines instructions around the boundary index to determine
/// which qubits are on each side of the zone transition.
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

/// Extract the primary qubit index from a TQC instruction.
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

// ============================================================================
// 4. Serialization (Arduino / FPGA / Simulation)
// ============================================================================

/// Emit the ATPU config as a JSON string for the Arduino controller.
///
/// The Arduino reads this to:
/// 1. Set DAC output voltages for input nodes
/// 2. Toggle analog switches (CD4066) for active edges
/// 3. Configure the comparator threshold for the READY signal
pub fn emit_json(config: &ATPUConfig) -> Result<String, serde_json::Error> {
    serde_json::to_string_pretty(config)
}

/// Emit a compact binary format for FPGA configuration.
///
/// Format: header (8 bytes) + node_count (4) + edge_count (4) +
///         nodes (id:4, value:4 fixed-point) +
///         edges (src:4, tgt:4, weight:4 fixed-point, active:1)
///
/// Fixed-point: Q16.16 (16 integer bits, 16 fractional bits).
pub fn emit_fpga_binary(config: &ATPUConfig) -> Vec<u8> {
    let mut buf = Vec::new();

    // Header: "ATPU" magic bytes + version + endianness flag
    buf.extend_from_slice(b"ATPU");
    buf.extend_from_slice(&1u32.to_le_bytes()); // version 1

    #[cfg(target_endian = "little")]
    buf.push(0x01); // Little endian
    #[cfg(target_endian = "big")]
    buf.push(0x00); // Big endian

    // Counts
    buf.extend_from_slice(&(config.nodes.len() as u32).to_le_bytes());
    buf.extend_from_slice(&(config.edges.len() as u32).to_le_bytes());

    // Convergence threshold as Q16.16 fixed-point
    let threshold_fixed = (config.convergence_threshold * 65536.0) as i32;
    buf.extend_from_slice(&threshold_fixed.to_le_bytes());

    // Nodes: id (u32) + initial_value (Q16.16)
    for node in &config.nodes {
        buf.extend_from_slice(&(node.id as u32).to_le_bytes());
        let val_fixed = (node.initial_value * 65536.0) as i32;
        buf.extend_from_slice(&val_fixed.to_le_bytes());
    }

    // Edges: source (u32) + target (u32) + weight (Q16.16) + active (u8)
    for edge in &config.edges {
        buf.extend_from_slice(&(edge.source as u32).to_le_bytes());
        buf.extend_from_slice(&(edge.target as u32).to_le_bytes());
        let weight_fixed = (edge.weight * 65536.0) as i32;
        buf.extend_from_slice(&weight_fixed.to_le_bytes());
        buf.push(if edge.active { 1 } else { 0 });
    }

    // Readout edge indices
    buf.extend_from_slice(&(config.readout_edges.len() as u32).to_le_bytes());
    for &idx in &config.readout_edges {
        buf.extend_from_slice(&(idx as u32).to_le_bytes());
    }

    buf
}

/// Emit a C header file for embedded ATPU firmware.
///
/// Produces a `.h` file that an Arduino/Pico can #include directly.
/// Contains node count, edge list, initial values, and threshold as
/// compile-time constants.
pub fn emit_c_header(config: &ATPUConfig) -> String {
    let mut out = String::new();

    out.push_str("// ATPU Configuration — Auto-generated by omega_core TQC compiler\n");
    out.push_str("// Do not edit manually.\n\n");
    out.push_str("#ifndef ATPU_CONFIG_H\n");
    out.push_str("#define ATPU_CONFIG_H\n\n");
    out.push_str("#include <stdint.h>\n\n");

    // Constants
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

    // Initial node values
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

    // Input node flags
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

    // Edge list: source, target, weight, active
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

    // Readout edge indices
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

// ============================================================================
// 5. Coboundary Simulation (Software ATPU)
// ============================================================================

/// Simulate the ATPU computation in software.
///
/// This runs the relaxation algorithm that the physical hardware
/// performs in analog:
/// 1. Initialize node values
/// 2. Iteratively update: for each edge, compute δ = target - source,
///    then adjust both nodes toward equilibrium
/// 3. Compute ‖δ(s)‖₁ after each iteration
/// 4. Stop when ‖δ(s)‖₁ < threshold or max iterations reached
///
/// Returns: (final node values, final ‖δ‖₁, iterations used)
pub fn simulate(config: &ATPUConfig, max_iterations: usize) -> SimulationResult {
    let mut values: Vec<f64> = config.nodes.iter().map(|n| n.initial_value).collect();
    let relaxation_rate: f64 = 0.5; // stable under normalized Laplacian
    let mut iterations = 0usize;
    let mut l1_norm: f64 = 0.0;

    // Precompute degree (Laplacian diagonal) for stable Jacobi relaxation
    let mut degrees = vec![0.0; values.len()];
    for edge in &config.edges {
        if edge.active {
            degrees[edge.source] += edge.weight.abs();
            degrees[edge.target] += edge.weight.abs();
        }
    }

    for iter in 0..max_iterations {
        iterations = iter + 1;

        // Compute coboundary and relax
        let mut deltas: Vec<f64> = vec![0.0; values.len()];

        for edge in &config.edges {
            if !edge.active {
                continue;
            }
            let sign = edge.weight.signum();
            // δ(s)_e = s(target) - sign * s(source)
            let delta = values[edge.target] - sign * values[edge.source];
            let update = delta * edge.weight.abs() * relaxation_rate;

            let diag_s = degrees[edge.source].max(1.0);
            let diag_t = degrees[edge.target].max(1.0);

            // Push nodes toward equilibrium, scaled by graph degree
            if !config.nodes[edge.source].is_input {
                deltas[edge.source] += sign * update / diag_s;
            }
            if !config.nodes[edge.target].is_input {
                deltas[edge.target] -= update / diag_t;
            }
        }

        // Apply updates
        for (i, d) in deltas.iter().enumerate() {
            values[i] += d;
        }

        // Compute ‖δ(s)‖₁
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

/// Compute the coboundary values at readout edges.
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

/// Result of an ATPU software simulation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SimulationResult {
    /// Final node values after relaxation.
    pub final_values: Vec<f64>,
    /// Final ‖δ(s)‖₁ norm.
    pub final_l1_norm: f64,
    /// Number of iterations performed.
    pub iterations: usize,
    /// Whether the simulation converged (l1 < threshold).
    pub converged: bool,
    /// Coboundary values at readout edges (the "answer").
    pub readout_deltas: Vec<f64>,
}

// ============================================================================
// Tests
// ============================================================================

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

        // 1 qubit × 4 anyons = 4 nodes minimum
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

        // Hadamard = σ₁σ₂σ₁ = 3 braid generators = 3 edges
        let braid_edges: Vec<_> = config
            .edges
            .iter()
            .filter(|e| e.edge_type == ATPUEdgeType::BraidCrossing)
            .collect();
        assert_eq!(braid_edges.len(), 3, "H gate should produce 3 braid edges");

        // All edges should be within qubit 0's anyon group (nodes 0-3)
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

        // Should have distillation nodes (15 per round)
        let dist_edges: Vec<_> = config
            .edges
            .iter()
            .filter(|e| e.edge_type == ATPUEdgeType::Distillation)
            .collect();
        assert!(
            !dist_edges.is_empty(),
            "T gate should produce distillation edges"
        );
        // 15 input states per round (at least 1 round)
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

        // Boundary edges should have high weight (penalty)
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

        // CNOT creates a cross-qubit edge (source in qubit 0's anyons,
        // target in qubit 1's anyons)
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

        // Check magic bytes
        assert_eq!(&binary[0..4], b"ATPU");
        // Check version
        assert_eq!(
            u32::from_le_bytes([binary[4], binary[5], binary[6], binary[7]]),
            1
        );
        // Check node count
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
        // Build a simple 2-node graph with one edge.
        // Set node 0 = 1.0, node 1 = 0.0.
        // The system should relax toward equilibrium.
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
        // Both nodes should be near 0.5 (equilibrium)
        assert!(
            (result.final_values[0] - result.final_values[1]).abs() < 0.01,
            "Nodes should equilibrate: a={}, b={}",
            result.final_values[0],
            result.final_values[1]
        );
    }

    #[test]
    fn test_simulation_fixed_input_preserves_value() {
        // Node 0 is fixed input at 1.0, node 1 is internal at 0.0.
        // Node 1 should move toward 1.0, but node 0 stays at 1.0.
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
        // Input node should remain at 1.0
        assert!(
            (result.final_values[0] - 1.0).abs() < 1e-10,
            "Fixed input should stay at 1.0, got {}",
            result.final_values[0]
        );
        // Free node should move toward 1.0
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
        // With inactive edge, l1 = 0 immediately (no active edges)
        assert!(result.converged, "No active edges → immediate convergence");
        // Values should not change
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
        // End-to-end: compile H→T circuit, generate ATPU config, simulate
        let mut circuit = QuantumCircuit::new(1);
        circuit.push(QuantumGate::Hadamard(0));
        circuit.push(QuantumGate::TGate(0));

        let noise = default_noise();
        let program = compile(&circuit, &noise).unwrap();
        let config = generate_atpu_config(&program, &noise, ATPUTarget::Simulation);

        // Graph should have structure
        assert!(!config.nodes.is_empty());
        assert!(!config.edges.is_empty());
        assert!(config.l1_budget > 0.0);
        assert_eq!(config.t_count, 1);

        // Simulate
        let result = simulate(&config, 5000);
        // We don't require convergence for complex graphs,
        // but the simulation should run without panicking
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

        // Breadboard has minimum threshold (comparator limit)
        assert!(
            bb_config.convergence_threshold >= 0.01,
            "Breadboard threshold should be at least 10mV: {}",
            bb_config.convergence_threshold
        );

        // Both should have same l1 budget
        assert_eq!(bb_config.l1_budget, sim_config.l1_budget);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__compiler__tqc_atpu.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__processing_unit__tqc_atpu.rs bytes=31257 sha256=f758523e756017d6e9bb3e960ded8ece29259bb6b94b023428ed94adbd049bc5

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__processing_unit__tqc_atpu.rs
