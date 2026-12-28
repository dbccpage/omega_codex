//! --- yaml
//! title: braid_schedule
//! file_name: braid_schedule.rs
//! file_location: omega_engine/crates_rs/auto_p/compiler/braid_schedule.rs
//! status: Liquid
//! invariance_level: Tier 0
//! logic_system: Physical strand schedule
//! substrate: Rust
//! ---
//! Lowers PTIR bytecode to a schedule of strand exchanges.
//!
//! A `DualWitnessCertificate` records three caller-set flags. This module
//! refuses a false flag and stores the certificate's existing receipt hash.
//! It does not recompute divergence, an operator bound, slackness, or a Lean
//! declaration.

use std::collections::{HashMap, HashSet};

use blake3::Hash;
use serde::{Deserialize, Serialize};

use crate::compiler::ptir::DualWitnessCertificate;
use crate::compiler::ptir_bytecode::{
    PtirBytecodeBundle, PtirBytecodeError, PtirInstruction, PtirOpcode,
};
use crate::compiler::string_diagram::Parity;

pub type PhysicalStrandId = usize;
pub type LogicalQubitId = usize;

/// One exchange of two physical strands.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PhysicalBraidOp {
    pub op_id: usize,
    pub originating_module: String,
    pub logical_qubit: LogicalQubitId,
    pub strand_a: PhysicalStrandId,
    pub strand_b: PhysicalStrandId,
    pub is_inverse: bool,
    pub duration_ns: f64,
    pub phase: f64,
    pub parity: Parity,
    pub dual_witness_hash: Option<Hash>,
}

impl PhysicalBraidOp {
    #[inline]
    pub fn strands(&self) -> (PhysicalStrandId, PhysicalStrandId) {
        (self.strand_a.min(self.strand_b), self.strand_a.max(self.strand_b))
    }

    /// Two operations conflict when they name the same strand.
    #[inline]
    pub fn conflicts_with(&self, other: &Self) -> bool {
        self.strand_a == other.strand_a
            || self.strand_a == other.strand_b
            || self.strand_b == other.strand_a
            || self.strand_b == other.strand_b
    }
}

/// One time slice of non-overlapping exchanges.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BraidScheduleLayer {
    pub layer_index: usize,
    pub operations: Vec<PhysicalBraidOp>,
    pub duration_ns: f64,
}

impl BraidScheduleLayer {
    pub fn new(layer_index: usize) -> Self {
        Self {
            layer_index,
            operations: Vec::new(),
            duration_ns: 0.0,
        }
    }

    pub fn can_accommodate(&self, op: &PhysicalBraidOp) -> bool {
        self.operations.iter().all(|existing| !existing.conflicts_with(op))
    }

    pub fn add_op(&mut self, op: PhysicalBraidOp) {
        if op.duration_ns > self.duration_ns {
            self.duration_ns = op.duration_ns;
        }
        self.operations.push(op);
    }

    pub fn active_strands(&self) -> HashSet<PhysicalStrandId> {
        let mut set = HashSet::new();
        for op in &self.operations {
            set.insert(op.strand_a);
            set.insert(op.strand_b);
        }
        set
    }
}

/// Strand schedule for one bytecode bundle.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PhysicalQubitBraidSchedule {
    pub schedule_id: String,
    pub modules: Vec<String>,
    pub logical_qubits: usize,
    pub total_physical_strands: usize,
    pub layers: Vec<BraidScheduleLayer>,
    pub total_duration_ns: f64,
    pub total_operations_count: usize,
    pub witness_attestations: Vec<DualWitnessCertificate>,
    pub schedule_digest: Hash,
}

impl PhysicalQubitBraidSchedule {
    /// Refuse a layer that repeats a strand, a self-exchange, or an index past the allocated strands.
    pub fn verify_internal_consistency(&self) -> Result<(), ScheduleLoweringError> {
        for layer in &self.layers {
            let mut used_strands = HashSet::new();
            for op in &layer.operations {
                if op.strand_a == op.strand_b
                    || op.strand_a >= self.total_physical_strands
                    || op.strand_b >= self.total_physical_strands
                {
                    return Err(ScheduleLoweringError::BraidConflictError(format!(
                        "strand pair {} , {} is outside 0..{} in layer {}",
                        op.strand_a, op.strand_b, self.total_physical_strands, layer.layer_index
                    )));
                }
                if !used_strands.insert(op.strand_a) || !used_strands.insert(op.strand_b) {
                    return Err(ScheduleLoweringError::BraidConflictError(format!(
                        "strand collision in layer {}",
                        layer.layer_index
                    )));
                }
            }
        }
        Ok(())
    }

    pub fn to_schedule_manifest(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!(
            "=== Physical Qubit Braid Schedule: {} ===\n",
            self.schedule_id
        ));
        out.push_str(&format!("Modules: {}\n", self.modules.join(", ")));
        out.push_str(&format!(
            "Logical Qubits: {} | Physical Strands: {}\n",
            self.logical_qubits, self.total_physical_strands
        ));
        out.push_str(&format!(
            "Layers: {} | Operations: {} | Total Duration: {:.2} ns\n",
            self.layers.len(),
            self.total_operations_count,
            self.total_duration_ns
        ));
        out.push_str(&format!(
            "Witness attestations: {}\n",
            self.witness_attestations.len()
        ));
        out.push_str(&format!(
            "Schedule Digest: {}\n\n",
            self.schedule_digest.to_hex()
        ));
        for layer in &self.layers {
            out.push_str(&format!(
                "  Layer {:03} (Duration: {:.1} ns, Ops: {}):\n",
                layer.layer_index,
                layer.duration_ns,
                layer.operations.len()
            ));
            for op in &layer.operations {
                out.push_str(&format!(
                    "    - Op #{:04} [{}] Qubit {} : Strand {} <-> Strand {} (dir: {}, parity: {:?})\n",
                    op.op_id,
                    op.originating_module,
                    op.logical_qubit,
                    op.strand_a,
                    op.strand_b,
                    if op.is_inverse { "inv" } else { "fwd" },
                    op.parity
                ));
            }
        }
        out
    }
}

/// Failures while lowering bytecode or reading a witness attestation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScheduleLoweringError {
    DualWitnessRefusal { name: String, reason: String },
    MissingWitnessAttestation,
    StrandAllocationError(String),
    BraidConflictError(String),
    EmptyBytecodeError,
    IntegrityError(PtirBytecodeError),
}

impl std::fmt::Display for ScheduleLoweringError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ScheduleLoweringError::DualWitnessRefusal { name, reason } => {
                write!(f, "witness attestation refused for '{name}': {reason}")
            }
            ScheduleLoweringError::MissingWitnessAttestation => {
                write!(f, "no witness attestation was supplied")
            }
            ScheduleLoweringError::StrandAllocationError(msg) => {
                write!(f, "physical strand allocation error: {msg}")
            }
            ScheduleLoweringError::BraidConflictError(msg) => {
                write!(f, "braid scheduling conflict error: {msg}")
            }
            ScheduleLoweringError::EmptyBytecodeError => {
                write!(f, "cannot lower empty PTIR bytecode bundle")
            }
            ScheduleLoweringError::IntegrityError(err) => write!(f, "bytecode integrity error: {err}"),
        }
    }
}

impl std::error::Error for ScheduleLoweringError {}

fn table_string(
    bundle: &PtirBytecodeBundle,
    index: u32,
) -> Result<&str, ScheduleLoweringError> {
    bundle
        .string_table
        .get(index as usize)
        .map(String::as_str)
        .ok_or_else(|| {
            ScheduleLoweringError::IntegrityError(PtirBytecodeError::StringTableIndexOutOfBounds(
                index as usize,
                bundle.string_table.len(),
            ))
        })
}

fn allocated_qubit(
    alloc: &HashMap<String, Vec<LogicalQubitId>>,
    module: &str,
) -> Result<LogicalQubitId, ScheduleLoweringError> {
    alloc
        .get(module)
        .and_then(|qubits| qubits.first().copied())
        .ok_or_else(|| {
            ScheduleLoweringError::StrandAllocationError(format!(
                "module {module} declares no logical qubit"
            ))
        })
}

/// Refuse a false caller-set flag. Return the certificate's own receipt hash.
pub fn attest_witness(cert: &DualWitnessCertificate) -> Result<Hash, ScheduleLoweringError> {
    if !cert.divergence_free {
        return Err(ScheduleLoweringError::DualWitnessRefusal {
            name: cert.name.clone(),
            reason: "divergence_free is false".into(),
        });
    }
    if !cert.linf_bounded {
        return Err(ScheduleLoweringError::DualWitnessRefusal {
            name: cert.name.clone(),
            reason: "linf_bounded is false".into(),
        });
    }
    if !cert.pairing_saturated {
        return Err(ScheduleLoweringError::DualWitnessRefusal {
            name: cert.name.clone(),
            reason: "pairing_saturated is false".into(),
        });
    }
    Ok(cert.receipt_hash())
}

fn attest_witnesses(
    witnesses: &[DualWitnessCertificate],
) -> Result<HashMap<String, Hash>, ScheduleLoweringError> {
    if witnesses.is_empty() {
        return Err(ScheduleLoweringError::MissingWitnessAttestation);
    }
    let mut map = HashMap::new();
    for cert in witnesses {
        let hash = attest_witness(cert)?;
        map.insert(cert.name.clone(), hash);
    }
    Ok(map)
}

fn index_diagram(
    owners: &mut HashMap<String, String>,
    qualified: &str,
) -> Result<(), ScheduleLoweringError> {
    let Some((module, diagram)) = qualified.split_once("::") else {
        return Ok(());
    };
    if diagram.is_empty() || module.is_empty() {
        return Ok(());
    }
    if let Some(previous) = owners.insert(diagram.to_string(), module.to_string()) {
        if previous != module {
            return Err(ScheduleLoweringError::StrandAllocationError(format!(
                "diagram {diagram} is declared by both {previous} and {module}"
            )));
        }
    }
    Ok(())
}

struct BundleIndex {
    modules: Vec<String>,
    module_qubit_alloc: HashMap<String, Vec<LogicalQubitId>>,
    diagram_owner: HashMap<String, String>,
    next_logical_qubit: usize,
}

impl BundleIndex {
    fn from_bundle(bundle: &PtirBytecodeBundle) -> Result<Self, ScheduleLoweringError> {
        let mut index = Self {
            modules: Vec::new(),
            module_qubit_alloc: HashMap::new(),
            diagram_owner: HashMap::new(),
            next_logical_qubit: 0,
        };
        let mut current_module = "Global".to_string();
        for instr in &bundle.instructions {
            index.index_instruction(bundle, instr, &mut current_module)?;
        }
        Ok(index)
    }

    fn index_instruction(
        &mut self,
        bundle: &PtirBytecodeBundle,
        instr: &PtirInstruction,
        current_module: &mut String,
    ) -> Result<(), ScheduleLoweringError> {
        match instr.opcode {
            PtirOpcode::ModuleBoundary => {
                if let Some(&name_idx) = instr.operands.first() {
                    let name = table_string(bundle, name_idx)?.to_string();
                    if !self.modules.contains(&name) {
                        self.modules.push(name.clone());
                    }
                    *current_module = name;
                }
            }
            PtirOpcode::Object => {
                let qubit = self.next_logical_qubit;
                self.next_logical_qubit += 1;
                self.module_qubit_alloc
                    .entry(current_module.clone())
                    .or_default()
                    .push(qubit);
            }
            PtirOpcode::DiagramBegin => {
                if let Some(&name_idx) = instr.operands.first() {
                    index_diagram(&mut self.diagram_owner, table_string(bundle, name_idx)?)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
}

fn parity_from_metadata(metadata: u32) -> Parity {
    if metadata == 1 {
        Parity::Odd
    } else {
        Parity::Even
    }
}

fn signed_quarter_turn_phase(is_negative: bool) -> f64 {
    if is_negative {
        -std::f64::consts::FRAC_PI_4
    } else {
        std::f64::consts::FRAC_PI_4
    }
}

fn min_eligible_layer_for_op(
    strand_last_layer: &HashMap<PhysicalStrandId, usize>,
    strand_a: PhysicalStrandId,
    strand_b: PhysicalStrandId,
) -> usize {
    let previous_a = strand_last_layer.get(&strand_a).copied();
    let previous_b = strand_last_layer.get(&strand_b).copied();
    match (previous_a, previous_b) {
        (Some(left), Some(right)) => left.max(right) + 1,
        (Some(left), None) => left + 1,
        (None, Some(right)) => right + 1,
        (None, None) => 0,
    }
}

fn place_op_in_layers(
    layers: &mut Vec<BraidScheduleLayer>,
    strand_last_layer: &mut HashMap<PhysicalStrandId, usize>,
    op: PhysicalBraidOp,
) {
    let (strand_a, strand_b) = (op.strand_a, op.strand_b);
    let mut target_layer = min_eligible_layer_for_op(strand_last_layer, strand_a, strand_b);
    loop {
        if target_layer >= layers.len() {
            layers.push(BraidScheduleLayer::new(target_layer));
        }
        if layers[target_layer].can_accommodate(&op) {
            layers[target_layer].add_op(op);
            strand_last_layer.insert(strand_a, target_layer);
            strand_last_layer.insert(strand_b, target_layer);
            break;
        }
        target_layer += 1;
    }
}

fn pack_ops_into_layers(raw_ops: Vec<PhysicalBraidOp>) -> Vec<BraidScheduleLayer> {
    let mut strand_last_layer: HashMap<PhysicalStrandId, usize> = HashMap::new();
    let mut layers: Vec<BraidScheduleLayer> = Vec::new();
    for op in raw_ops {
        place_op_in_layers(&mut layers, &mut strand_last_layer, op);
    }
    layers
}

fn compute_schedule_digest(
    next_logical_qubit: usize,
    total_physical_strands: usize,
    layers: &[BraidScheduleLayer],
    total_operations_count: usize,
    witnesses: &[DualWitnessCertificate],
) -> Hash {
    let mut digest_hasher = blake3::Hasher::new();
    digest_hasher.update(b"PHYSICAL_BRAID_SCHEDULE_V1:");
    digest_hasher.update(&(next_logical_qubit as u64).to_le_bytes());
    digest_hasher.update(&(total_physical_strands as u64).to_le_bytes());
    digest_hasher.update(&(layers.len() as u64).to_le_bytes());
    digest_hasher.update(&(total_operations_count as u64).to_le_bytes());
    for layer in layers {
        digest_hasher.update(&(layer.layer_index as u64).to_le_bytes());
        for op in &layer.operations {
            digest_hasher.update(&(op.strand_a as u64).to_le_bytes());
            digest_hasher.update(&(op.strand_b as u64).to_le_bytes());
            digest_hasher.update(&[u8::from(op.is_inverse)]);
            if let Some(witness_hash) = op.dual_witness_hash {
                digest_hasher.update(witness_hash.as_bytes());
            }
        }
    }
    for cert in witnesses {
        digest_hasher.update(cert.receipt_hash().as_bytes());
    }
    digest_hasher.finalize()
}

/// Lowerer from PTIR bytecode to a strand schedule.
pub struct PtirToBraidScheduleLowerer {
    pub strands_per_qubit: usize,
    pub base_exchange_duration_ns: f64,
    pub inter_module_routing_overhead_ns: f64,
}

impl Default for PtirToBraidScheduleLowerer {
    fn default() -> Self {
        Self::new(4, 10.0)
    }
}

impl PtirToBraidScheduleLowerer {
    pub fn new(strands_per_qubit: usize, base_exchange_duration_ns: f64) -> Self {
        Self {
            strands_per_qubit,
            base_exchange_duration_ns,
            inter_module_routing_overhead_ns: base_exchange_duration_ns * 1.5,
        }
    }

    fn qubit_pair(
        &self,
        logical: LogicalQubitId,
        left: usize,
        right: usize,
    ) -> Result<(PhysicalStrandId, PhysicalStrandId), ScheduleLoweringError> {
        let width = self.strands_per_qubit;
        if width < 2 {
            return Err(ScheduleLoweringError::StrandAllocationError(
                "strands per qubit must be at least 2".into(),
            ));
        }
        let base = logical.checked_mul(width).ok_or_else(|| {
            ScheduleLoweringError::StrandAllocationError("strand index overflow".into())
        })?;
        let a = base + (left % width);
        let b = base + (right % width);
        if a == b {
            return Err(ScheduleLoweringError::StrandAllocationError(
                "braid endpoints are the same strand".into(),
            ));
        }
        Ok((a.min(b), a.max(b)))
    }

    fn lower_morphism_op(
        &self,
        instr: &PtirInstruction,
        current_module: &str,
        index: &BundleIndex,
        witness_hashes: &HashMap<String, Hash>,
        op_counter: &mut usize,
        raw_ops: &mut Vec<PhysicalBraidOp>,
    ) -> Result<(), ScheduleLoweringError> {
        let qubit = allocated_qubit(&index.module_qubit_alloc, current_module)?;
        let (strand_a, strand_b) = self.qubit_pair(qubit, 0, 1)?;
        let parity = parity_from_metadata(instr.metadata);
        let phase = signed_quarter_turn_phase(parity == Parity::Odd);
        raw_ops.push(PhysicalBraidOp {
            op_id: *op_counter,
            originating_module: current_module.to_string(),
            logical_qubit: qubit,
            strand_a,
            strand_b,
            is_inverse: false,
            duration_ns: self.base_exchange_duration_ns,
            phase,
            parity,
            dual_witness_hash: witness_hashes.get(current_module).copied(),
        });
        *op_counter += 1;
        Ok(())
    }

    fn lower_swap_op(
        &self,
        instr: &PtirInstruction,
        current_module: &str,
        index: &BundleIndex,
        op_counter: &mut usize,
        raw_ops: &mut Vec<PhysicalBraidOp>,
    ) -> Result<(), ScheduleLoweringError> {
        let qubit = allocated_qubit(&index.module_qubit_alloc, current_module)?;
        let (strand_a, strand_b) = self.qubit_pair(qubit, 1, 2)?;
        let parity = parity_from_metadata(instr.metadata);
        raw_ops.push(PhysicalBraidOp {
            op_id: *op_counter,
            originating_module: current_module.to_string(),
            logical_qubit: qubit,
            strand_a,
            strand_b,
            is_inverse: true,
            duration_ns: self.base_exchange_duration_ns,
            phase: std::f64::consts::FRAC_PI_2,
            parity,
            dual_witness_hash: None,
        });
        *op_counter += 1;
        Ok(())
    }

    fn lower_multi_braid_operands(
        &self,
        operands: &[u32],
        qubit: LogicalQubitId,
        parity: Parity,
        current_module: &str,
        op_counter: &mut usize,
        raw_ops: &mut Vec<PhysicalBraidOp>,
    ) -> Result<(), ScheduleLoweringError> {
        let mut idx = 3;
        while idx + 1 < operands.len() {
            let rel_strand = operands[idx] as usize;
            let is_inv = operands[idx + 1] == 1;
            let (strand_a, strand_b) = self.qubit_pair(qubit, rel_strand, rel_strand + 1)?;
            raw_ops.push(PhysicalBraidOp {
                op_id: *op_counter,
                originating_module: current_module.to_string(),
                logical_qubit: qubit,
                strand_a,
                strand_b,
                is_inverse: is_inv,
                duration_ns: self.base_exchange_duration_ns,
                phase: signed_quarter_turn_phase(is_inv),
                parity,
                dual_witness_hash: None,
            });
            *op_counter += 1;
            idx += 2;
        }
        Ok(())
    }

    fn lower_topological_braid_op(
        &self,
        instr: &PtirInstruction,
        current_module: &str,
        index: &BundleIndex,
        op_counter: &mut usize,
        raw_ops: &mut Vec<PhysicalBraidOp>,
    ) -> Result<(), ScheduleLoweringError> {
        let qubit = allocated_qubit(&index.module_qubit_alloc, current_module)?;
        let parity = parity_from_metadata(instr.metadata);
        if instr.operands.len() >= 5 {
            self.lower_multi_braid_operands(
                &instr.operands,
                qubit,
                parity,
                current_module,
                op_counter,
                raw_ops,
            )
        } else {
            let (strand_a, strand_b) = self.qubit_pair(qubit, 0, 1)?;
            raw_ops.push(PhysicalBraidOp {
                op_id: *op_counter,
                originating_module: current_module.to_string(),
                logical_qubit: qubit,
                strand_a,
                strand_b,
                is_inverse: false,
                duration_ns: self.base_exchange_duration_ns,
                phase: std::f64::consts::FRAC_PI_4,
                parity,
                dual_witness_hash: None,
            });
            *op_counter += 1;
            Ok(())
        }
    }

    fn lower_diagram_connect_op(
        &self,
        bundle: &PtirBytecodeBundle,
        instr: &PtirInstruction,
        current_module: &str,
        index: &BundleIndex,
        witness_hashes: &HashMap<String, Hash>,
        op_counter: &mut usize,
        raw_ops: &mut Vec<PhysicalBraidOp>,
    ) -> Result<(), ScheduleLoweringError> {
        if instr.operands.len() < 2 {
            return Ok(());
        }
        let _from_port = table_string(bundle, instr.operands[0])?;
        let to_port = table_string(bundle, instr.operands[1])?;
        let diagram = to_port.split('.').next().unwrap_or(to_port);
        let Some(target_mod) = index.diagram_owner.get(diagram) else {
            return Ok(());
        };
        if target_mod == current_module {
            return Ok(());
        }
        let qubit_from = allocated_qubit(&index.module_qubit_alloc, current_module)?;
        let qubit_to = allocated_qubit(&index.module_qubit_alloc, target_mod)?;
        let strand_from = qubit_from * self.strands_per_qubit + (self.strands_per_qubit - 1);
        let strand_to = qubit_to * self.strands_per_qubit;
        if strand_from != strand_to {
            raw_ops.push(PhysicalBraidOp {
                op_id: *op_counter,
                originating_module: format!("{current_module}->{target_mod}"),
                logical_qubit: qubit_from,
                strand_a: strand_from.min(strand_to),
                strand_b: strand_from.max(strand_to),
                is_inverse: false,
                duration_ns: self.inter_module_routing_overhead_ns,
                phase: std::f64::consts::FRAC_PI_2,
                parity: Parity::Even,
                dual_witness_hash: witness_hashes.get(target_mod).copied(),
            });
            *op_counter += 1;
        }
        Ok(())
    }

    fn lower_diagram_recurse_op(
        &self,
        instr: &PtirInstruction,
        current_module: &str,
        index: &BundleIndex,
        op_counter: &mut usize,
        raw_ops: &mut Vec<PhysicalBraidOp>,
    ) -> Result<(), ScheduleLoweringError> {
        let qubit = allocated_qubit(&index.module_qubit_alloc, current_module)?;
        let cycle_order = instr.operands.get(1).copied().unwrap_or(1) as usize;
        for round in 0..cycle_order.min(self.strands_per_qubit) {
            let (strand_a, strand_b) = self.qubit_pair(qubit, round, round + 1)?;
            let is_inv = round % 2 == 1;
            raw_ops.push(PhysicalBraidOp {
                op_id: *op_counter,
                originating_module: current_module.to_string(),
                logical_qubit: qubit,
                strand_a,
                strand_b,
                is_inverse: is_inv,
                duration_ns: self.base_exchange_duration_ns,
                phase: signed_quarter_turn_phase(is_inv),
                parity: Parity::Even,
                dual_witness_hash: None,
            });
            *op_counter += 1;
        }
        Ok(())
    }

    fn lower_instruction(
        &self,
        bundle: &PtirBytecodeBundle,
        instr: &PtirInstruction,
        current_module: &mut String,
        index: &BundleIndex,
        witness_hashes: &HashMap<String, Hash>,
        op_counter: &mut usize,
        raw_ops: &mut Vec<PhysicalBraidOp>,
    ) -> Result<(), ScheduleLoweringError> {
        match instr.opcode {
            PtirOpcode::ModuleBoundary => {
                if let Some(&name_idx) = instr.operands.first() {
                    *current_module = table_string(bundle, name_idx)?.to_string();
                }
                Ok(())
            }
            PtirOpcode::Morphism => self.lower_morphism_op(
                instr,
                current_module,
                index,
                witness_hashes,
                op_counter,
                raw_ops,
            ),
            PtirOpcode::Swap => {
                self.lower_swap_op(instr, current_module, index, op_counter, raw_ops)
            }
            PtirOpcode::TopologicalBraid => {
                self.lower_topological_braid_op(instr, current_module, index, op_counter, raw_ops)
            }
            PtirOpcode::DiagramConnect => self.lower_diagram_connect_op(
                bundle,
                instr,
                current_module,
                index,
                witness_hashes,
                op_counter,
                raw_ops,
            ),
            PtirOpcode::DiagramRecurse => {
                self.lower_diagram_recurse_op(instr, current_module, index, op_counter, raw_ops)
            }
            _ => Ok(()),
        }
    }

    fn collect_raw_ops(
        &self,
        bundle: &PtirBytecodeBundle,
        index: &BundleIndex,
        witness_hashes: &HashMap<String, Hash>,
    ) -> Result<Vec<PhysicalBraidOp>, ScheduleLoweringError> {
        let mut raw_ops = Vec::new();
        let mut op_counter = 0usize;
        let mut current_module = index
            .modules
            .first()
            .cloned()
            .unwrap_or_else(|| "Global".to_string());

        for instr in &bundle.instructions {
            self.lower_instruction(
                bundle,
                instr,
                &mut current_module,
                index,
                witness_hashes,
                &mut op_counter,
                &mut raw_ops,
            )?;
        }
        Ok(raw_ops)
    }

    fn validate_bundle_and_strands(
        &self,
        bundle: &PtirBytecodeBundle,
    ) -> Result<(), ScheduleLoweringError> {
        if self.strands_per_qubit < 2 {
            return Err(ScheduleLoweringError::StrandAllocationError(
                "strands per qubit must be at least 2".into(),
            ));
        }
        bundle
            .verify_integrity()
            .map_err(ScheduleLoweringError::IntegrityError)?;
        if bundle.instructions.is_empty() {
            return Err(ScheduleLoweringError::EmptyBytecodeError);
        }
        Ok(())
    }

    fn allocate_physical_strands(
        &self,
        next_logical_qubit: usize,
    ) -> Result<usize, ScheduleLoweringError> {
        if next_logical_qubit == 0 {
            return Err(ScheduleLoweringError::StrandAllocationError(
                "bytecode declares no logical qubit".into(),
            ));
        }
        next_logical_qubit
            .checked_mul(self.strands_per_qubit)
            .ok_or_else(|| {
                ScheduleLoweringError::StrandAllocationError("strand index overflow".into())
            })
    }

    /// Lower one bundle. `witnesses` are attestations, one record per supplied certificate.
    pub fn lower_bundle(
        &self,
        bundle: &PtirBytecodeBundle,
        witnesses: &[DualWitnessCertificate],
    ) -> Result<PhysicalQubitBraidSchedule, ScheduleLoweringError> {
        self.validate_bundle_and_strands(bundle)?;
        let witness_hashes = attest_witnesses(witnesses)?;
        let index = BundleIndex::from_bundle(bundle)?;
        let total_physical_strands = self.allocate_physical_strands(index.next_logical_qubit)?;
        let raw_ops = self.collect_raw_ops(bundle, &index, &witness_hashes)?;
        let layers = pack_ops_into_layers(raw_ops);

        let total_duration_ns: f64 = layers.iter().map(|layer| layer.duration_ns).sum();
        let total_operations_count: usize =
            layers.iter().map(|layer| layer.operations.len()).sum();
        let schedule_digest = compute_schedule_digest(
            index.next_logical_qubit,
            total_physical_strands,
            &layers,
            total_operations_count,
            witnesses,
        );
        let digest_hex = schedule_digest.to_hex();
        let schedule = PhysicalQubitBraidSchedule {
            schedule_id: format!("Sched_{}", &digest_hex[..12]),
            modules: index.modules,
            logical_qubits: index.next_logical_qubit,
            total_physical_strands,
            layers,
            total_duration_ns,
            total_operations_count,
            witness_attestations: witnesses.to_vec(),
            schedule_digest,
        };
        schedule.verify_internal_consistency()?;
        Ok(schedule)
    }
}

// Origin: omega_engine/crates_rs/auto_p/src/compiler/braid_schedule.rs
// Claim: urn:omega:crates_rs:auto-p:braid-schedule:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::ptir_bytecode::PtirInstruction;

    fn make_valid_witness(name: &str) -> DualWitnessCertificate {
        DualWitnessCertificate {
            name: name.to_string(),
            divergence_free: true,
            linf_bounded: true,
            pairing_saturated: true,
        }
    }

    fn sample_bundle() -> PtirBytecodeBundle {
        PtirBytecodeBundle::new(
            0,
            vec![
                "ModuleAlpha".into(),
                "ModuleBeta".into(),
                "ObjA".into(),
                "ObjB".into(),
                "ModuleAlpha::DiagA".into(),
                "ModuleBeta::DiagB".into(),
                "DiagB.in".into(),
            ],
            vec![blake3::hash(b"CERT_1")],
            vec![
                PtirInstruction::new(PtirOpcode::ModuleBoundary, 0, vec![0]),
                PtirInstruction::new(PtirOpcode::Object, 0, vec![2, 0]),
                PtirInstruction::new(PtirOpcode::DiagramBegin, 0, vec![4]),
                PtirInstruction::new(PtirOpcode::Morphism, 0, vec![2, 2, 2, 0]),
                PtirInstruction::new(PtirOpcode::ModuleBoundary, 1, vec![1]),
                PtirInstruction::new(PtirOpcode::Object, 0, vec![3, 0]),
                PtirInstruction::new(PtirOpcode::DiagramBegin, 0, vec![5]),
                PtirInstruction::new(PtirOpcode::ModuleBoundary, 0, vec![0]),
                PtirInstruction::new(PtirOpcode::DiagramConnect, 0, vec![6, 6]),
                PtirInstruction::new(PtirOpcode::Halt, 0, vec![]),
            ],
            blake3::hash(b"ROOT"),
            blake3::hash(b"BETTI"),
        )
    }

    #[test]
    fn test_witness_attestation_accepts_all_true_flags() {
        let cert = make_valid_witness("kernel_witness_alpha");
        let hash = attest_witness(&cert).expect("all-true flags attest");
        assert_eq!(hash, cert.receipt_hash());
    }

    #[test]
    fn test_witness_attestation_refuses_a_false_flag() {
        for (name, cert) in [
            (
                "fail_div",
                DualWitnessCertificate {
                    name: "fail_div".to_string(),
                    divergence_free: false,
                    linf_bounded: true,
                    pairing_saturated: true,
                },
            ),
            (
                "fail_linf",
                DualWitnessCertificate {
                    name: "fail_linf".to_string(),
                    divergence_free: true,
                    linf_bounded: false,
                    pairing_saturated: true,
                },
            ),
            (
                "fail_pairing",
                DualWitnessCertificate {
                    name: "fail_pairing".to_string(),
                    divergence_free: true,
                    linf_bounded: true,
                    pairing_saturated: false,
                },
            ),
        ] {
            let err = attest_witness(&cert).expect_err("false flag");
            match err {
                ScheduleLoweringError::DualWitnessRefusal { name: got, reason } => {
                    assert_eq!(got, name);
                    assert!(reason.contains(&name[5..]));
                }
                other => panic!("unexpected {other:?}"),
            }
        }
    }

    #[test]
    fn test_cross_module_braid_schedule_lowering() {
        let bundle = sample_bundle();
        let witnesses = vec![
            make_valid_witness("ModuleAlpha"),
            make_valid_witness("ModuleBeta"),
        ];
        let schedule = PtirToBraidScheduleLowerer::default()
            .lower_bundle(&bundle, &witnesses)
            .expect("schedule lowering failed");
        assert_eq!(schedule.modules.len(), 2);
        assert_eq!(schedule.logical_qubits, 2);
        assert_eq!(schedule.total_physical_strands, 8);
        assert!(!schedule.layers.is_empty());
        assert!(schedule.total_duration_ns > 0.0);
        assert_eq!(schedule.witness_attestations.len(), 2);
        assert!(schedule.layers.iter().flat_map(|layer| &layer.operations).any(|op| {
            op.originating_module == "ModuleAlpha->ModuleBeta"
        }));
        schedule
            .verify_internal_consistency()
            .expect("schedule consistency failed");
    }

    #[test]
    fn test_missing_witness_and_bad_string_index_are_refused() {
        let bundle = sample_bundle();
        let missing = PtirToBraidScheduleLowerer::default()
            .lower_bundle(&bundle, &[])
            .expect_err("empty attestation");
        assert_eq!(missing, ScheduleLoweringError::MissingWitnessAttestation);

        let bad = PtirBytecodeBundle::new(
            0,
            vec!["only".into()],
            vec![],
            vec![PtirInstruction::new(PtirOpcode::ModuleBoundary, 0, vec![4])],
            blake3::hash(b"ROOT"),
            blake3::hash(b"BETTI"),
        );
        let err = PtirToBraidScheduleLowerer::default()
            .lower_bundle(&bad, &[make_valid_witness("only")])
            .expect_err("bad index");
        assert!(matches!(
            err,
            ScheduleLoweringError::IntegrityError(
                PtirBytecodeError::StringTableIndexOutOfBounds(4, 1)
            )
        ));
    }

    #[test]
    fn test_fewer_than_two_strands_is_refused() {
        let err = PtirToBraidScheduleLowerer::new(0, 10.0)
            .lower_bundle(&sample_bundle(), &[make_valid_witness("ModuleAlpha")])
            .expect_err("zero strands");
        assert!(matches!(err, ScheduleLoweringError::StrandAllocationError(_)));
    }

    #[test]
    fn test_braid_schedule_conflict_resolution_and_layer_packing() {
        let op1 = PhysicalBraidOp {
            op_id: 1,
            originating_module: "Mod1".into(),
            logical_qubit: 0,
            strand_a: 0,
            strand_b: 1,
            is_inverse: false,
            duration_ns: 10.0,
            phase: 0.785,
            parity: Parity::Even,
            dual_witness_hash: None,
        };
        let op2 = PhysicalBraidOp {
            op_id: 2,
            originating_module: "Mod1".into(),
            logical_qubit: 0,
            strand_a: 2,
            strand_b: 3,
            is_inverse: false,
            duration_ns: 10.0,
            phase: 0.785,
            parity: Parity::Even,
            dual_witness_hash: None,
        };
        let op3 = PhysicalBraidOp {
            op_id: 3,
            originating_module: "Mod1".into(),
            logical_qubit: 0,
            strand_a: 1,
            strand_b: 2,
            is_inverse: true,
            duration_ns: 10.0,
            phase: -0.785,
            parity: Parity::Odd,
            dual_witness_hash: None,
        };
        assert!(!op1.conflicts_with(&op2), "disjoint strands must not conflict");
        assert!(op1.conflicts_with(&op3), "overlapping strand 1 must conflict");
        let mut layer = BraidScheduleLayer::new(0);
        assert!(layer.can_accommodate(&op1));
        layer.add_op(op1);
        assert!(layer.can_accommodate(&op2), "layer must accommodate parallel op2");
        layer.add_op(op2);
        assert!(!layer.can_accommodate(&op3), "layer must refuse conflicting op3");
    }
}
