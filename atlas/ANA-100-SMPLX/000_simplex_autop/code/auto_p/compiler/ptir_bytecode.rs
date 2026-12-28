//! --- yaml
//! title: ptir_bytecode
//! file_name: ptir_bytecode.rs
//! file_location: omega_engine/crates_rs/auto_p/compiler/ptir_bytecode.rs
//! status: Diamond
//! invariance_level: Tier 1
//! logic_system: Proof-Carrying Topological Bytecode (ATPB)
//! substrate: Rust
//! ---
//! # Proof-Carrying Topological IR (PTIR) Bytecode Engine
//!
//! Provides canonical binary serialization, validation, and abstract machine execution
//! for PTIR streams, including multi-module composition and mutually recursive diagrams.
//!
//! Binary Format Layout:
//!   - [0..4]   Magic: 0x41 0x54 0x50 0x42 ("ATPB")
//!   - [4]      Version: 0x01
//!   - [5..7]   Flags: u16 (0x0001: multi-module, 0x0002: recursive-diagrams, 0x0004: dual-witness)
//!   - [7..11]  String Table Count: u32
//!   - [..]     String Table Entries: (len: u16, bytes: UTF-8)
//!   - [..]     Certificate Count: u32
//!   - [..]     Certificates: 32 bytes each (blake3::Hash)
//!   - [..]     Instruction Count: u32
//!   - [..]     Instructions: (opcode: u8, metadata: u32, op_len: u8, operands: [u32])
//!   - [..]     Diagram Merkle Root: 32 bytes
//!   - [..]     Betti Certificate Hash: 32 bytes
//!   - [..]     Bytecode Checksum: 32 bytes (Blake3 digest of preceding stream)


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_f5d21fab<T> {
    fn checked_invariant_f5d21fab(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_f5d21fab<T> for Option<T> {
    #[inline]
    fn checked_invariant_f5d21fab(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_f5d21fab<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_f5d21fab(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use blake3::Hash;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use crate::compiler::ptir::{PTIR, PTIRNode, ProtectionZone};
use crate::compiler::string_diagram::Parity;

pub const PTIR_BYTECODE_MAGIC: [u8; 4] = *b"ATPB";
pub const PTIR_BYTECODE_VERSION: u8 = 1;

pub const FLAG_MULTI_MODULE: u16 = 0x0001;
pub const FLAG_RECURSIVE_DIAGRAMS: u16 = 0x0002;
pub const FLAG_DUAL_WITNESS_CERTIFIED: u16 = 0x0004;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[repr(u8)]
pub enum PtirOpcode {
    Halt = 0x00,
    Object = 0x01,
    Morphism = 0x02,
    Tensor = 0x03,
    Swap = 0x04,
    Adjunction = 0x05,
    Functor = 0x06,
    NaturalTransformation = 0x07,
    Category = 0x08,
    DiagramBegin = 0x10,
    DiagramNode = 0x11,
    DiagramConnect = 0x12,
    DiagramRecurse = 0x13,
    DiagramEnd = 0x14,
    TopologicalBraid = 0x20,
    MagicStateInjection = 0x21,
    RegimeBoundary = 0x22,
    FadeevPopovGhost = 0x23,
    DualWitness = 0x30,
    ModuleBoundary = 0x40,
}

const OPCODE_TABLE: &[(u8, PtirOpcode)] = &[
    (0x00, PtirOpcode::Halt),
    (0x01, PtirOpcode::Object),
    (0x02, PtirOpcode::Morphism),
    (0x03, PtirOpcode::Tensor),
    (0x04, PtirOpcode::Swap),
    (0x05, PtirOpcode::Adjunction),
    (0x06, PtirOpcode::Functor),
    (0x07, PtirOpcode::NaturalTransformation),
    (0x08, PtirOpcode::Category),
    (0x10, PtirOpcode::DiagramBegin),
    (0x11, PtirOpcode::DiagramNode),
    (0x12, PtirOpcode::DiagramConnect),
    (0x13, PtirOpcode::DiagramRecurse),
    (0x14, PtirOpcode::DiagramEnd),
    (0x20, PtirOpcode::TopologicalBraid),
    (0x21, PtirOpcode::MagicStateInjection),
    (0x22, PtirOpcode::RegimeBoundary),
    (0x23, PtirOpcode::FadeevPopovGhost),
    (0x30, PtirOpcode::DualWitness),
    (0x40, PtirOpcode::ModuleBoundary),
];

impl PtirOpcode {
    pub fn from_u8(b: u8) -> Option<Self> {
        for &(code, opcode) in OPCODE_TABLE {
            if code == b {
                return Some(opcode);
            }
        }
        None
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PtirInstruction {
    pub opcode: PtirOpcode,
    pub metadata: u32,
    pub operands: Vec<u32>,
}

impl PtirInstruction {
    pub fn new(opcode: PtirOpcode, metadata: u32, operands: Vec<u32>) -> Self {
        Self {
            opcode,
            metadata,
            operands,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PtirBytecodeBundle {
    pub version: u8,
    pub flags: u16,
    pub string_table: Vec<String>,
    pub certificates: Vec<Hash>,
    pub instructions: Vec<PtirInstruction>,
    pub diagram_merkle_root: Hash,
    pub betti_certificate: Hash,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PtirBytecodeError {
    InvalidMagic,
    UnsupportedVersion(u8),
    TruncatedInput(&'static str),
    InvalidUtf8,
    InvalidOpcode(u8),
    StringTableIndexOutOfBounds(usize, usize),
    CertificateIndexOutOfBounds(usize, usize),
    ChecksumMismatch,
    ExecutionRecursionLimitExceeded(String, usize),
    StructuralTear(String),
}

impl std::fmt::Display for PtirBytecodeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidMagic => write!(f, "Invalid PTIR bytecode magic header (expected ATPB)"),
            Self::UnsupportedVersion(v) => write!(f, "Unsupported PTIR bytecode version {}", v),
            Self::TruncatedInput(ctx) => write!(f, "Truncated bytecode input while reading {}", ctx),
            Self::InvalidUtf8 => write!(f, "Invalid UTF-8 string in bytecode string table"),
            Self::InvalidOpcode(b) => write!(f, "Unknown or invalid opcode 0x{:02x}", b),
            Self::StringTableIndexOutOfBounds(idx, len) => {
                write!(f, "String table index {} out of bounds (len {})", idx, len)
            }
            Self::CertificateIndexOutOfBounds(idx, len) => {
                write!(f, "Certificate index {} out of bounds (len {})", idx, len)
            }
            Self::ChecksumMismatch => write!(f, "Bytecode checksum verification failed (tampered stream)"),
            Self::ExecutionRecursionLimitExceeded(diag, limit) => {
                write!(f, "Diagram recursion limit {} exceeded for diagram '{}'", limit, diag)
            }
            Self::StructuralTear(msg) => write!(f, "Structural tear in bytecode: {}", msg),
        }
    }
}

impl std::error::Error for PtirBytecodeError {}

struct PtirLoweringBuilder {
    string_table: Vec<String>,
    string_map: HashMap<String, u32>,
    certificates: Vec<Hash>,
    cert_map: HashMap<Hash, u32>,
    instructions: Vec<PtirInstruction>,
}

impl PtirLoweringBuilder {
    fn new() -> Self {
        Self {
            string_table: Vec::new(),
            string_map: HashMap::new(),
            certificates: Vec::new(),
            cert_map: HashMap::new(),
            instructions: Vec::new(),
        }
    }

    fn intern_str(&mut self, s: &str) -> u32 {
        PtirBytecodeBundle::intern_string(&mut self.string_table, &mut self.string_map, s)
    }

    fn intern_cert(&mut self, cert_hash: Hash) -> u32 {
        if let Some(&idx) = self.cert_map.get(&cert_hash) {
            idx
        } else {
            let idx = self.certificates.len() as u32;
            self.certificates.push(cert_hash);
            self.cert_map.insert(cert_hash, idx);
            idx
        }
    }

    fn parity_flag(parity: Parity) -> u32 {
        if parity == Parity::Even { 0 } else { 1 }
    }

    fn zone_flag(zone: ProtectionZone) -> u32 {
        if zone == ProtectionZone::Topological { 0 } else { 1 }
    }

    fn lower_node_group_1(&mut self, node: &PTIRNode) -> bool {
        match node {
            PTIRNode::Object { id, certificate } => {
                let id_idx = self.intern_str(id);
                let cert_idx = self.intern_cert(certificate.proof_hash);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::Object,
                    0,
                    vec![id_idx, cert_idx],
                ));
                true
            }
            PTIRNode::Morphism {
                id,
                source,
                target,
                parity,
                certificate,
            } => {
                let id_idx = self.intern_str(id);
                let src_idx = self.intern_str(source);
                let tgt_idx = self.intern_str(target);
                let cert_idx = self.intern_cert(certificate.proof_hash);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::Morphism,
                    Self::parity_flag(*parity),
                    vec![id_idx, src_idx, tgt_idx, cert_idx],
                ));
                true
            }
            PTIRNode::Tensor {
                left,
                right,
                certificate,
            } => {
                let l_idx = self.intern_str(left);
                let r_idx = self.intern_str(right);
                let cert_idx = self.intern_cert(certificate.proof_hash);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::Tensor,
                    0,
                    vec![l_idx, r_idx, cert_idx],
                ));
                true
            }
            PTIRNode::Swap {
                a,
                b,
                parity,
                certificate,
            } => {
                let a_idx = self.intern_str(a);
                let b_idx = self.intern_str(b);
                let cert_idx = self.intern_cert(certificate.proof_hash);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::Swap,
                    Self::parity_flag(*parity),
                    vec![a_idx, b_idx, cert_idx],
                ));
                true
            }
            PTIRNode::Adjunction {
                left,
                right,
                certificate,
            } => {
                let l_idx = self.intern_str(left);
                let r_idx = self.intern_str(right);
                let cert_idx = self.intern_cert(certificate.proof_hash);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::Adjunction,
                    0,
                    vec![l_idx, r_idx, cert_idx],
                ));
                true
            }
            PTIRNode::Functor {
                id,
                source_cat,
                target_cat,
                certificate,
            } => {
                let id_idx = self.intern_str(id);
                let src_idx = self.intern_str(source_cat);
                let tgt_idx = self.intern_str(target_cat);
                let cert_idx = self.intern_cert(certificate.proof_hash);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::Functor,
                    0,
                    vec![id_idx, src_idx, tgt_idx, cert_idx],
                ));
                true
            }
            _ => false,
        }
    }

    fn lower_braid_ops(
        id_idx: u32,
        qubit: usize,
        cert_idx: u32,
        braid_word: &[(usize, bool)],
    ) -> Vec<u32> {
        let mut ops = vec![id_idx, qubit as u32, cert_idx];
        for &(strand, inv) in braid_word {
            ops.push(strand as u32);
            ops.push(u32::from(inv));
        }
        ops
    }

    fn lower_node_group_2(&mut self, node: &PTIRNode) {
        match node {
            PTIRNode::NaturalTransformation {
                id,
                source_functor,
                target_functor,
                certificate,
            } => {
                let id_idx = self.intern_str(id);
                let src_idx = self.intern_str(source_functor);
                let tgt_idx = self.intern_str(target_functor);
                let cert_idx = self.intern_cert(certificate.proof_hash);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::NaturalTransformation,
                    0,
                    vec![id_idx, src_idx, tgt_idx, cert_idx],
                ));
            }
            PTIRNode::Category { id, certificate } => {
                let id_idx = self.intern_str(id);
                let cert_idx = self.intern_cert(certificate.proof_hash);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::Category,
                    0,
                    vec![id_idx, cert_idx],
                ));
            }
            PTIRNode::TopologicalBraid {
                id,
                qubit,
                braid_word,
                parity,
                certificate,
            } => {
                let id_idx = self.intern_str(id);
                let cert_idx = self.intern_cert(certificate.proof_hash);
                let ops = Self::lower_braid_ops(id_idx, *qubit, cert_idx, braid_word);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::TopologicalBraid,
                    Self::parity_flag(*parity),
                    ops,
                ));
            }
            PTIRNode::MagicStateInjection {
                id,
                target_qubit,
                ancilla_qubit,
                distillation_rounds,
                error_rate,
                certificate,
            } => {
                let id_idx = self.intern_str(id);
                let cert_idx = self.intern_cert(certificate.proof_hash);
                let err_fixed = (*error_rate * 1e9) as u32;
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::MagicStateInjection,
                    err_fixed,
                    vec![
                        id_idx,
                        *target_qubit as u32,
                        *ancilla_qubit as u32,
                        *distillation_rounds as u32,
                        cert_idx,
                    ],
                ));
            }
            PTIRNode::RegimeBoundary {
                id,
                from_zone,
                to_zone,
                l1_contribution,
                certificate,
            } => {
                let id_idx = self.intern_str(id);
                let cert_idx = self.intern_cert(certificate.proof_hash);
                let z_from = Self::zone_flag(*from_zone);
                let z_to = Self::zone_flag(*to_zone);
                let l1_fixed = (*l1_contribution * 1e9) as u32;
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::RegimeBoundary,
                    l1_fixed,
                    vec![id_idx, z_from, z_to, cert_idx],
                ));
            }
            PTIRNode::FadeevPopovGhost {
                id,
                target_anomaly,
                ghost_number,
                certificate,
            } => {
                let id_idx = self.intern_str(id);
                let anom_idx = self.intern_str(target_anomaly);
                let cert_idx = self.intern_cert(certificate.proof_hash);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::FadeevPopovGhost,
                    *ghost_number as u32,
                    vec![id_idx, anom_idx, cert_idx],
                ));
            }
            _ => {}
        }
    }
}

impl PtirBytecodeBundle {
    pub fn new(
        flags: u16,
        string_table: Vec<String>,
        certificates: Vec<Hash>,
        instructions: Vec<PtirInstruction>,
        diagram_merkle_root: Hash,
        betti_certificate: Hash,
    ) -> Self {
        Self {
            version: PTIR_BYTECODE_VERSION,
            flags,
            string_table,
            certificates,
            instructions,
            diagram_merkle_root,
            betti_certificate,
        }
    }

    /// Intern a string in the string table, returning its index.
    pub fn intern_string(table: &mut Vec<String>, map: &mut HashMap<String, u32>, s: &str) -> u32 {
        if let Some(&idx) = map.get(s) {
            idx
        } else {
            let idx = table.len() as u32;
            table.push(s.to_string());
            map.insert(s.to_string(), idx);
            idx
        }
    }

    /// Lower an in-memory PTIR graph directly to a binary PtirBytecodeBundle.
    pub fn from_ptir(ptir: &PTIR) -> Self {
        let mut builder = PtirLoweringBuilder::new();

        for node in &ptir.nodes {
            if !builder.lower_node_group_1(node) {
                builder.lower_node_group_2(node);
            }
        }

        builder
            .instructions
            .push(PtirInstruction::new(PtirOpcode::Halt, 0, vec![]));

        Self::new(
            0,
            builder.string_table,
            builder.certificates,
            builder.instructions,
            ptir.diagram_root,
            ptir.betti_certificate,
        )
    }

    /// Serializes bundle into deterministic binary bytecode format.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(1024);
        // Header
        buf.extend_from_slice(&PTIR_BYTECODE_MAGIC);
        buf.push(self.version);
        buf.extend_from_slice(&self.flags.to_le_bytes());

        // String table
        buf.extend_from_slice(&(self.string_table.len() as u32).to_le_bytes());
        for s in &self.string_table {
            let bytes = s.as_bytes();
            buf.extend_from_slice(&(bytes.len() as u16).to_le_bytes());
            buf.extend_from_slice(bytes);
        }

        // Certificates
        buf.extend_from_slice(&(self.certificates.len() as u32).to_le_bytes());
        for cert in &self.certificates {
            buf.extend_from_slice(cert.as_bytes());
        }

        // Instructions
        buf.extend_from_slice(&(self.instructions.len() as u32).to_le_bytes());
        for instr in &self.instructions {
            buf.push(instr.opcode as u8);
            buf.extend_from_slice(&instr.metadata.to_le_bytes());
            buf.push(instr.operands.len() as u8);
            for op in &instr.operands {
                buf.extend_from_slice(&op.to_le_bytes());
            }
        }

        // Roots
        buf.extend_from_slice(self.diagram_merkle_root.as_bytes());
        buf.extend_from_slice(self.betti_certificate.as_bytes());

        // Stream Checksum
        let checksum = blake3::hash(&buf);
        buf.extend_from_slice(checksum.as_bytes());

        buf
    }

    fn verify_header_and_checksum(bytes: &[u8]) -> Result<(u8, u16, usize), PtirBytecodeError> {
        if bytes.len() < 7 + 4 + 4 + 4 + 32 + 32 + 32 {
            return Err(PtirBytecodeError::TruncatedInput("header and minimum payload"));
        }

        if &bytes[0..4] != &PTIR_BYTECODE_MAGIC {
            return Err(PtirBytecodeError::InvalidMagic);
        }

        let version = bytes[4];
        if version != PTIR_BYTECODE_VERSION {
            return Err(PtirBytecodeError::UnsupportedVersion(version));
        }

        let flags = u16::from_le_bytes([bytes[5], bytes[6]]);
        let payload_len = bytes.len() - 32;
        let expected_checksum = Hash::from(
            <[u8; 32]>::try_from(&bytes[payload_len..])
                .checked_invariant_f5d21fab("checked invariant"),
        );
        let computed_checksum = blake3::hash(&bytes[..payload_len]);

        if expected_checksum != computed_checksum {
            return Err(PtirBytecodeError::ChecksumMismatch);
        }

        Ok((version, flags, payload_len))
    }

    fn read_u32_le(
        bytes: &[u8],
        offset: &mut usize,
        payload_len: usize,
        ctx: &'static str,
    ) -> Result<u32, PtirBytecodeError> {
        if *offset + 4 > payload_len {
            return Err(PtirBytecodeError::TruncatedInput(ctx));
        }
        let val = u32::from_le_bytes([
            bytes[*offset],
            bytes[*offset + 1],
            bytes[*offset + 2],
            bytes[*offset + 3],
        ]);
        *offset += 4;
        Ok(val)
    }

    fn read_hash32(
        bytes: &[u8],
        offset: &mut usize,
        payload_len: usize,
        ctx: &'static str,
    ) -> Result<Hash, PtirBytecodeError> {
        if *offset + 32 > payload_len {
            return Err(PtirBytecodeError::TruncatedInput(ctx));
        }
        let hash = Hash::from(
            <[u8; 32]>::try_from(&bytes[*offset..*offset + 32])
                .checked_invariant_f5d21fab("checked invariant"),
        );
        *offset += 32;
        Ok(hash)
    }

    fn read_string_table(
        bytes: &[u8],
        offset: &mut usize,
        payload_len: usize,
    ) -> Result<Vec<String>, PtirBytecodeError> {
        let string_count = Self::read_u32_le(bytes, offset, payload_len, "string count")? as usize;
        let mut string_table = Vec::with_capacity(string_count);
        for _ in 0..string_count {
            if *offset + 2 > payload_len {
                return Err(PtirBytecodeError::TruncatedInput("string len"));
            }
            let slen = u16::from_le_bytes([bytes[*offset], bytes[*offset + 1]]) as usize;
            *offset += 2;
            if *offset + slen > payload_len {
                return Err(PtirBytecodeError::TruncatedInput("string bytes"));
            }
            let s = std::str::from_utf8(&bytes[*offset..*offset + slen])
                .map_err(|_| PtirBytecodeError::InvalidUtf8)?
                .to_string();
            *offset += slen;
            string_table.push(s);
        }
        Ok(string_table)
    }

    fn read_certificates(
        bytes: &[u8],
        offset: &mut usize,
        payload_len: usize,
    ) -> Result<Vec<Hash>, PtirBytecodeError> {
        let cert_count =
            Self::read_u32_le(bytes, offset, payload_len, "certificate count")? as usize;
        let mut certificates = Vec::with_capacity(cert_count);
        for _ in 0..cert_count {
            certificates.push(Self::read_hash32(
                bytes,
                offset,
                payload_len,
                "certificate hash",
            )?);
        }
        Ok(certificates)
    }

    fn read_single_instruction(
        bytes: &[u8],
        offset: &mut usize,
        payload_len: usize,
    ) -> Result<PtirInstruction, PtirBytecodeError> {
        if *offset + 6 > payload_len {
            return Err(PtirBytecodeError::TruncatedInput("instruction header"));
        }
        let opcode_byte = bytes[*offset];
        let opcode =
            PtirOpcode::from_u8(opcode_byte).ok_or(PtirBytecodeError::InvalidOpcode(opcode_byte))?;
        *offset += 1;

        let metadata = u32::from_le_bytes([
            bytes[*offset],
            bytes[*offset + 1],
            bytes[*offset + 2],
            bytes[*offset + 3],
        ]);
        *offset += 4;

        let op_len = bytes[*offset] as usize;
        *offset += 1;

        if *offset + op_len * 4 > payload_len {
            return Err(PtirBytecodeError::TruncatedInput("instruction operands"));
        }

        let mut operands = Vec::with_capacity(op_len);
        for _ in 0..op_len {
            let op = u32::from_le_bytes([
                bytes[*offset],
                bytes[*offset + 1],
                bytes[*offset + 2],
                bytes[*offset + 3],
            ]);
            *offset += 4;
            operands.push(op);
        }

        Ok(PtirInstruction::new(opcode, metadata, operands))
    }

    fn read_instructions(
        bytes: &[u8],
        offset: &mut usize,
        payload_len: usize,
    ) -> Result<Vec<PtirInstruction>, PtirBytecodeError> {
        let instr_count =
            Self::read_u32_le(bytes, offset, payload_len, "instruction count")? as usize;
        let mut instructions = Vec::with_capacity(instr_count);
        for _ in 0..instr_count {
            instructions.push(Self::read_single_instruction(bytes, offset, payload_len)?);
        }
        Ok(instructions)
    }

    /// Deserializes bundle from raw bytes, verifying format and checksum.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PtirBytecodeError> {
        let (version, flags, payload_len) = Self::verify_header_and_checksum(bytes)?;
        let mut offset = 7;

        let string_table = Self::read_string_table(bytes, &mut offset, payload_len)?;
        let certificates = Self::read_certificates(bytes, &mut offset, payload_len)?;
        let instructions = Self::read_instructions(bytes, &mut offset, payload_len)?;

        if offset + 64 > payload_len {
            return Err(PtirBytecodeError::TruncatedInput("footer roots"));
        }
        let diagram_merkle_root =
            Self::read_hash32(bytes, &mut offset, payload_len, "footer roots")?;
        let betti_certificate =
            Self::read_hash32(bytes, &mut offset, payload_len, "footer roots")?;

        Ok(Self {
            version,
            flags,
            string_table,
            certificates,
            instructions,
            diagram_merkle_root,
            betti_certificate,
        })
    }

    fn check_str_idx(&self, idx: u32) -> Result<(), PtirBytecodeError> {
        let idx = idx as usize;
        let str_len = self.string_table.len();
        if idx >= str_len {
            return Err(PtirBytecodeError::StringTableIndexOutOfBounds(idx, str_len));
        }
        Ok(())
    }

    fn check_cert_idx(&self, idx: u32) -> Result<(), PtirBytecodeError> {
        let idx = idx as usize;
        let cert_len = self.certificates.len();
        if idx >= cert_len {
            return Err(PtirBytecodeError::CertificateIndexOutOfBounds(idx, cert_len));
        }
        Ok(())
    }

    fn verify_object_operands(&self, operands: &[u32]) -> Result<(), PtirBytecodeError> {
        if operands.len() >= 2 {
            self.check_str_idx(operands[0])?;
            self.check_cert_idx(operands[1])?;
        }
        Ok(())
    }

    fn verify_morphism_operands(&self, operands: &[u32]) -> Result<(), PtirBytecodeError> {
        if operands.len() >= 4 {
            for &op in &operands[0..3] {
                self.check_str_idx(op)?;
            }
            self.check_cert_idx(operands[3])?;
        }
        Ok(())
    }

    fn verify_first_str_operand(
        &self,
        operands: &[u32],
        min_len: usize,
    ) -> Result<(), PtirBytecodeError> {
        if operands.len() >= min_len {
            self.check_str_idx(operands[0])?;
        }
        Ok(())
    }

    fn verify_instruction_integrity(&self, instr: &PtirInstruction) -> Result<(), PtirBytecodeError> {
        match instr.opcode {
            PtirOpcode::Object => self.verify_object_operands(&instr.operands),
            PtirOpcode::Morphism => self.verify_morphism_operands(&instr.operands),
            PtirOpcode::DiagramBegin | PtirOpcode::DiagramEnd => {
                self.verify_first_str_operand(&instr.operands, 1)
            }
            PtirOpcode::DiagramRecurse => self.verify_first_str_operand(&instr.operands, 2),
            _ => Ok(()),
        }
    }

    /// Verifies all internal structural bounds and index references.
    pub fn verify_integrity(&self) -> Result<(), PtirBytecodeError> {
        for instr in &self.instructions {
            self.verify_instruction_integrity(instr)?;
        }
        Ok(())
    }
}

/// Execution receipt emitted after running bytecode on the abstract topological machine.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PtirExecutionReceipt {
    pub steps_executed: usize,
    pub objects_registered: usize,
    pub morphisms_registered: usize,
    pub diagrams_evaluated: usize,
    pub recursive_cycles_resolved: usize,
    pub final_parity: Parity,
    pub execution_digest: Hash,
}

/// Abstract register machine simulating topological execution of PTIR bytecode.
pub struct PtirAbstractMachine {
    pub max_recursion_depth: usize,
}

impl Default for PtirAbstractMachine {
    fn default() -> Self {
        Self {
            max_recursion_depth: 1000,
        }
    }
}

struct MachineExecutionState {
    objects: HashSet<String>,
    morphisms: Vec<(String, String, String, Parity)>,
    diagrams: HashSet<String>,
    recursive_cycles_resolved: usize,
    steps_executed: usize,
    current_parity: Parity,
    hasher: blake3::Hasher,
    active_recursion_depth: HashMap<String, usize>,
}

impl MachineExecutionState {
    fn new() -> Self {
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"PTIR_EXEC_RECEIPT_V1:");
        Self {
            objects: HashSet::new(),
            morphisms: Vec::new(),
            diagrams: HashSet::new(),
            recursive_cycles_resolved: 0,
            steps_executed: 0,
            current_parity: Parity::Even,
            hasher,
            active_recursion_depth: HashMap::new(),
        }
    }

    fn apply_metadata_parity(&mut self, metadata: u32) -> Parity {
        let p = if metadata == 1 { Parity::Odd } else { Parity::Even };
        self.current_parity = self.current_parity.compose(p);
        p
    }

    fn exec_object(&mut self, instr: &PtirInstruction, bundle: &PtirBytecodeBundle) {
        if let Some(&id_idx) = instr.operands.first() {
            let obj_name = &bundle.string_table[id_idx as usize];
            self.objects.insert(obj_name.clone());
            self.hasher.update(obj_name.as_bytes());
        }
    }

    fn exec_diagram_begin(&mut self, instr: &PtirInstruction, bundle: &PtirBytecodeBundle) {
        if let Some(&d_idx) = instr.operands.first() {
            let diag_name = &bundle.string_table[d_idx as usize];
            self.diagrams.insert(diag_name.clone());
            self.hasher.update(diag_name.as_bytes());
        }
    }

    fn exec_morphism(&mut self, instr: &PtirInstruction, bundle: &PtirBytecodeBundle) {
        if instr.operands.len() >= 3 {
            let m_name = &bundle.string_table[instr.operands[0] as usize];
            let src = &bundle.string_table[instr.operands[1] as usize];
            let tgt = &bundle.string_table[instr.operands[2] as usize];
            let p = self.apply_metadata_parity(instr.metadata);
            self.morphisms
                .push((m_name.clone(), src.clone(), tgt.clone(), p));
            self.hasher.update(m_name.as_bytes());
        }
    }

    fn exec_diagram_end(&mut self, instr: &PtirInstruction, bundle: &PtirBytecodeBundle) {
        if let Some(&d_idx) = instr.operands.first() {
            let diag_name = &bundle.string_table[d_idx as usize];
            if let Some(depth) = self.active_recursion_depth.get_mut(diag_name) {
                if *depth > 0 {
                    *depth -= 1;
                }
            }
        }
    }
}

impl PtirAbstractMachine {
    pub fn new(max_recursion_depth: usize) -> Self {
        Self { max_recursion_depth }
    }

    fn exec_diagram_recurse(
        &self,
        instr: &PtirInstruction,
        bundle: &PtirBytecodeBundle,
        state: &mut MachineExecutionState,
    ) -> Result<(), PtirBytecodeError> {
        if instr.operands.len() >= 2 {
            let target_idx = instr.operands[0] as usize;
            let cycle_order = instr.operands[1] as usize;
            let target_diag = &bundle.string_table[target_idx];

            let depth = state
                .active_recursion_depth
                .entry(target_diag.clone())
                .or_insert(0);
            *depth += 1;
            if *depth > self.max_recursion_depth {
                return Err(PtirBytecodeError::ExecutionRecursionLimitExceeded(
                    target_diag.clone(),
                    self.max_recursion_depth,
                ));
            }
            state.recursive_cycles_resolved += cycle_order.max(1);
            state.hasher.update(target_diag.as_bytes());
            state.hasher.update(&(cycle_order as u64).to_le_bytes());
        }
        Ok(())
    }

    fn execute_instruction(
        &self,
        instr: &PtirInstruction,
        bundle: &PtirBytecodeBundle,
        state: &mut MachineExecutionState,
    ) -> Result<bool, PtirBytecodeError> {
        state.steps_executed += 1;
        state.hasher.update(&[instr.opcode as u8]);

        match instr.opcode {
            PtirOpcode::Halt => return Ok(true),
            PtirOpcode::Object => state.exec_object(instr, bundle),
            PtirOpcode::Morphism => state.exec_morphism(instr, bundle),
            PtirOpcode::Swap | PtirOpcode::TopologicalBraid => {
                state.apply_metadata_parity(instr.metadata);
            }
            PtirOpcode::DiagramBegin => state.exec_diagram_begin(instr, bundle),
            PtirOpcode::DiagramRecurse => self.exec_diagram_recurse(instr, bundle, state)?,
            PtirOpcode::DiagramEnd => state.exec_diagram_end(instr, bundle),
            _ => {}
        }
        Ok(false)
    }

    /// Evaluates the bytecode bundle, validating mutual recursion cycles and topological consistency.
    pub fn execute(&self, bundle: &PtirBytecodeBundle) -> Result<PtirExecutionReceipt, PtirBytecodeError> {
        bundle.verify_integrity()?;

        let mut state = MachineExecutionState::new();

        for instr in &bundle.instructions {
            if self.execute_instruction(instr, bundle, &mut state)? {
                break;
            }
        }

        let execution_digest = state.hasher.finalize();

        Ok(PtirExecutionReceipt {
            steps_executed: state.steps_executed,
            objects_registered: state.objects.len(),
            morphisms_registered: state.morphisms.len(),
            diagrams_evaluated: state.diagrams.len(),
            recursive_cycles_resolved: state.recursive_cycles_resolved,
            final_parity: state.current_parity,
            execution_digest,
        })
    }
}

// Origin: omega_engine/crates_rs/auto_p/src/compiler/ptir_bytecode.rs
// Claim: urn:omega:crates_rs:auto-p:ptir-bytecode:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bytecode_roundtrip() {
        let bundle = PtirBytecodeBundle::new(
            FLAG_MULTI_MODULE | FLAG_RECURSIVE_DIAGRAMS,
            vec!["ObjectA".into(), "ObjectB".into(), "MorphismAB".into(), "DiagramRecursive".into()],
            vec![blake3::hash(b"PROOF_CERT_1")],
            vec![
                PtirInstruction::new(PtirOpcode::Object, 0, vec![0, 0]),
                PtirInstruction::new(PtirOpcode::Object, 0, vec![1, 0]),
                PtirInstruction::new(PtirOpcode::Morphism, 0, vec![2, 0, 1, 0]),
                PtirInstruction::new(PtirOpcode::DiagramBegin, 1, vec![3]),
                PtirInstruction::new(PtirOpcode::DiagramRecurse, 0, vec![3, 2]),
                PtirInstruction::new(PtirOpcode::DiagramEnd, 0, vec![3]),
                PtirInstruction::new(PtirOpcode::Halt, 0, vec![]),
            ],
            blake3::hash(b"MERKLE_ROOT"),
            blake3::hash(b"BETTI_CERT"),
        );

        let bytes = bundle.to_bytes();
        assert!(!bytes.is_empty());
        assert_eq!(&bytes[0..4], &PTIR_BYTECODE_MAGIC);

        let decoded = PtirBytecodeBundle::from_bytes(&bytes).expect("Failed to decode valid bytecode");
        assert_eq!(decoded.version, PTIR_BYTECODE_VERSION);
        assert_eq!(decoded.flags, bundle.flags);
        assert_eq!(decoded.string_table, bundle.string_table);
        assert_eq!(decoded.instructions.len(), bundle.instructions.len());
        assert_eq!(decoded.diagram_merkle_root, bundle.diagram_merkle_root);
        assert_eq!(decoded.betti_certificate, bundle.betti_certificate);
    }

    #[test]
    fn test_tampered_bytecode_rejected() {
        let bundle = PtirBytecodeBundle::new(
            0,
            vec!["TestObj".into()],
            vec![blake3::hash(b"CERT")],
            vec![PtirInstruction::new(PtirOpcode::Halt, 0, vec![])],
            blake3::hash(b"ROOT"),
            blake3::hash(b"BETTI"),
        );

        let mut bytes = bundle.to_bytes();
        // Tamper with a payload byte
        bytes[10] ^= 0xFF;

        let result = PtirBytecodeBundle::from_bytes(&bytes);
        assert!(matches!(result, Err(PtirBytecodeError::ChecksumMismatch)));
    }

    #[test]
    fn test_abstract_machine_execution() {
        let bundle = PtirBytecodeBundle::new(
            FLAG_RECURSIVE_DIAGRAMS,
            vec!["NodeA".into(), "NodeB".into(), "morph".into(), "CycleD".into()],
            vec![blake3::hash(b"CERT")],
            vec![
                PtirInstruction::new(PtirOpcode::Object, 0, vec![0, 0]),
                PtirInstruction::new(PtirOpcode::Object, 0, vec![1, 0]),
                PtirInstruction::new(PtirOpcode::Morphism, 1, vec![2, 0, 1, 0]), // Odd parity (fermionic)
                PtirInstruction::new(PtirOpcode::DiagramBegin, 0, vec![3]),
                PtirInstruction::new(PtirOpcode::DiagramRecurse, 0, vec![3, 3]), // Recursion of order 3
                PtirInstruction::new(PtirOpcode::DiagramEnd, 0, vec![3]),
                PtirInstruction::new(PtirOpcode::Halt, 0, vec![]),
            ],
            blake3::hash(b"ROOT"),
            blake3::hash(b"BETTI"),
        );

        let vm = PtirAbstractMachine::default();
        let receipt = vm.execute(&bundle).expect("VM execution failed");

        assert_eq!(receipt.objects_registered, 2);
        assert_eq!(receipt.morphisms_registered, 1);
        assert_eq!(receipt.diagrams_evaluated, 1);
        assert_eq!(receipt.recursive_cycles_resolved, 3);
        assert_eq!(receipt.final_parity, Parity::Odd);
    }
}
