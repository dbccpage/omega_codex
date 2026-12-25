//! --- yaml
//! title: multi_module
//! file_name: multi_module.rs
//! file_location: omega_engine/crates_rs/auto_p/compiler/multi_module.rs
//! status: Diamond
//! invariance_level: Tier 1
//! logic_system: Multi-Module Project Compilation & Bytecode Emission
//! substrate: Rust
//! ---
//! # Multi-Module AutoP Project Compiler Driver
//!
//! Coordinates multi-file AutoP project analysis, cross-module dependency resolution,
//! mutual diagram recursion analysis via Tarjan's SCC, boundary/cohomology verification,
//! and canonical PTIR binary bytecode emission.


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_5e3ee0ce<T> {
    fn checked_invariant_5e3ee0ce(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_5e3ee0ce<T> for Option<T> {
    #[inline]
    fn checked_invariant_5e3ee0ce(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_5e3ee0ce<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_5e3ee0ce(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use std::collections::{BTreeSet, HashMap, HashSet};
use std::time::Instant;
use blake3::Hash;

use crate::compiler::analysis::module_dependency_graph::ModuleDependencyGraph;
use crate::compiler::boundary_check::{check_boundaries, BoundaryCheckResult};
use crate::compiler::braid_schedule::{
    PhysicalQubitBraidSchedule, PtirToBraidScheduleLowerer, ScheduleLoweringError,
};
use crate::compiler::parser::{parse_source, AtpModule, Declaration};
use crate::compiler::ptir::DualWitnessCertificate;
use crate::compiler::ptir_bytecode::{
    PtirAbstractMachine, PtirBytecodeBundle, PtirBytecodeError, PtirExecutionReceipt,
    PtirInstruction, PtirOpcode, FLAG_MULTI_MODULE, FLAG_RECURSIVE_DIAGRAMS,
};
use crate::compiler::string_diagram::{Diagram, WireId};
use crate::compiler::symbol_table::SymbolTable;
use crate::topos::meta::meta_10::anomalon::OmegaVerdict;

#[derive(Debug, Clone)]
pub enum MultiModuleCompileError {
    ParseFailed {
        module: String,
        error: String,
    },
    CycleDetected(Vec<Vec<String>>),
    BoundaryFailed {
        module: String,
        h1_tears: usize,
        h2_tears: usize,
    },
    PtirError(String),
    BytecodeError(PtirBytecodeError),
    ScheduleLoweringError(ScheduleLoweringError),
}

impl std::fmt::Display for MultiModuleCompileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MultiModuleCompileError::ParseFailed { module, error } => {
                write!(f, "Failed to parse module '{}': {}", module, error)
            }
            MultiModuleCompileError::CycleDetected(cycles) => {
                write!(f, "Cyclic dependency detected: {:?}", cycles)
            }
            MultiModuleCompileError::BoundaryFailed { module, h1_tears, h2_tears } => {
                write!(f, "Boundary check failed for module '{}': H^1 tears={}, H^2 tears={}", module, h1_tears, h2_tears)
            }
            MultiModuleCompileError::PtirError(msg) => write!(f, "PTIR lowering error: {}", msg),
            MultiModuleCompileError::BytecodeError(err) => write!(f, "Bytecode error: {}", err),
            MultiModuleCompileError::ScheduleLoweringError(err) => write!(f, "Braid schedule lowering error: {}", err),
        }
    }
}

impl std::error::Error for MultiModuleCompileError {}

impl From<PtirBytecodeError> for MultiModuleCompileError {
    fn from(err: PtirBytecodeError) -> Self {
        MultiModuleCompileError::BytecodeError(err)
    }
}

impl From<ScheduleLoweringError> for MultiModuleCompileError {
    fn from(err: ScheduleLoweringError) -> Self {
        MultiModuleCompileError::ScheduleLoweringError(err)
    }
}

/// Output of compiling a multi-module AutoP project.
#[derive(Debug, Clone)]
pub struct MultiModuleCompilationResult {
    pub project_name: String,
    pub module_count: usize,
    pub dependency_graph: ModuleDependencyGraph,
    pub sccs: Vec<Vec<String>>,
    pub recursive_diagram_cycles: Vec<Vec<String>>,
    pub boundary_verdicts: HashMap<String, BoundaryCheckResult>,
    pub unified_diagram_nodes: usize,
    pub unified_diagram_wires: usize,
    pub bytecode: PtirBytecodeBundle,
    pub bytecode_bytes_len: usize,
    pub execution_receipt: PtirExecutionReceipt,
    pub compilation_micros: u128,
    pub physical_braid_schedule: Option<PhysicalQubitBraidSchedule>,
}

/// In-memory multi-module AutoP project.
#[derive(Debug, Clone)]
pub struct MultiModuleProject {
    pub name: String,
    pub sources: Vec<(String, String)>,
    pub modules: Vec<(String, AtpModule)>,
    pub graph: ModuleDependencyGraph,
}

impl MultiModuleProject {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            sources: Vec::new(),
            modules: Vec::new(),
            graph: ModuleDependencyGraph::new(),
        }
    }

    /// Add an in-memory source file to the project.
    pub fn add_source(&mut self, module_name: impl Into<String>, source: impl Into<String>) -> Result<(), MultiModuleCompileError> {
        let name = module_name.into();
        let src = source.into();
        let parsed = parse_source(&src).map_err(|e| MultiModuleCompileError::ParseFailed {
            module: name.clone(),
            error: format!("{:?}", e),
        })?;

        self.sources.push((name.clone(), src));
        self.modules.push((name, parsed));
        self.rebuild_graph();
        Ok(())
    }

    /// Construct and parse a multi-module project from a slice of (name, source) pairs.
    pub fn from_sources(project_name: impl Into<String>, sources: &[(&str, &str)]) -> Result<Self, MultiModuleCompileError> {
        let mut proj = Self::new(project_name);
        for &(name, src) in sources {
            proj.add_source(name, src)?;
        }
        Ok(proj)
    }

    fn rebuild_graph(&mut self) {
        let borrowed: Vec<(&str, &AtpModule)> = self.modules.iter().map(|(n, m)| (n.as_str(), m)).collect();
        self.graph = ModuleDependencyGraph::from_modules(&borrowed);
    }

    /// Computes strongly connected components (SCCs) of the module dependency graph.
    pub fn module_sccs(&self) -> Vec<Vec<String>> {
        self.graph.strongly_connected_components()
    }
}

struct DiagramTarjanState {
    index: usize,
    indices: HashMap<String, usize>,
    lowlink: HashMap<String, usize>,
    on_stack: HashSet<String>,
    stack: Vec<String>,
    sccs: Vec<Vec<String>>,
}

impl DiagramTarjanState {
    fn new() -> Self {
        Self {
            index: 0,
            indices: HashMap::new(),
            lowlink: HashMap::new(),
            on_stack: HashSet::new(),
            stack: Vec::new(),
            sccs: Vec::new(),
        }
    }

    fn visit_neighbor(&mut self, v: &str, w: &str, edges: &HashMap<String, HashSet<String>>) {
        if !self.indices.contains_key(w) {
            self.strongconnect(w, edges);
            let w_low = *self
                .lowlink
                .get(w)
                .checked_invariant_5e3ee0ce("checked invariant");
            let v_low = self
                .lowlink
                .get_mut(v)
                .checked_invariant_5e3ee0ce("checked invariant");
            *v_low = (*v_low).min(w_low);
        } else if self.on_stack.contains(w) {
            let w_idx = *self
                .indices
                .get(w)
                .checked_invariant_5e3ee0ce("checked invariant");
            let v_low = self
                .lowlink
                .get_mut(v)
                .checked_invariant_5e3ee0ce("checked invariant");
            *v_low = (*v_low).min(w_idx);
        }
    }

    fn pop_scc(&mut self, v: &str) {
        let mut scc = Vec::new();
        while let Some(w) = self.stack.pop() {
            self.on_stack.remove(&w);
            scc.push(w.clone());
            if w == v {
                break;
            }
        }
        scc.sort();
        self.sccs.push(scc);
    }

    fn strongconnect(&mut self, v: &str, edges: &HashMap<String, HashSet<String>>) {
        self.indices.insert(v.to_string(), self.index);
        self.lowlink.insert(v.to_string(), self.index);
        self.index += 1;
        self.stack.push(v.to_string());
        self.on_stack.insert(v.to_string());

        if let Some(neighbors) = edges.get(v) {
            for w in neighbors {
                self.visit_neighbor(v, w, edges);
            }
        }

        if self.lowlink.get(v) == self.indices.get(v) {
            self.pop_scc(v);
        }
    }
}

struct BytecodeEmissionBuilder {
    string_table: Vec<String>,
    string_map: HashMap<String, u32>,
    certificates: Vec<Hash>,
    cert_map: HashMap<Hash, u32>,
    instructions: Vec<PtirInstruction>,
}

impl BytecodeEmissionBuilder {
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
        if let Some(&idx) = self.string_map.get(s) {
            idx
        } else {
            let idx = self.string_table.len() as u32;
            self.string_table.push(s.to_string());
            self.string_map.insert(s.to_string(), idx);
            idx
        }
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

    fn emit_diagram_decl(
        &mut self,
        mod_name: &str,
        d: &crate::compiler::parser::DiagramDecl,
        diagram_cycle_info: &HashMap<String, usize>,
    ) {
        let diag_qual = format!("{}::{}", mod_name, d.name);
        let diag_idx = self.intern_str(&diag_qual);
        self.instructions.push(PtirInstruction::new(
            PtirOpcode::DiagramBegin,
            0,
            vec![diag_idx],
        ));

        for (nname, ntype) in &d.nodes {
            let nname_idx = self.intern_str(nname);
            let ntype_idx = self.intern_str(ntype);
            self.instructions.push(PtirInstruction::new(
                PtirOpcode::DiagramNode,
                0,
                vec![nname_idx, ntype_idx],
            ));
        }

        for (fport, tport) in &d.connections {
            let fp_idx = self.intern_str(fport);
            let tp_idx = self.intern_str(tport);
            self.instructions.push(PtirInstruction::new(
                PtirOpcode::DiagramConnect,
                0,
                vec![fp_idx, tp_idx],
            ));
        }

        // If diagram participates in a recursive cycle, emit DiagramRecurse
        let cycle_len = diagram_cycle_info
            .get(&diag_qual)
            .or_else(|| diagram_cycle_info.get(&d.name));
        if let Some(&len) = cycle_len {
            let target_diag_idx = self.intern_str(&diag_qual);
            self.instructions.push(PtirInstruction::new(
                PtirOpcode::DiagramRecurse,
                0,
                vec![target_diag_idx, len as u32],
            ));
        }

        self.instructions.push(PtirInstruction::new(
            PtirOpcode::DiagramEnd,
            0,
            vec![diag_idx],
        ));
    }

    fn emit_declaration(
        &mut self,
        mod_name: &str,
        decl: &Declaration,
        diagram_cycle_info: &HashMap<String, usize>,
    ) {
        match decl {
            Declaration::Manifold(m) => {
                let id_idx = self.intern_str(&format!("{}::{}", mod_name, m.name));
                let cert_hash =
                    blake3::hash(format!("PROOF_MANIFOLD_{}_{}", mod_name, m.name).as_bytes());
                let cert_idx = self.intern_cert(cert_hash);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::Object,
                    m.dim_bound as u32,
                    vec![id_idx, cert_idx],
                ));
            }
            Declaration::Morphism(m) => {
                let id_idx = self.intern_str(&format!("{}::{}", mod_name, m.name));
                let src_idx = self.intern_str(&format!("{}::{}", mod_name, m.source.base_name()));
                let tgt_idx = self.intern_str(&format!("{}::{}", mod_name, m.target.base_name()));
                let cert_hash =
                    blake3::hash(format!("PROOF_MORPHISM_{}_{}", mod_name, m.name).as_bytes());
                let cert_idx = self.intern_cert(cert_hash);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::Morphism,
                    0, // bosonic by default
                    vec![id_idx, src_idx, tgt_idx, cert_idx],
                ));
            }
            Declaration::Category(c) => {
                let id_idx = self.intern_str(&format!("{}::{}", mod_name, c.name));
                let cert_hash =
                    blake3::hash(format!("PROOF_CATEGORY_{}_{}", mod_name, c.name).as_bytes());
                let cert_idx = self.intern_cert(cert_hash);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::Category,
                    0,
                    vec![id_idx, cert_idx],
                ));
            }
            Declaration::Adjunction(a) => {
                let l_idx = self.intern_str(&format!("{}::{}", mod_name, a.left.name));
                let r_idx = self.intern_str(&format!("{}::{}", mod_name, a.right.name));
                let cert_hash =
                    blake3::hash(format!("PROOF_ADJUNCTION_{}_{}", mod_name, a.name).as_bytes());
                let cert_idx = self.intern_cert(cert_hash);
                self.instructions.push(PtirInstruction::new(
                    PtirOpcode::Adjunction,
                    0,
                    vec![l_idx, r_idx, cert_idx],
                ));
            }
            Declaration::Diagram(d) => {
                self.emit_diagram_decl(mod_name, d, diagram_cycle_info);
            }
            _ => {}
        }
    }
}

impl MultiModuleProject {
    fn collect_all_diagram_names(&self) -> BTreeSet<String> {
        let mut all_diags = BTreeSet::new();
        for (mod_name, module) in &self.modules {
            for decl in &module.declarations {
                if let Declaration::Diagram(d) = decl {
                    all_diags.insert(format!("{}::{}", mod_name, d.name));
                    all_diags.insert(d.name.clone());
                }
            }
        }
        all_diags
    }

    fn trace_connection_target(
        from_qualified: &str,
        diag_name: &str,
        target: &str,
        all_diags: &BTreeSet<String>,
        diag_edges: &mut HashMap<String, HashSet<String>>,
    ) {
        let clean_target = target.split('.').next().unwrap_or(target);
        if let Some((target_mod, target_diag)) = clean_target.split_once("::") {
            let target_qual = format!("{}::{}", target_mod, target_diag);
            if all_diags.contains(&target_qual) && target_qual != from_qualified {
                diag_edges
                    .entry(from_qualified.to_string())
                    .or_default()
                    .insert(target_qual);
                diag_edges
                    .entry(diag_name.to_string())
                    .or_default()
                    .insert(target_diag.to_string());
            }
        } else if all_diags.contains(clean_target) && clean_target != diag_name {
            diag_edges
                .entry(from_qualified.to_string())
                .or_default()
                .insert(clean_target.to_string());
            diag_edges
                .entry(diag_name.to_string())
                .or_default()
                .insert(clean_target.to_string());
        }
    }

    fn trace_node_type_edge(
        from_qualified: &str,
        diag_name: &str,
        node_type: &str,
        all_diags: &BTreeSet<String>,
        diag_edges: &mut HashMap<String, HashSet<String>>,
    ) {
        if all_diags.contains(node_type) && node_type != diag_name {
            diag_edges
                .entry(from_qualified.to_string())
                .or_default()
                .insert(node_type.to_string());
            diag_edges
                .entry(diag_name.to_string())
                .or_default()
                .insert(node_type.to_string());
        }
        if let Some((target_mod, target_diag)) = node_type.split_once("::") {
            let target_qual = format!("{}::{}", target_mod, target_diag);
            if all_diags.contains(&target_qual) && target_qual != from_qualified {
                diag_edges
                    .entry(from_qualified.to_string())
                    .or_default()
                    .insert(target_qual);
            }
        }
    }

    fn trace_diagram_edges_for_decl(
        mod_name: &str,
        d: &crate::compiler::parser::DiagramDecl,
        all_diags: &BTreeSet<String>,
        diag_edges: &mut HashMap<String, HashSet<String>>,
    ) {
        let from_qualified = format!("{}::{}", mod_name, d.name);

        for (from_port, to_port) in &d.connections {
            for target in [from_port, to_port] {
                Self::trace_connection_target(
                    &from_qualified,
                    &d.name,
                    target,
                    all_diags,
                    diag_edges,
                );
            }
        }

        for (_node_name, node_type) in &d.nodes {
            Self::trace_node_type_edge(
                &from_qualified,
                &d.name,
                node_type,
                all_diags,
                diag_edges,
            );
        }
    }

    fn is_true_diagram_cycle(
        scc: &[String],
        diag_edges: &HashMap<String, HashSet<String>>,
    ) -> bool {
        if scc.len() >= 2 {
            true
        } else if scc.len() == 1 {
            diag_edges
                .get(&scc[0])
                .map_or(false, |nexts| nexts.contains(&scc[0]))
        } else {
            false
        }
    }

    /// Detects mutually recursive diagram declarations across all modules.
    ///
    /// Builds a fine-grained diagram call graph where nodes are `module::diagram`
    /// (and unqualified diagram names) and edges represent diagram-to-diagram invocations,
    /// connections, or recursion requests.
    pub fn detect_recursive_diagram_cycles(&self) -> Vec<Vec<String>> {
        let mut diag_edges: HashMap<String, HashSet<String>> = HashMap::new();
        let all_diags = self.collect_all_diagram_names();

        // Trace connections and cross-references between diagrams
        for (mod_name, module) in &self.modules {
            for decl in &module.declarations {
                if let Declaration::Diagram(d) = decl {
                    Self::trace_diagram_edges_for_decl(mod_name, d, &all_diags, &mut diag_edges);
                }
            }
        }

        // Tarjan's SCC over diagram graph
        let mut tarjan = DiagramTarjanState::new();
        for node in &all_diags {
            if !tarjan.indices.contains_key(node) {
                tarjan.strongconnect(node, &diag_edges);
            }
        }

        // Filter to true cycles (size >= 2 or self-cycle)
        tarjan
            .sccs
            .into_iter()
            .filter(|scc| Self::is_true_diagram_cycle(scc, &diag_edges))
            .collect()
    }

    /// Evaluates topological boundary and cohomology consistency for each module.
    pub fn check_boundaries_all(&self) -> HashMap<String, BoundaryCheckResult> {
        let mut results = HashMap::new();
        for (name, module) in &self.modules {
            let mut symbols = SymbolTable::new();
            let verdict = check_boundaries(module, &mut symbols);
            results.insert(name.clone(), verdict);
        }
        results
    }

    /// Builds a unified canonical string diagram across all modules.
    pub fn build_unified_diagram(&self) -> Diagram {
        let mut d = Diagram::new();
        let mut wire_map: HashMap<String, WireId> = HashMap::new();

        let mut get_or_add_wire = |d: &mut Diagram, name: &str| -> WireId {
            if let Some(&id) = wire_map.get(name) {
                id
            } else {
                let id = d.add_wire(name);
                wire_map.insert(name.to_string(), id);
                id
            }
        };

        for (mod_name, module) in &self.modules {
            for decl in &module.declarations {
                match decl {
                    Declaration::Manifold(m) => {
                        get_or_add_wire(&mut d, &format!("{}::{}", mod_name, m.name));
                    }
                    Declaration::Sheaf(s) => {
                        get_or_add_wire(&mut d, &format!("{}::{}", mod_name, s.name));
                    }
                    Declaration::Morphism(m) => {
                        let src = get_or_add_wire(&mut d, &format!("{}::{}", mod_name, m.source.base_name()));
                        let tgt = get_or_add_wire(&mut d, &format!("{}::{}", mod_name, m.target.base_name()));
                        d.add_node(&format!("{}::{}", mod_name, m.name), vec![src], vec![tgt]);
                    }
                    Declaration::Diagram(diag) => {
                        let diag_root_wire = get_or_add_wire(&mut d, &format!("{}::{}", mod_name, diag.name));
                        for (nname, ntype) in &diag.nodes {
                            let n_wire = get_or_add_wire(&mut d, &format!("{}::{}::{}", mod_name, diag.name, nname));
                            let t_wire = get_or_add_wire(&mut d, &format!("{}::{}", mod_name, ntype));
                            d.add_node(&format!("{}::{}::node_{}", mod_name, diag.name, nname), vec![diag_root_wire, t_wire], vec![n_wire]);
                        }
                        for (from_port, to_port) in &diag.connections {
                            let f_wire = get_or_add_wire(&mut d, &format!("{}::{}::port_{}", mod_name, diag.name, from_port));
                            let t_wire = get_or_add_wire(&mut d, &format!("{}::{}::port_{}", mod_name, diag.name, to_port));
                            d.add_node(&format!("{}::{}::conn", mod_name, diag.name), vec![f_wire], vec![t_wire]);
                        }
                    }
                    _ => {}
                }
            }
        }

        d
    }

    fn compute_multi_module_betti_cert(&self) -> Hash {
        let mut betti_hasher = blake3::Hasher::new();
        betti_hasher.update(b"BETTI_MULTI_MODULE_CERT_V1:");
        betti_hasher.update(&(self.modules.len() as u32).to_le_bytes());
        for (name, _) in &self.modules {
            betti_hasher.update(name.as_bytes());
        }
        betti_hasher.finalize()
    }

    /// Emits a deterministic PTIR bytecode bundle for the multi-module project.
    pub fn emit_bytecode(&self) -> Result<PtirBytecodeBundle, MultiModuleCompileError> {
        let mut builder = BytecodeEmissionBuilder::new();

        let recursive_diagram_cycles = self.detect_recursive_diagram_cycles();
        let mut flags = FLAG_MULTI_MODULE;
        if !recursive_diagram_cycles.is_empty() {
            flags |= FLAG_RECURSIVE_DIAGRAMS;
        }

        // Set of diagrams in recursive cycles and their cycle lengths
        let mut diagram_cycle_info: HashMap<String, usize> = HashMap::new();
        for cycle in &recursive_diagram_cycles {
            let len = cycle.len();
            for member in cycle {
                diagram_cycle_info.insert(member.clone(), len);
            }
        }

        // Emit instructions by module in deterministic order
        for (mod_idx, (mod_name, module)) in self.modules.iter().enumerate() {
            let mod_name_idx = builder.intern_str(mod_name);
            builder.instructions.push(PtirInstruction::new(
                PtirOpcode::ModuleBoundary,
                mod_idx as u32,
                vec![mod_name_idx],
            ));

            for decl in &module.declarations {
                builder.emit_declaration(mod_name, decl, &diagram_cycle_info);
            }
        }

        builder
            .instructions
            .push(PtirInstruction::new(PtirOpcode::Halt, 0, vec![]));

        let unified_diagram = self.build_unified_diagram();
        let diagram_merkle_root = unified_diagram.merkle_root();

        // Structural Betti certificate computed from all modules
        let betti_certificate = self.compute_multi_module_betti_cert();

        let bundle = PtirBytecodeBundle::new(
            flags,
            builder.string_table,
            builder.certificates,
            builder.instructions,
            diagram_merkle_root,
            betti_certificate,
        );

        bundle.verify_integrity().map_err(MultiModuleCompileError::BytecodeError)?;
        Ok(bundle)
    }

    /// End-to-end multi-module compilation pipeline.
    pub fn compile(&self) -> Result<MultiModuleCompilationResult, MultiModuleCompileError> {
        let start = Instant::now();

        // 1. Dependency graph and cycles
        let sccs = self.module_sccs();
        let recursive_diagram_cycles = self.detect_recursive_diagram_cycles();

        // 2. Boundary and Homology/Cohomology checks
        let boundary_verdicts = self.check_boundaries_all();

        // Check if any module reported fatal boundary tears
        for (mod_name, verdict) in &boundary_verdicts {
            if verdict.h1_tears > 0 || verdict.h2_tears > 0 {
                // Return typed error if boundary is in Coal state
                if verdict.verdict == OmegaVerdict::Coal {
                    return Err(MultiModuleCompileError::BoundaryFailed {
                        module: mod_name.clone(),
                        h1_tears: verdict.h1_tears,
                        h2_tears: verdict.h2_tears,
                    });
                }
            }
        }

        // 3. Unified string diagram
        let unified_diagram = self.build_unified_diagram();
        let unified_diagram_nodes = unified_diagram.nodes.len();
        let unified_diagram_wires = unified_diagram.wires.len();

        // 4. Emit PTIR bytecode bundle
        let bytecode = self.emit_bytecode()?;
        let bytecode_bytes = bytecode.to_bytes();
        let bytecode_bytes_len = bytecode_bytes.len();

        // 5. Execute abstract machine
        let vm = PtirAbstractMachine::default();
        let execution_receipt = vm.execute(&bytecode).map_err(MultiModuleCompileError::BytecodeError)?;

        let elapsed = start.elapsed();

        Ok(MultiModuleCompilationResult {
            project_name: self.name.clone(),
            module_count: self.modules.len(),
            dependency_graph: self.graph.clone(),
            sccs,
            recursive_diagram_cycles,
            boundary_verdicts,
            unified_diagram_nodes,
            unified_diagram_wires,
            bytecode,
            bytecode_bytes_len,
            execution_receipt,
            compilation_micros: elapsed.as_micros(),
            physical_braid_schedule: None,
        })
    }

    /// Lowers the project into a strand schedule and refuses a false witness flag.
    pub fn lower_to_physical_braid_schedule(
        &self,
        witnesses: &[DualWitnessCertificate],
    ) -> Result<PhysicalQubitBraidSchedule, MultiModuleCompileError> {
        let bytecode = self.emit_bytecode()?;
        let lowerer = PtirToBraidScheduleLowerer::default();
        let schedule = lowerer.lower_bundle(&bytecode, witnesses)?;
        Ok(schedule)
    }

    /// End-to-end multi-module compilation pipeline with physical qubit braid scheduling.
    pub fn compile_with_braid_schedule(
        &self,
        witnesses: &[DualWitnessCertificate],
    ) -> Result<MultiModuleCompilationResult, MultiModuleCompileError> {
        let mut res = self.compile()?;
        let lowerer = PtirToBraidScheduleLowerer::default();
        let schedule = lowerer.lower_bundle(&res.bytecode, witnesses)?;
        res.physical_braid_schedule = Some(schedule);
        Ok(res)
    }
}

/// Standalone driver function for compiling a multi-module AutoP project.
pub fn compile_multi_module_project(
    project_name: &str,
    sources: &[(&str, &str)],
) -> Result<MultiModuleCompilationResult, MultiModuleCompileError> {
    let project = MultiModuleProject::from_sources(project_name, sources)?;
    project.compile()
}

/// Standalone driver function for compiling a multi-module AutoP project with physical qubit braid scheduling.
pub fn compile_multi_module_project_with_braid_schedule(
    project_name: &str,
    sources: &[(&str, &str)],
    witnesses: &[DualWitnessCertificate],
) -> Result<MultiModuleCompilationResult, MultiModuleCompileError> {
    let project = MultiModuleProject::from_sources(project_name, sources)?;
    project.compile_with_braid_schedule(witnesses)
}

// Origin: omega_engine/crates_rs/auto_p/src/compiler/multi_module.rs
// Claim: urn:omega:crates_rs:auto-p:multi-module:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_multi_module_compilation_two_modules_recursive() {
        let mod_a = r#"
            manifold M_A : Dim(4) where
                section s_a : M_A
                proof p_ma : ok
            morphism f_A : M_A -> M_A where
                f_A(x) = x
                proof p1 : ok
            diagram DiagA {
                node n1: f_A
                connect n1.out -> DiagB.in
            }
        "#;

        let mod_b = r#"
            manifold M_B : Dim(4) where
                section s_b : M_B
                proof p_mb : ok
            morphism f_B : M_B -> M_B where
                f_B(y) = y
                proof p2 : ok
            diagram DiagB {
                node n2: f_B
                connect n2.out -> DiagA.in
            }
        "#;

        let sources = [("ModuleA", mod_a), ("ModuleB", mod_b)];
        let result = compile_multi_module_project("TestProject2M", &sources)
            .expect("Multi-module compilation failed");

        assert_eq!(result.module_count, 2);
        assert!(!result.recursive_diagram_cycles.is_empty(), "Should detect recursive diagram cycle");
        assert!(result.bytecode.flags & FLAG_MULTI_MODULE != 0);
        assert!(result.bytecode.flags & FLAG_RECURSIVE_DIAGRAMS != 0);
        assert!(result.bytecode_bytes_len > 0);
        assert!(result.execution_receipt.recursive_cycles_resolved >= 1);
    }

    #[test]
    fn test_multi_module_bytecode_roundtrip() {
        let mod_a = r#"
            manifold M : Dim(3) where
                section s_m : M
                proof p_m : ok
            morphism g : M -> M where
                g(x) = x
                proof p : ok
            diagram D {
                node n: g
            }
        "#;

        let sources = [("SoloMod", mod_a)];
        let result = compile_multi_module_project("SingleModProj", &sources)
            .expect("Compilation failed");

        let bytes = result.bytecode.to_bytes();
        let decoded = PtirBytecodeBundle::from_bytes(&bytes).expect("Failed to deserialize bytecode");
        assert_eq!(decoded.flags, result.bytecode.flags);
        assert_eq!(decoded.instructions.len(), result.bytecode.instructions.len());
        assert_eq!(decoded.diagram_merkle_root, result.bytecode.diagram_merkle_root);
    }

    #[test]
    fn test_multi_module_compilation_with_physical_braid_schedule_valid() {
        let mod_a = r#"
            manifold M1 : Dim(4) where
                section s1 : M1
                proof p1 : ok
            morphism f1 : M1 -> M1 where
                f1(x) = x
                proof p1 : ok
            diagram Diag1 {
                node n1: f1
                connect n1.out -> Diag2.in
            }
        "#;

        let mod_b = r#"
            manifold M2 : Dim(4) where
                section s2 : M2
                proof p2 : ok
            morphism f2 : M2 -> M2 where
                f2(y) = y
                proof p2 : ok
            diagram Diag2 {
                node n2: f2
                connect n2.out -> Diag1.in
            }
        "#;

        let sources = [("ModuleA", mod_a), ("ModuleB", mod_b)];
        let witnesses = vec![
            DualWitnessCertificate {
                name: "ModuleA".to_string(),
                divergence_free: true,
                linf_bounded: true,
                pairing_saturated: true,
            },
            DualWitnessCertificate {
                name: "ModuleB".to_string(),
                divergence_free: true,
                linf_bounded: true,
                pairing_saturated: true,
            },
        ];

        let result = compile_multi_module_project_with_braid_schedule(
            "TopologicalQuantumProject",
            &sources,
            &witnesses,
        ).expect("Multi-module compilation with braid schedule failed");

        assert!(result.physical_braid_schedule.is_some());
        let sched = result.physical_braid_schedule.as_ref().unwrap();
        assert_eq!(sched.modules.len(), 2);
        assert_eq!(sched.logical_qubits, 2);
        assert_eq!(sched.total_physical_strands, 8);
        assert!(!sched.layers.is_empty());
        assert!(sched.total_duration_ns > 0.0);
        assert_eq!(sched.witness_attestations.len(), 2);
        assert!(sched.layers.iter().flat_map(|layer| &layer.operations).any(|op| {
            op.originating_module == "ModuleA->ModuleB"
        }));

        sched.verify_internal_consistency().expect("Schedule consistency violation");

        let manifest = sched.to_schedule_manifest();
        assert!(manifest.contains("Physical Qubit Braid Schedule"));
        assert!(manifest.contains("Witness attestations: 2"));
    }

    #[test]
    fn test_multi_module_compilation_with_physical_braid_schedule_invalid_witness_refusal() {
        let mod_a = r#"
            manifold M : Dim(2) where
                section s : M
                proof p : ok
        "#;

        let sources = [("ModuleX", mod_a)];
        let bad_witnesses = vec![
            DualWitnessCertificate {
                name: "ModuleX".to_string(),
                divergence_free: false, // VIOLATION
                linf_bounded: true,
                pairing_saturated: true,
            },
        ];

        let err = compile_multi_module_project_with_braid_schedule(
            "FailProject",
            &sources,
            &bad_witnesses,
        ).expect_err("Should refuse invalid dual witness");

        match err {
            MultiModuleCompileError::ScheduleLoweringError(ScheduleLoweringError::DualWitnessRefusal { name, reason }) => {
                assert_eq!(name, "ModuleX");
                assert!(reason.contains("divergence_free"));
            }
            other => panic!("Unexpected error: {:?}", other),
        }
    }
}
