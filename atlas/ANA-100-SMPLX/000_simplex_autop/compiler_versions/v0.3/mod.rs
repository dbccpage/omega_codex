//! --- yaml
//! title: compiler
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/compiler/mod.rs
//! status: Diamond
//! invariance_level: Tier 1
//! logic_system: Autopoietic Cohomology
//! substrate: Rust
//! description: >
//!   AutoP (.atp) compiler frontend. Lexes and parses physical .atp source files,
//!   producing a Topological AST that feeds into omega_core boundary checkers.
//!   Phase 1: Lexer (logos). Phase 2: Parser (hand-rolled recursive descent).
//!   Phase 3: Boundary checker (H^1/H^2 tear detection).
//!   Phase 4: Lifetime/memory analysis (topological sort for safe deallocation).
//!   Backend: Code generation (Python), PTIR (Proof-Carrying IR), Lean 4 bridge.
//! content_hash: 05db24d6b1623128614c51d2f192344ab7be869deab7798904b79020c0853e10
//! version: 1
//! ---

/// Phase 3: Topological boundary checking (H^1 cycles, H^2 missing proofs).
pub mod boundary_check;
/// Backend: Translates verified AST into executable Python code.
pub mod codegen;
/// Computes trace monoid homology over the categorical String Diagram.
pub mod cubical_trace;
pub mod eager_validator;
/// Backend: AST-to-Catkit emitter — generates standalone Rust using catkit substrate.
pub mod emitter;
/// Enforces intuitionistic (Heyting) logic: rejects LEM, DNE, classical axioms in proofs.
pub mod heyting_check;

/// Phase 1: Lexical analysis via logos. Produces `SpannedToken` stream.
pub mod lexer;
/// Phase 4: Topological memory management (scope analysis, drop ordering).
pub mod lifetime_check;
/// Phase 2: Recursive descent parser. Produces the Topological AST (`AtpModule`).
pub mod parser;
/// Phase 3->4 wiring: Kahn's topological sort with intrinsic memory collapse.
pub mod phase_wiring;
/// Auto-generates Lean 4 proof obligations from compiler topology -> Moved to l111
pub mod ptir;

pub mod born_sheaf;
/// E-graph equality saturation optimizer for string diagram IR.
pub mod egraph;
pub mod geodesic_prm;
/// Higher-Spin Gravity Escalation (Upgrade 17) [Vasiliev Equations] -> Moved to l069
/// L∞-Operads for N-Body Logic Collisions (Upgrade 18) [Homotopy Lie Algebras]
pub mod l_infinity_operad;
/// Emits Tower Lambda .rs files from verified AST (Kan arrow Phase C).
pub mod lambda_emitter;
pub mod light_cone;
/// Modular Bootstrap for Evolutionary Loops (Upgrade 16) & Hylomorphic Collapse
pub mod modular_bootstrap;
/// Topological Quantum Marginal Evaluation (Upgrade 2)
pub mod operator_presheaf;
pub mod planck_calibration;
pub mod predual_norm;
/// Unified Resource Flow Graph IR for multi-pass analysis annotation.
pub mod resource_graph;
/// Proof-carrying rewrite graph: tamper-evident normalization traces.
pub mod rewrite_proof;
pub mod streaming_compiler;
/// SMC categorical architecture node/wire directed graph engine.
pub mod string_diagram;
/// Global Symbol Table: `SymbolId` interning replaces `String` identity across all passes.
pub mod symbol_table;
/// Computes Tower Lambda addresses from .atp source metadata (Kan arrow Phase B).
pub mod tower_placer;
/// Topological Quantum Compiler: core types, circuit → braid compilation.
pub mod tqc;
/// ATPU configuration backend: TQC program → physical graph configuration.
pub mod tqc_atpu;
/// l1 error budget: quantitative error accumulation at regime boundaries.
pub mod tqc_budget;
/// Magic state distillation: 15-to-1 protocol for universal QC with Ising anyons.
pub mod tqc_distill;
/// T-count optimization, Clifford merging, ancilla scheduling.
pub mod tqc_optimize;
