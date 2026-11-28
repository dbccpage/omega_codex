//! Ports of tests/unit/test_po_*_unit.py and test_gauge_selection_unit.py.

use std::collections::BTreeMap;
use std::path::PathBuf;

use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use engine_number_theory::cyclotomic::GaussianRat;
use engine_number_theory::scalar::{divide, ScalarError};

use omega_codex_kernels::gauge_selection::gs000_coord_additivity::{check_coord_additivity_axioms, l1_norm};
use omega_codex_kernels::gauge_selection::gs001_m_compatible::order_reversal_check;
use omega_codex_kernels::gauge_selection::gs002_so_k::so_k_cycle_obstruction_norm;
use omega_codex_kernels::gauge_selection::gs003_observer_geometries::{
    compute_triangle_observer_benchmark, helstrom_trace_distance, helstrom_trace_distance_qubit,
    triangle_separation_benchmark,
};
use omega_codex_kernels::po::caqd::*;
use omega_codex_kernels::po::core_types::{q, qr, qv, RationalMatrix, RefusalCode, Refused};
use omega_codex_kernels::po::covering_edge::*;
use omega_codex_kernels::po::dual_certifier::*;
use omega_codex_kernels::po::higher_cell::HigherCellOperatorSpace;
use omega_codex_kernels::po::receipts::{sha256_hex, verify_lean_receipt_file, Json};
use omega_codex_kernels::po::relational_spacetime::*;
use omega_codex_kernels::po::simplicial::SimplicialComplex;

pub fn repo_root() -> PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|p| p.join("lakefile.toml").is_file())
        .expect("repository root containing lakefile.toml")
        .to_path_buf()
}

fn m(rows: &[&[i64]]) -> RationalMatrix {
    RationalMatrix::from_i64(rows)
}

// ---------------------------------------------------------- po.core ----

#[test]
fn gaussian_rational_arithmetic() {
    let z1 = GaussianRat::from_ints(1, 2);
    let z2 = GaussianRat::from_ints(3, -4);
    assert_eq!(z1.add(&z2), GaussianRat::from_ints(4, -2));
    assert_eq!(z1.sub(&z2), GaussianRat::from_ints(-2, 6));
    assert_eq!(z1.mul(&z2), GaussianRat::from_ints(11, 2));
    assert_eq!(z1.conj(), GaussianRat::from_ints(1, -2));
    assert_eq!(z1.norm_sq(), q(5));
    assert_eq!(divide(&z1, &z1).unwrap(), GaussianRat::from_ints(1, 0));
    assert_eq!(divide(&z1, &GaussianRat::from_ints(0, 0)), Err(ScalarError::ZeroInverse));
}

#[test]
fn gaussian_canonical_fractional_field_values() {
    let a = GaussianRat { re: qr(1, 2), im: qr(2, 3) };
    let b = GaussianRat { re: qr(3, 5), im: qr(-4, 5) };
    assert_eq!(a.mul(&b), GaussianRat { re: qr(5, 6), im: q(0) });
    assert_eq!(divide(&a, &b), Ok(GaussianRat { re: qr(-7, 30), im: qr(4, 5) }));
    assert_eq!(a.norm_sq(), qr(25, 36));
    assert_eq!(b.norm_sq(), q(1));
    assert_eq!(a.conj(), GaussianRat { re: qr(1, 2), im: qr(-2, 3) });
}

#[test]
fn rational_matrix_gaussian_elimination() {
    let a = m(&[&[1, 2], &[3, 4]]);
    assert_eq!(a.rank(), 2);
    assert!(a.nullspace().is_empty());
    let s = m(&[&[1, 2], &[2, 4]]);
    assert_eq!(s.rank(), 1);
    let null = s.nullspace();
    assert_eq!(null.len(), 1);
    assert_eq!(s.matvec(&null[0]).unwrap(), qv(&[0, 0]));
}

#[test]
fn refusal_types() {
    let r = Refused::new(RefusalCode::CertificateMismatch, "Tampered");
    assert_eq!(r.code, RefusalCode::CertificateMismatch);
    assert_eq!(r.code.as_str(), "CERTIFICATE_MISMATCH");
}

#[test]
fn sha256_known_vectors() {
    assert_eq!(sha256_hex(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    assert_eq!(sha256_hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
}

#[test]
fn po_receipts_verify_lean_receipt_file() {
    let root = repo_root();
    let rec = root.join("dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_dual_witness_zero_gap_verification.json");
    let data = verify_lean_receipt_file(&rec, &root, false).expect("receipt verifies");
    assert_eq!(data.get("verified"), Some(&Json::Bool(true)));
}

#[test]
fn concrete_two_site_hamiltonian_model() {
    let h = m(&[&[0, 1], &[-1, 0]]);
    let rho0 = m(&[&[13, 0], &[0, -13]]);
    assert!(!matrix_commutator(&h, &rho0).unwrap().is_zero());
    assert!(!matrix_double_commutator(&h, &rho0).unwrap().is_zero());

    let model = build_concrete_two_site_hamiltonian_model();
    let c = certify_hamiltonian_short_time_defect(&model, &q(1)).unwrap();
    assert_eq!(c.initial_defect_rate, q(52));
    assert_eq!(c.correlation_second_deriv_norm, q(48));
    assert_eq!(c.remainder_norm, q(24));
    assert_eq!(c.scalar_remainder_shift, q(-24));
    assert_eq!(c.trace_defect, q(28));
    assert_eq!(c.lower_bound, q(28));
    assert!(c.positive_window);
}

fn with(model: &HamiltonianTraceDefectModel, ab: Option<RationalMatrix>, r2: Option<RationalMatrix>) -> HamiltonianTraceDefectModel {
    HamiltonianTraceDefectModel::new(
        model.g.clone(),
        model.v1.clone(),
        ab.unwrap_or_else(|| model.rho_ab_ddot.clone()),
        model.rho_a_ddot.clone(),
        model.rho_b_ddot.clone(),
        model.cross_dot_ab.clone(),
        r2.unwrap_or_else(|| model.r2_base.clone()),
    )
    .unwrap()
}

#[test]
fn short_time_defect_rejects_violated_bounds() {
    let model = build_concrete_two_site_hamiltonian_model();
    assert_eq!(certify_hamiltonian_short_time_defect(&model, &q(-1)).unwrap_err().code, RefusalCode::InvalidInput);
    let bad_ab = with(&model, Some(m(&[&[0, 13], &[12, 0]])), None);
    assert_eq!(certify_hamiltonian_short_time_defect(&bad_ab, &q(1)).unwrap_err().code, RefusalCode::ScopeViolation);
    let bad_r2 = with(&model, None, Some(m(&[&[0, 13], &[12, 0]])));
    assert_eq!(certify_hamiltonian_short_time_defect(&bad_r2, &q(1)).unwrap_err().code, RefusalCode::CertificateMismatch);
}

#[test]
fn kronecker_and_partial_trace_4x4() {
    let p0 = m(&[&[1, 0], &[0, 0]]);
    let rho = matrix_kron(&p0, &p0);
    assert_eq!((rho.rows, rho.cols), (4, 4));
    assert_eq!(matrix_trace(&p0).unwrap(), q(1));
    assert_eq!(matrix_trace(&rho).unwrap(), q(1));
    assert_eq!(partial_trace_b(&rho).unwrap(), p0);
    assert_eq!(partial_trace_a(&rho).unwrap(), p0);
    assert_eq!(product_retract_4x4(&rho).unwrap(), rho);
    assert_eq!(correlation_defect_op_4x4(&rho).unwrap(), RationalMatrix::zeros(4, 4));

    let model = build_concrete_4x4_two_qubit_hamiltonian_model();
    assert!(!model.v1.is_zero());
    assert_eq!(partial_trace_a(&model.v1).unwrap(), RationalMatrix::zeros(2, 2));
    assert_eq!(partial_trace_b(&model.v1).unwrap(), RationalMatrix::zeros(2, 2));
    let c = certify_hamiltonian_short_time_defect(&model, &q(1)).unwrap();
    assert_eq!(c.initial_defect_rate, q(52));
    assert_eq!(c.correlation_second_deriv_norm, q(48));
    assert_eq!(c.remainder_norm, q(24));
    assert_eq!(c.scalar_remainder_shift, q(-24));
    assert_eq!(c.trace_defect, q(28));
    assert_eq!(c.lower_bound, q(28));
    assert!(c.positive_window);
}

#[test]
fn nsite_partial_trace_and_graph_degree_factor() {
    let r0 = m(&[&[1, 0], &[0, 0]]);
    let r1 = m(&[&[0, 0], &[0, 1]]);
    let r2 = m(&[&[1, 2], &[3, 0]]);
    let r3 = m(&[&[2, -1], &[0, -1]]);
    let three = matrix_kron_n(&[r0.clone(), r1.clone(), r2.clone()]).unwrap();
    assert_eq!((three.rows, three.cols), (8, 8));
    assert_eq!(partial_trace_except_pair(&three, 3, 0, 1).unwrap(), matrix_kron(&r0, &r1));
    assert_eq!(partial_trace_except_pair(&three, 3, 0, 2).unwrap(), matrix_kron(&r0, &r2));
    assert_eq!(partial_trace_except_pair(&three, 3, 1, 2).unwrap(), matrix_kron(&r1, &r2));

    let rs = [r0, r1, r2, r3];
    let four = matrix_kron_n(&rs).unwrap();
    assert_eq!((four.rows, four.cols), (16, 16));
    for i in 0..4 {
        for j in i + 1..4 {
            let red = partial_trace_except_pair(&four, 4, i, j).unwrap();
            assert_eq!(red, matrix_kron(&rs[i], &rs[j]));
            assert!(correlation_defect_op_4x4(&red).unwrap().is_zero());
        }
    }

    let h23 = m(&[&[0, 0, 0, 5], &[0, 0, 0, 0], &[0, 0, 0, 0], &[-5, 0, 0, 0]]);
    let h23_4 = embed_two_site_operator(&h23, 4, 2, 3).unwrap();
    let comm = matrix_commutator(&h23_4, &four).unwrap();
    assert!(!comm.is_zero());
    assert!(partial_trace_except_pair(&comm, 4, 0, 1).unwrap().is_zero());

    let tri = [(0, 1), (1, 2), (0, 2)];
    assert_eq!(vertex_degree(&tri, 0), 2);
    assert_eq!(vertex_degree(&tri, 1), 2);
    assert_eq!(edge_degree(&tri, (0, 1)).unwrap(), 2);
    assert_eq!(graph_degree_factor(&tri, (0, 1)).unwrap(), 4);
    let four_e = [(0, 1), (0, 2), (0, 3), (1, 2)];
    assert_eq!(vertex_degree(&four_e, 0), 3);
    assert_eq!(vertex_degree(&four_e, 1), 2);
    assert_eq!(edge_degree(&four_e, (0, 1)).unwrap(), 3);
    assert_eq!(graph_degree_factor(&four_e, (0, 1)).unwrap(), 6);

    let model = build_concrete_8x8_multi_edge_lattice_model();
    let c = certify_hamiltonian_short_time_defect(&model, &q(1)).unwrap();
    assert_eq!(c.initial_defect_rate, q(52));
    assert_eq!(c.trace_defect, q(28));
    assert_eq!(c.lower_bound, q(28));
    assert!(c.positive_window);
}

#[test]
fn multi_edge_sum_matches_individual_embeddings() {
    let h = m(&[&[0, 0, 0, 26], &[0, 0, 0, 0], &[0, 0, 0, 0], &[-26, 0, 0, 0]]);
    let mut terms = BTreeMap::new();
    terms.insert((0, 1), h.clone());
    terms.insert((1, 2), h.clone());
    let sum = multi_edge_hamiltonian_sum(&terms, 3).unwrap();
    let expect = embed_two_site_operator(&h, 3, 0, 1)
        .unwrap()
        .add(&embed_two_site_operator(&h, 3, 1, 2).unwrap())
        .unwrap();
    assert_eq!(sum, expect);
}

// ---------------------------------------------------------- po.caqd ----

#[test]
fn quantum_cluster_init() {
    let c = QuantumCluster::new(vec![0, 1], BigUint::from(4u32)).unwrap();
    assert_eq!(c.sites(), &[0, 1]);
    assert_eq!(c.dim(), &BigUint::from(4u32));
    assert!(QuantumCluster::new(vec![1, 0], BigUint::from(4u32)).unwrap_err().message.contains("strictly sorted"));
}

#[test]
fn piecewise_linear_quadrature() {
    let times = vec![q(0), qr(1, 2), q(1)];
    let rates = vec![qv(&[0, 0]), qv(&[1, 1]), qv(&[2, 2])];
    assert_eq!(trapezoidal_defect_bound(&rates, &times, &q(3)).unwrap(), q(12));
}

pub fn cluster(sites: &[i64], dim: u32) -> QuantumCluster {
    QuantumCluster::new(sites.to_vec(), BigUint::from(dim)).unwrap()
}

#[test]
fn adaptive_cluster_merge() {
    let cs = [cluster(&[0], 2), cluster(&[1], 2), cluster(&[2], 2)];
    let defects = [((0, 1), qr(3, 4)), ((1, 2), qr(1, 4))];
    let merged = adapt_cluster_partition(&cs, &defects, &qr(1, 2));
    assert_eq!(merged.len(), 2);
    assert_eq!(merged[0].sites(), &[0, 1]);
    assert_eq!(merged[0].dim(), &BigUint::from(4u32));
    assert_eq!(merged[1].sites(), &[2]);
    assert_eq!(merged[1].dim(), &BigUint::from(2u32));
}

// ---------------------------------------------------- po.simplicial ----

#[test]
fn simplicial_complex_creation() {
    let tri = SimplicialComplex::triangle();
    assert_eq!(tri.simplices_of_dim(0).len(), 3);
    assert_eq!(tri.simplices_of_dim(1).len(), 3);
    assert_eq!(tri.simplices_of_dim(2).len(), 1);
    assert_eq!(tri.max_dim(), 2);
    let e = SimplicialComplex::new(vec![vec![0, 1]]).unwrap_err();
    assert!(e.message.contains("downward closure violation"));
}

#[test]
fn boundary_matrix_dimensions() {
    let tri = SimplicialComplex::triangle();
    let b1 = tri.boundary_matrix(1);
    assert_eq!((b1.rows, b1.cols), (3, 3));
    let b2 = tri.boundary_matrix(2);
    assert_eq!((b2.rows, b2.cols), (3, 1));
}

#[test]
fn nilpotence_d_squared_zero() {
    let tri = SimplicialComplex::triangle();
    assert!(tri.check_nilpotence(1));
    assert!(tri.check_nilpotence(2));
    let tet = SimplicialComplex::tetrahedron();
    for k in 1..=3 {
        assert!(tet.check_nilpotence(k));
    }
}

#[test]
fn combinatorial_laplacian() {
    let tri = SimplicialComplex::triangle();
    let l0 = tri.laplacian(0);
    assert_eq!((l0.rows, l0.cols), (3, 3));
    assert_eq!(l0.nullspace().len(), 1);
    let l1 = tri.laplacian(1);
    assert_eq!((l1.rows, l1.cols), (3, 3));
    assert_eq!(l1.nullspace().len(), 0);
    // Unfilled triangle: one independent 1-cycle, so ker Δ_1 has dimension 1.
    assert_eq!(SimplicialComplex::unfilled_triangle().laplacian(1).nullspace().len(), 1);
}

// ------------------------------------------------ po.dual_certifier ----

#[test]
fn exact_simplex_standard_lp() {
    let sol = solve_exact_l1_lp(&[qv(&[1]), qv(&[1])], &qv(&[2, 0]), None, DEFAULT_MAX_ITER).unwrap();
    assert_eq!(sol.primal_value, q(2));
    assert_eq!(sol.dual_value, q(2));
    assert_eq!(sol.gamma.len(), 1);
    assert_eq!(sol.y.len(), 2);
}

#[test]
fn degree1_dual_witness_triangle() {
    let tri = SimplicialComplex::unfilled_triangle();
    let d0 = tri.coboundary_matrix(0);
    let h = qv(&[1, 1, -1]);
    let cert = solve_projection_obstruction(&d0, &h, None).unwrap();
    assert!(cert.is_zero_gap);
    assert!(cert.duality_gap.is_zero());
    assert!(cert.is_cocycle_certified);
    assert!(cert.is_subgradient_certified);
    verify_dual_witness_certificate(&cert, &d0, &h).unwrap();
}

#[test]
fn diagnostic_trichotomy_classification() {
    let tri = SimplicialComplex::triangle();
    let d0 = tri.coboundary_matrix(0);
    let d1 = tri.coboundary_matrix(1);
    let exact_h = d0.matvec(&qv(&[1, 2, 0])).unwrap();
    let ce = solve_projection_obstruction(&d0, &exact_h, None).unwrap();
    assert_eq!(classify_diagnostic_trichotomy(&ce, &d1).unwrap(), DiagnosticTrichotomy::ExactClass);

    let unf = SimplicialComplex::unfilled_triangle();
    let d0u = unf.coboundary_matrix(0);
    let d1u = unf.coboundary_matrix(1);
    assert_eq!((d1u.rows, d1u.cols), (0, 3));
    let cc = solve_projection_obstruction(&d0u, &qv(&[1, 1, -1]), None).unwrap();
    assert_eq!(classify_diagnostic_trichotomy(&cc, &d1u).unwrap(), DiagnosticTrichotomy::ClosedResidual);
}

#[test]
fn diagnostic_trichotomy_active_closure_failure() {
    // Not in the Python tests: on the filled triangle the cochain (1,0,0) is
    // not closed (d1 of it is non-zero), so the residual is not closed either.
    let tri = SimplicialComplex::triangle();
    let d0 = tri.coboundary_matrix(0);
    let d1 = tri.coboundary_matrix(1);
    let c = solve_projection_obstruction(&d0, &qv(&[1, 0, 0]), None).unwrap();
    assert!(c.primal_value.is_positive());
    assert_eq!(
        classify_diagnostic_trichotomy(&c, &d1).unwrap(),
        DiagnosticTrichotomy::ActiveClosureFailure
    );
    // A d_next of the wrong width is refused.
    assert!(classify_diagnostic_trichotomy(&c, &RationalMatrix::zeros(1, 2)).is_err());
}

// ------------------------------------------------- po.covering_edge ----

#[test]
fn poset_covering_relation() {
    let d = FinitePoset::diamond();
    assert_eq!(d.nodes().len(), 4);
    assert_eq!(d.covering_edges().len(), 4);
    let chains = d.chains_between("0", "3").unwrap();
    assert_eq!(chains.len(), 2);
    let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    assert!(chains.contains(&s(&["0", "1", "3"])));
    assert!(chains.contains(&s(&["0", "2", "3"])));
    assert!(d.chains_between("0", "9").is_err());
}

#[test]
fn alternating_four_term_sum() {
    assert_eq!(compute_operator_cocycle_bianchi(&[q(1), q(3), q(3), q(1)]), q(0));
    assert_eq!(compute_operator_cocycle_bianchi(&[q(1), q(0), q(0), q(0)]), q(1));
}

#[test]
fn prime002_router_budget() {
    assert_eq!(evaluate_prime002_budget(&q(2), &q(5), "agent_A", "agent_B").unwrap(), q(2));
    let e = evaluate_prime002_budget(&q(6), &q(5), "agent_A", "agent_B").unwrap_err();
    assert_eq!(e.code.as_str(), "BUDGET_EXHAUSTED");
    let e = evaluate_prime002_budget(&q(1), &q(5), "agent_A", "agent_A").unwrap_err();
    assert_eq!(e.code.as_str(), "NO_RULE");
    assert_eq!(evaluate_prime002_budget(&q(1), &q(5), " ", "b").unwrap_err().code, RefusalCode::InvalidInput);
}

#[test]
fn eval_auth_factorization_obstruction() {
    let r = verify_eval_auth_factorization_obstruction().unwrap();
    assert!(!r.model_a_joint_close);
    assert!(!r.model_b_joint_close);
    assert!(r.model_c_joint_close);
    assert!(r.auth_split_obstructs);
    assert!(r.eval_split_obstructs);
}

// --------------------------------------------------- po.higher_cell ----

#[test]
fn higher_cell_single_site() {
    let s = HigherCellOperatorSpace::new(1, vec![4], None).unwrap();
    assert_eq!(s.k(), 1);
    assert_eq!((s.tangent_dim(), s.normal_dim(), s.total_dim()), (4, 0, 4));
    assert_eq!(s.tangent_projector(), RationalMatrix::identity(4));
    assert_eq!(s.normal_projector(), RationalMatrix::zeros(4, 4));
    let v = qv(&[1, 2, 3, 4]);
    assert_eq!(s.project_tangent(&v).unwrap(), v);
    assert_eq!(s.project_normal(&v).unwrap(), qv(&[0, 0, 0, 0]));
    assert!(s.is_1_local_annihilated(0, &v).unwrap());
}

#[test]
fn higher_cell_custom_pair_dims() {
    let pairs: BTreeMap<_, _> = [((0, 1), 2), ((0, 2), 3), ((1, 2), 1)].into_iter().collect();
    let s = HigherCellOperatorSpace::new(3, vec![2, 2, 2], Some(pairs)).unwrap();
    assert_eq!((s.tangent_dim(), s.normal_dim(), s.total_dim()), (6, 6, 12));
    assert_eq!(s.pair_dim(0, 1).unwrap(), 2);
    assert_eq!(s.pair_dim(0, 2).unwrap(), 3);
    assert_eq!(s.pair_dim(1, 2).unwrap(), 1);
}

#[test]
fn higher_cell_validation_errors() {
    let msg = |r: Result<HigherCellOperatorSpace, Refused>| r.unwrap_err().message;
    assert!(msg(HigherCellOperatorSpace::new(0, vec![], None)).contains("at least 1 site"));
    assert!(msg(HigherCellOperatorSpace::new(2, vec![2], None)).contains("count"));
    assert!(msg(HigherCellOperatorSpace::new(2, vec![2, 0], None)).contains("Site dimension must be >= 1"));
    let bad: BTreeMap<_, _> = [((0, 2), 1)].into_iter().collect();
    assert!(msg(HigherCellOperatorSpace::new(2, vec![2, 2], Some(bad))).contains("Invalid pair indices"));
    let s = HigherCellOperatorSpace::new(2, vec![2, 3], None).unwrap();
    assert!(s.site_offset(2).unwrap_err().message.contains("Site 2 out of bounds"));
    assert!(s.pair_offset(1, 0).unwrap_err().message.contains("out of bounds"));
    assert!(s.project_tangent(&qv(&[1])).unwrap_err().message.contains("Vector length"));
}

// ------------------------------------------ po.relational_spacetime ----

#[test]
fn codimension2_bones() {
    let rel = RelationalSpacetimeComplex::new(SimplicialComplex::triangle());
    let bones = rel.codimension_2_bones();
    assert_eq!(bones.len(), 3);
    assert!(bones.contains(&vec![0]));
    let tet = RelationalSpacetimeComplex::new(SimplicialComplex::tetrahedron());
    let tb = tet.codimension_2_bones();
    assert_eq!(tb.len(), 6);
    assert!(tb.contains(&vec![0, 1]));
}

#[test]
fn regge_deficit_angle() {
    let rel = RelationalSpacetimeComplex::new(SimplicialComplex::triangle());
    let angles: BTreeMap<_, _> = [(vec![0, 1, 2], qr(2, 3))].into_iter().collect();
    assert_eq!(rel.evaluate_deficit_holonomy(&[0], &angles, &q(2)), qr(4, 3));
}

#[test]
fn projection_friction_cases() {
    let unf = SimplicialComplex::unfilled_triangle();
    let rel = RelationalSpacetimeComplex::new(unf.clone());
    assert!(rel.projection_friction(&qv(&[1, 1, -1]), None).unwrap().is_positive());
    let exact = unf.coboundary_matrix(0).matvec(&qv(&[2, 5, 1])).unwrap();
    assert_eq!(rel.projection_friction(&exact, None).unwrap(), q(0));
    let tet = RelationalSpacetimeComplex::new(SimplicialComplex::tetrahedron());
    let e = tet.projection_friction(&qv(&[1, 2, 3, 4]), None).unwrap_err();
    assert_eq!(e.code.as_str(), "INVALID_INPUT");
    assert!(e.message.contains("Dimension mismatch"));
}

#[test]
fn su2_plaquette_and_regge_bianchi() {
    let s = verify_su2_plaquette_curvature().unwrap();
    assert!(s.non_abelian);
    assert_eq!(s.commutator_defect, BigInt::from(2));
    assert_eq!(s.flat_defect, BigInt::from(0));
    assert!(s.gauge_invariant);
    assert_eq!(commutator_loop(), Quat::new(-1, 0, 0, 0));
    let r = verify_regge_bianchi_operator_identity(&DEFAULT_REGGE_SAMPLES).unwrap();
    assert!(r.coboundaries.iter().all(Zero::is_zero));
    assert_eq!(r.coboundaries.len(), 5);
}

// ------------------------------------------------ gauge_selection ----

#[test]
fn gs000_axioms_h1_to_h5() {
    let p = check_coord_additivity_axioms(l1_norm, 3).unwrap();
    assert!(p.h1_disjoint_additivity && p.h2_permutation_symmetry && p.h4_homogeneity && p.h5_positivity);
}

#[test]
fn gs001_order_reversal() {
    let perm = vec![qv(&[0, 1]), qv(&[1, 0])];
    let flip = vec![qv(&[-1, 0]), qv(&[0, 1])];
    let cands = vec![qv(&[1, 1]), qv(&[1, 2])];
    assert!(order_reversal_check(&[perm.clone()], &[perm, flip], &cands).unwrap());
}

#[test]
fn gs002_cycle_closed_form() {
    let edges = vec![qv(&[1, 0]), qv(&[0, 1]), qv(&[1, 1])];
    assert_eq!(so_k_cycle_obstruction_norm(&edges, &qv(&[1, 2, 1])).unwrap(), q(8));
}

#[test]
fn gs003_triangle_benchmark() {
    let (p11, p21) = triangle_separation_benchmark().unwrap();
    assert_eq!(p11, q(2));
    assert_eq!(p21, q(2));
    let b = compute_triangle_observer_benchmark().unwrap();
    assert_eq!(b.phi_1_1, q(2));
    assert_eq!(b.phi_2_1_sq, q(2));
    assert_eq!(b.helstrom_trace_distance, q(1));
    assert_eq!(b.equal_prior_success_probability, q(1));
}

#[test]
fn gs003_quantum_trace_distance() {
    assert_eq!(helstrom_trace_distance_qubit(&qv(&[1, 0]), &qv(&[0, 1])).unwrap(), q(1));
    let (s0, s1, s2) = (qv(&[1, 0, 0]), qv(&[0, 1, 0]), qv(&[0, 0, 1]));
    assert_eq!(helstrom_trace_distance(&s0, &s1).unwrap(), q(1));
    assert_eq!(helstrom_trace_distance(&s1, &s2).unwrap(), q(1));
    assert_eq!(helstrom_trace_distance(&s0, &s2).unwrap(), q(1));
    let mixed: Vec<BigRational> = vec![qr(1, 2), qr(1, 2)];
    assert_eq!(helstrom_trace_distance_qubit(&mixed, &mixed).unwrap(), q(0));
    assert_eq!(
        helstrom_trace_distance(&[qr(3, 4), qr(1, 4)], &[qr(1, 4), qr(3, 4)]).unwrap(),
        qr(1, 2)
    );
}
