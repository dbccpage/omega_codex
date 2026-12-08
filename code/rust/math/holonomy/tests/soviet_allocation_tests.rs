//! Soviet allocation discipline and hash determinism tests for engine_holonomy.
//!
//! AuthorityEffect: None.
//! Governing Rule: RULE[user_global] (Fallible allocation, try_reserve_exact, zero panics).

use engine_holonomy::prelude::*;
use engine_kernel::resource_limits::OperationLimits;

#[test]
fn test_exceed_max_vertices_refusal() {
    let limits = OperationLimits {
        max_vertices: 2,
        ..OperationLimits::holonomy()
    };
    let mut complex = CellComplex::new(limits);
    complex.add_vertex("v0").unwrap();
    complex.add_vertex("v1").unwrap();

    let res = complex.add_vertex("v2");
    assert!(matches!(res, Err(HolonomyError::AllocationFailure { .. })));
}

#[test]
fn test_exceed_max_edges_refusal() {
    let limits = OperationLimits {
        max_edges: 1,
        ..OperationLimits::holonomy()
    };
    let mut complex = CellComplex::new(limits);
    complex.add_vertex("v0").unwrap();
    complex.add_vertex("v1").unwrap();
    complex.add_vertex("v2").unwrap();

    complex.add_edge("v0", "v1").unwrap();
    let res = complex.add_edge("v1", "v2");
    assert!(matches!(res, Err(HolonomyError::AllocationFailure { .. })));
}

#[test]
fn test_exceed_max_dimension_refusal() {
    let limits = OperationLimits {
        max_dimension: 2,
        ..OperationLimits::holonomy()
    };
    let res = RationalMatrix::identity(3, &limits);
    assert!(matches!(res, Err(HolonomyError::DimensionMismatch { .. })));
}

#[test]
fn test_exceed_max_path_length_refusal() {
    let limits = OperationLimits {
        max_path_length: 3,
        ..OperationLimits::holonomy()
    };
    let mut conn = Connection::new(2, limits);
    let id2 = RationalMatrix::try_identity(2).unwrap();
    conn.set_connection("v0", "v1", id2.clone()).unwrap();
    conn.set_connection("v1", "v2", id2.clone()).unwrap();
    conn.set_connection("v2", "v3", id2.clone()).unwrap();
    conn.set_connection("v3", "v0", id2).unwrap();

    let long_path = vec![
        "v0".to_string(),
        "v1".to_string(),
        "v2".to_string(),
        "v3".to_string(),
    ];
    let res = compute_path_holonomy(&conn, &long_path);
    assert!(matches!(res, Err(HolonomyError::PathLengthExceeded { .. })));
}

#[test]
fn test_sha256_content_hash_determinism_under_permutation() {
    let limits = OperationLimits::holonomy();

    // Order 1: v0, v1, v2
    let mut c1 = CellComplex::new(limits);
    c1.add_vertex("v0").unwrap();
    c1.add_vertex("v1").unwrap();
    c1.add_vertex("v2").unwrap();
    c1.add_edge("v0", "v1").unwrap();
    c1.add_edge("v1", "v2").unwrap();

    // Order 2: v2, v0, v1
    let mut c2 = CellComplex::new(limits);
    c2.add_vertex("v2").unwrap();
    c2.add_vertex("v0").unwrap();
    c2.add_vertex("v1").unwrap();
    c2.add_edge("v1", "v2").unwrap();
    c2.add_edge("v0", "v1").unwrap();

    assert_eq!(
        c1.content_hash(),
        c2.content_hash(),
        "SHA-256 state hash must be identical regardless of insertion order"
    );
}

#[test]
fn test_zero_float_static_verification() {
    // Scan source files of crate for any occurrence of f32 or f64
    let src_files = [
        include_str!("../lib.rs"),
        include_str!("../error.rs"),
        include_str!("../matrix.rs"),
        include_str!("../matrix2.rs"),
        include_str!("../graph.rs"),
        include_str!("../connection.rs"),
        include_str!("../holonomy.rs"),
        include_str!("../laplacian.rs"),
        include_str!("../curvature.rs"),
        include_str!("../functional_graph.rs"),
        include_str!("../gauge_fixing.rs"),
        include_str!("../gauge_quotient.rs"),
        include_str!("../signed_transport.rs"),
    ];

    for (idx, src) in src_files.iter().enumerate() {
        assert!(
            !src.contains("f32"),
            "Zero-Float Law violation: found f32 in module index {idx}"
        );
        assert!(
            !src.contains("f64"),
            "Zero-Float Law violation: found f64 in module index {idx}"
        );
    }
}
