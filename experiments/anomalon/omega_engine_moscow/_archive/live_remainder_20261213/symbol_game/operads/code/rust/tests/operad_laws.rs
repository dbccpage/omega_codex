use pfp_operads::colours::{Colour, OpError, Polarity, ResidualEffect, Terms};
use pfp_operads::planar::{
    compose_at, eval_tree, eval_tree_with_residual, identity_op, validate_tree, OperadOp,
    PlanarTree,
};
use pfp_operads::ratio::Ratio;
use pfp_operads::resolver::OpResolver;
use pfp_operads::slices::{AgentSlice, SwarmWing};

fn mk_op(id: &str, inputs: Vec<Colour>, output: Colour) -> OperadOp {
    OperadOp::new(
        id,
        inputs,
        output,
        Polarity::Plus,
        ResidualEffect::Contractive,
        SwarmWing::Techne,
        Terms::holds_only(["v0_planar_terms"]),
    )
    .expect("valid op")
}

/// Non-commutative symbolic expression evaluator so any subtle argument
/// reordering or dropped operation immediately breaks equality.
fn eval_expr(op: &OperadOp, args: &[String]) -> Result<String, OpError> {
    Ok(format!("{}({})", op.op_id, args.join(",")))
}

#[test]
fn left_and_right_unit_laws_on_trees_and_evaluator() {
    let f_op = mk_op(
        "compile_verify",
        vec![Colour::Code, Colour::Contract, Colour::Proof],
        Colour::Audit,
    );
    let f = PlanarTree::corolla(f_op).unwrap();
    let id_out = PlanarTree::corolla(identity_op(Colour::Audit)).unwrap();

    // Left unit: id_out o_0 f == f (after normalization AND on value evaluation).
    let left = compose_at(&id_out, 0, &f).unwrap();
    assert_eq!(left.normalize(), f.normalize());
    let vals = vec!["c0".to_string(), "k1".to_string(), "p2".to_string()];
    assert_eq!(
        eval_tree(&left, &vals, &mut eval_expr).unwrap(),
        eval_tree(&f, &vals, &mut eval_expr).unwrap()
    );

    // Right unit at every open leaf slot i in 0..3.
    for i in 0..3 {
        let leaf_c = f.leaves()[i];
        let id_in = PlanarTree::corolla(identity_op(leaf_c)).unwrap();
        let right = compose_at(&f, i, &id_in).unwrap();
        assert_eq!(right.normalize(), f.normalize());
        assert_eq!(
            eval_tree(&right, &vals, &mut eval_expr).unwrap(),
            eval_tree(&f, &vals, &mut eval_expr).unwrap()
        );
    }
}

#[test]
fn spoofed_id_prefix_op_is_not_treated_as_identity() {
    let spoof = mk_op("id_Code", vec![Colour::Code], Colour::Code);
    assert!(!spoof.is_identity);
    let tree = PlanarTree::corolla(spoof).unwrap();
    assert_eq!(tree.op_count(), 1);
    assert_eq!(tree.normalize(), tree);
    let out = eval_tree(&tree, &["x".to_string()], &mut eval_expr).unwrap();
    assert_eq!(out, "id_Code(x)");
}

#[test]
fn sequential_associativity_on_multi_arity_trees_and_evaluator() {
    // f : (State, Code, Contract) -> Paper
    let f = PlanarTree::corolla(mk_op(
        "f",
        vec![Colour::State, Colour::Code, Colour::Contract],
        Colour::Paper,
    ))
    .unwrap();
    // g : (Diagram, Proof) -> Code
    let g = PlanarTree::corolla(mk_op(
        "g",
        vec![Colour::Diagram, Colour::Proof],
        Colour::Code,
    ))
    .unwrap();
    // h : (Audit, Ledger, Receipt) -> Proof
    let h = PlanarTree::corolla(mk_op(
        "h",
        vec![Colour::Audit, Colour::Ledger, Colour::Receipt],
        Colour::Proof,
    ))
    .unwrap();

    // i = 1 (Code slot in f), j = 1 (Proof slot in g), i + j = 2.
    let lhs = compose_at(&compose_at(&f, 1, &g).unwrap(), 2, &h).unwrap();
    let rhs = compose_at(&f, 1, &compose_at(&g, 1, &h).unwrap()).unwrap();
    assert_eq!(lhs, rhs);
    assert_eq!(lhs.tree_digest(), rhs.tree_digest());
    assert_eq!(
        lhs.leaves(),
        vec![
            Colour::State,
            Colour::Diagram,
            Colour::Audit,
            Colour::Ledger,
            Colour::Receipt,
            Colour::Contract,
        ]
    );

    let vals: Vec<String> = ["s", "d", "a", "l", "r", "k"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let v_lhs = eval_tree(&lhs, &vals, &mut eval_expr).unwrap();
    let v_rhs = eval_tree(&rhs, &vals, &mut eval_expr).unwrap();
    assert_eq!(v_lhs, "f(s,g(d,h(a,l,r)),k)");
    assert_eq!(v_lhs, v_rhs);
}

#[test]
fn parallel_associativity_including_nullary_unary_and_binary_inner_ops() {
    let f = PlanarTree::corolla(mk_op(
        "f",
        vec![Colour::Code, Colour::Proof, Colour::Contract],
        Colour::Paper,
    ))
    .unwrap();
    let h = PlanarTree::corolla(mk_op("h", vec![Colour::Ledger, Colour::State], Colour::Contract))
        .unwrap();

    // Case 1: g is nullary (|g| = 0), i = 0 < k = 2 -> k + 0 - 1 = 1.
    let g0 = PlanarTree::corolla(mk_op("g0", vec![], Colour::Code)).unwrap();
    let lhs0 = compose_at(&compose_at(&f, 2, &h).unwrap(), 0, &g0).unwrap();
    let rhs0 = compose_at(&compose_at(&f, 0, &g0).unwrap(), 1, &h).unwrap();
    assert_eq!(lhs0, rhs0);
    let vals0 = vec!["p".to_string(), "l".to_string(), "s".to_string()];
    assert_eq!(
        eval_tree(&lhs0, &vals0, &mut eval_expr).unwrap(),
        eval_tree(&rhs0, &vals0, &mut eval_expr).unwrap()
    );

    // Case 2: g is unary (|g| = 1), i = 0 < k = 2 -> k + 1 - 1 = 2.
    let g1 = PlanarTree::corolla(mk_op("g1", vec![Colour::Diagram], Colour::Code)).unwrap();
    let lhs1 = compose_at(&compose_at(&f, 2, &h).unwrap(), 0, &g1).unwrap();
    let rhs1 = compose_at(&compose_at(&f, 0, &g1).unwrap(), 2, &h).unwrap();
    assert_eq!(lhs1, rhs1);

    // Case 3: g is binary (|g| = 2), i = 0 < k = 2 -> k + 2 - 1 = 3.
    let g2 = PlanarTree::corolla(mk_op(
        "g2",
        vec![Colour::Audit, Colour::Receipt],
        Colour::Code,
    ))
    .unwrap();
    let lhs2 = compose_at(&compose_at(&f, 2, &h).unwrap(), 0, &g2).unwrap();
    let rhs2 = compose_at(&compose_at(&f, 0, &g2).unwrap(), 3, &h).unwrap();
    assert_eq!(lhs2, rhs2);
    let vals2: Vec<String> = ["a", "r", "p", "l", "s"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    assert_eq!(
        eval_tree(&lhs2, &vals2, &mut eval_expr).unwrap(),
        "f(g2(a,r),p,h(l,s))"
    );
    assert_eq!(
        eval_tree(&lhs2, &vals2, &mut eval_expr).unwrap(),
        eval_tree(&rhs2, &vals2, &mut eval_expr).unwrap()
    );
}

#[test]
fn repeated_colours_remain_distinct_and_residuals_accumulate_once() {
    // Two identical Code leaves must get distinct ordered values (fixes legacy dict collision).
    let diff = PlanarTree::corolla(mk_op(
        "diff_code",
        vec![Colour::Code, Colour::Code],
        Colour::Audit,
    ))
    .unwrap();
    let wrap = PlanarTree::corolla(mk_op("seal_receipt", vec![Colour::Audit], Colour::Receipt))
        .unwrap();
    let tree = compose_at(&wrap, 0, &diff).unwrap();
    validate_tree(&tree).unwrap();

    let (val, total_delta) = eval_tree_with_residual(
        &tree,
        &["left.rs".to_string(), "right.rs".to_string()],
        &mut |op, args| {
            let delta = match op.op_id.as_str() {
                "diff_code" => Ratio::new(-1, 4).unwrap(),
                "seal_receipt" => Ratio::new(-1, 2).unwrap(),
                _ => Ratio::ZERO,
            };
            Ok((format!("{}({})", op.op_id, args.join("|")), delta))
        },
    )
    .unwrap();

    assert_eq!(val, "seal_receipt(diff_code(left.rs|right.rs))");
    // Exact sum: -1/4 + -1/2 = -3/4 (outer op residual counted ONCE, never twice).
    assert_eq!(total_delta, Ratio::new(-3, 4).unwrap());
}

#[test]
fn tree_digest_distinguishes_distinct_nested_trees() {
    let a = PlanarTree::corolla(mk_op("a", vec![Colour::Code, Colour::Code], Colour::Code))
        .unwrap();
    let b = PlanarTree::corolla(mk_op("b", vec![Colour::Code, Colour::Code], Colour::Code))
        .unwrap();
    let e = PlanarTree::corolla(mk_op("e", vec![Colour::State], Colour::Code)).unwrap();

    let left_nested = compose_at(&compose_at(&a, 1, &b).unwrap(), 1, &e).unwrap();
    let right_nested = compose_at(&a, 1, &compose_at(&b, 1, &e).unwrap()).unwrap();
    assert_ne!(left_nested, right_nested);
    assert_ne!(left_nested.tree_digest(), right_nested.tree_digest());
}

#[test]
fn slice_confinement_is_closed_under_composition() {
    let slice = AgentSlice::new(
        "techne-builder",
        SwarmWing::Techne,
        ["parse_code".to_string(), "audit_proof".to_string()],
        [Colour::Code, Colour::Proof],
        [Colour::Proof, Colour::Audit],
    );

    let parse = PlanarTree::corolla(mk_op("parse_code", vec![Colour::Code], Colour::Proof))
        .unwrap();
    let audit = PlanarTree::corolla(mk_op("audit_proof", vec![Colour::Proof], Colour::Audit))
        .unwrap();
    slice.check_tree(&parse).unwrap();
    slice.check_tree(&audit).unwrap();

    let composed = compose_at(&audit, 0, &parse).unwrap();
    slice.check_tree(&composed).unwrap();
}

#[test]
fn resolver_identity_shortest_tree_planar_order_and_deterministic_tie_break() {
    let op_a = mk_op("alpha_audit", vec![Colour::Code], Colour::Audit);
    let op_b = mk_op("beta_audit", vec![Colour::Code], Colour::Audit);
    let op_pair = mk_op(
        "pair_receipt",
        vec![Colour::Paper, Colour::Code],
        Colour::Receipt,
    );
    let resolver = OpResolver::new(vec![op_b, op_a, op_pair]).unwrap();

    // Identity resolution: Code -> Code succeeds with structural identity_op(Code).
    let id_tree = resolver.resolve(&[Colour::Code], Colour::Code, 4).unwrap();
    assert_eq!(id_tree.op_count(), 0);
    assert_eq!(id_tree.output_colour(), Colour::Code);
    assert_eq!(id_tree.normalize(), PlanarTree::Leaf(Colour::Code));

    // Deterministic tie-breaking: alpha_audit beats beta_audit by canonical JSON.
    let tied = resolver.resolve(&[Colour::Code], Colour::Audit, 4).unwrap();
    assert_eq!(tied.op_count(), 1);
    assert_eq!(tied.post_order_ops()[0].op_id, "alpha_audit");

    // Planar order preserved: [Paper, Code] -> Receipt succeeds, [Code, Paper] fails!
    let ok_planar = resolver
        .resolve(&[Colour::Paper, Colour::Code], Colour::Receipt, 4)
        .unwrap();
    assert_eq!(ok_planar.leaves(), vec![Colour::Paper, Colour::Code]);
    let bad_order = resolver.resolve(&[Colour::Code, Colour::Paper], Colour::Receipt, 4);
    assert!(bad_order.is_err());
}
