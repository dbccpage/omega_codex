use omega_autop_s2::{self as s2, Invocation, ProblemKind};
use serde_json::json;

#[test]
fn bounded_join_stops_during_construction() {
    let source="profile omega.finite.v1 record R {k:Nat64,n:Nat64} record P {a:Nat64,b:Nat64} fn pairs(a:Relation<R>,b:Relation<R>)->Relation<P> = from l in a join r in b on l.k==r.k select P{a:l.n,b:r.n};";
    let m = s2::compile(source).unwrap();
    let rows: Vec<_> = (0..65).map(|n| json!({"k":0,"n":n})).collect();
    let input = json!({"a":rows,"b":rows}).to_string();
    let e = s2::invoke(&m, Invocation::new("pairs", &input, 0), None).unwrap_err();
    assert_eq!(e.kind, ProblemKind::Stopped);
    assert!(e.reason.contains("row limit"), "{e:?}");
    assert_eq!(e.work.join_pairs, 4097);
    assert!(e.work.relation_rows <= s2::MAX_TOTAL_ROWS);
    assert!(e.work.value_nodes <= s2::MAX_NODES);
    assert!(e.work.steps <= s2::MAX_STEPS);
}

#[test]
fn source_expression_input_and_fuel_limits_are_explicit() {
    assert!(s2::compile(&" ".repeat(s2::MAX_SOURCE + 1))
        .unwrap_err_reason()
        .contains("64 KiB"));
    let deep = format!(
        "profile omega.finite.v1 fn f()->Nat64 = {}1{};",
        "(".repeat(20),
        ")".repeat(20)
    );
    assert!(s2::compile(&deep).is_err());
    let chain = format!(
        "profile omega.finite.v1 fn f()->Nat64 = {};",
        std::iter::repeat_n("1", 1000).collect::<Vec<_>>().join("+")
    );
    assert!(s2::compile(&chain).is_err());
    let m = s2::compile(
        "profile omega.finite.v1 record R {n:Nat64} fn f(a:Relation<R>)->Relation<R> = a;",
    )
    .unwrap();
    let large = json!({"a":(0..4097).map(|n|json!({"n":n})).collect::<Vec<_>>()}).to_string();
    assert!(s2::invoke(&m, Invocation::new("f", &large, 0), None).is_err());
    let input = json!({"a":(0..500).map(|n|json!({"n":n})).collect::<Vec<_>>()}).to_string();
    let mut inv = Invocation::new("f", &input, 0);
    inv.fuel = 5000;
    let e = s2::invoke(&m, inv, None).unwrap_err();
    assert_eq!(e.kind, ProblemKind::Stopped);
    assert!(e.work.steps <= 5000);
    let deeply = format!("{{\"a\":{}0{}}}", "[".repeat(30), "]".repeat(30));
    assert_eq!(
        s2::invoke(&m, Invocation::new("f", &deeply, 0), None)
            .unwrap_err()
            .kind,
        ProblemKind::Stopped
    );
    let excess = " ".repeat(s2::MAX_BYTES + 1);
    assert!(s2::Receipt::parse(&excess).is_err());
    assert_eq!(
        s2::invoke(&m, Invocation::new("f", &excess, 0), None)
            .unwrap_err()
            .kind,
        ProblemKind::Stopped
    );
}

// Result<Module,_>::unwrap_err would require the deliberately opaque Module to
// implement Debug; this helper keeps the public module representation private.
trait CompileReason {
    fn unwrap_err_reason(self) -> String;
}
impl CompileReason for s2::Result<s2::Module> {
    fn unwrap_err_reason(self) -> String {
        match self {
            Ok(_) => panic!("accepted invalid source"),
            Err(e) => e.reason,
        }
    }
}

#[test]
fn sharing_does_not_evade_value_depth_or_serialization_fuel() {
    let mut src = "profile omega.finite.v1 record R0 {n:Nat64}\n".to_string();
    // Types themselves are bounded even if sharing would make their physical
    // representation small. Large immutable DAGs cannot expand without fuel.
    for i in 1..17 {
        src.push_str(&format!("record R{i} {{x:R{},y:R{}}}\n", i - 1, i - 1));
    }
    assert!(s2::compile(&src).is_err());
    let m=s2::compile("profile omega.finite.v1 record R {n:Nat64} record D {a:Relation<R>,b:Relation<R>,c:Relation<R>,d:Relation<R>} fn dup(x:Relation<R>)->D = D{a:x,b:x,c:x,d:x};").unwrap();
    let input = json!({"x":(0..1000).map(|n|json!({"n":n})).collect::<Vec<_>>()}).to_string();
    let inv = Invocation {
        entry: "dup",
        input_json: &input,
        request_id: 0,
        fuel: 100_000,
    };
    let e = s2::invoke(&m, inv, None).unwrap_err();
    assert_eq!(e.kind, ProblemKind::Stopped);
    assert!(e.work.steps <= inv.fuel);
    assert!(e.work.value_nodes <= s2::MAX_NODES);
}

#[test]
fn cumulative_rows_json_nodes_and_output_bytes_are_bounded() {
    let m=s2::compile("profile omega.finite.v1 record R {n:Nat64} fn copies(x:Relation<R>)->Relation<R> = let a = union(x,x) in let b = union(a,a) in let c = union(b,b) in union(c,c);").unwrap();
    let input = json!({"x":(0..4096).map(|n|json!({"n":n})).collect::<Vec<_>>()}).to_string();
    let e = s2::invoke(&m, Invocation::new("copies", &input, 0), None).unwrap_err();
    assert_eq!(e.kind, ProblemKind::Stopped);
    assert_eq!(e.reason, "total relation row limit");
    assert_eq!(e.work.relation_rows, s2::MAX_TOTAL_ROWS);
    let heading = (0..16)
        .map(|i| format!("f{i}:Nat64"))
        .collect::<Vec<_>>()
        .join(",");
    let m = s2::compile(&format!(
        "profile omega.finite.v1 record R {{{heading}}} fn f(x:Relation<R>)->Nat64 = count(x);"
    ))
    .unwrap();
    let row: serde_json::Map<String, serde_json::Value> =
        (0..16).map(|i| (format!("f{i}"), json!(0))).collect();
    let input = json!({"x":vec![row;4096]}).to_string();
    let e = s2::invoke(&m, Invocation::new("f", &input, 0), None).unwrap_err();
    assert_eq!(e.kind, ProblemKind::Stopped);
    assert!(e.reason.contains("node limit"));
    assert!(e.work.value_nodes <= s2::MAX_NODES);
    let m = s2::compile("profile omega.finite.v1 fn f()->Nat64 = 0;").unwrap();
    let r = s2::invoke(&m, Invocation::new("f", "{}", 0), None).unwrap();
    let mut body = r.body;
    body.outcome = s2::RunOutcome::Evaluated {
        value: serde_json::value::RawValue::from_string(format!(
            "\"{}\"",
            "x".repeat(s2::MAX_BYTES)
        ))
        .unwrap(),
    };
    assert_eq!(
        s2::Receipt::seal(body).unwrap_err().kind,
        ProblemKind::Stopped
    );
}
