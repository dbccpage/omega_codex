use omega_autop_s2::{self as s2, Invocation, ProblemKind, RunOutcome, Verification};
use serde_json::{json, Value};
const REL: &str = include_str!("../examples/relations.autop");
const DEMO: &str = include_str!("../examples/resolve.autop");
fn evaluated(m: &s2::Module, entry: &str, input: Value) -> Value {
    let input = input.to_string();
    let inv = Invocation::new(entry, &input, 41);
    let r = s2::invoke(m, inv, None).unwrap();
    assert_eq!(
        s2::verify(m, inv, &r, None).unwrap(),
        Verification::EvaluationReplayed
    );
    let RunOutcome::Evaluated { value } = r.body.outcome else {
        panic!("expected ordinary evaluation")
    };
    serde_json::from_str(value.get()).unwrap()
}
fn rows(mask: u8) -> Value {
    Value::Array(
        (0..4)
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| json!({"x":i/2,"y":i%2}))
            .collect(),
    )
}
fn sorted_rows(v: Value) -> std::collections::BTreeSet<String> {
    v.as_array().unwrap().iter().map(Value::to_string).collect()
}

#[test]
fn exhaustive_independent_set_oracle() {
    let m = s2::compile(REL).unwrap();
    let mut single = 0;
    let mut pairs = 0;
    for a in 0u8..16 {
        let input = json!({"a":rows(a)});
        let select: Value = Value::Array(
            (0..4)
                .filter(|i| a & (1 << i) != 0 && i / 2 == 1)
                .map(|i| json!({"x":i/2,"y":i%2}))
                .collect(),
        );
        assert_eq!(
            sorted_rows(evaluated(&m, "selection", input.clone())),
            sorted_rows(select)
        );
        let projection: std::collections::BTreeSet<_> = (0..4)
            .filter(|i| a & (1 << i) != 0)
            .map(|i| json!({"x":i/2}).to_string())
            .collect();
        assert_eq!(
            sorted_rows(evaluated(&m, "projection", input.clone())),
            projection
        );
        let first = (0..4)
            .filter(|i| a & (1 << i) != 0)
            .min_by_key(|i| (i % 2, i / 2));
        assert_eq!(
            evaluated(&m, "stats", input),
            json!({"count":a.count_ones(),"sum":(0..4).filter(|i|a&(1<<i)!=0).map(|i|i%2).sum::<u32>(),"first":first.map(|i|json!({"some":{"x":i/2,"y":i%2}})).unwrap_or(json!({"none":true}))})
        );
        single += 1;
        for b in 0u8..16 {
            let input = json!({"a":rows(a),"b":rows(b)});
            assert_eq!(
                sorted_rows(evaluated(&m, "united", input.clone())),
                sorted_rows(rows(a | b))
            );
            let mut expected = std::collections::BTreeSet::new();
            for i in 0..4 {
                for j in 0..4 {
                    if a & (1 << i) != 0 && b & (1 << j) != 0 && i / 2 == j / 2 {
                        expected.insert(json!({"x":i/2,"left":i%2,"right":j%2}).to_string());
                    }
                }
            }
            assert_eq!(sorted_rows(evaluated(&m, "joined", input)), expected);
            pairs += 1;
        }
    }
    assert_eq!((single, pairs), (16, 256));
}

#[test]
fn sets_keys_empty_ties_and_permutations() {
    let m = s2::compile(REL).unwrap();
    let original = json!({"a":[{"x":1,"y":2},{"x":0,"y":2},{"x":1,"y":2}]});
    let permuted = json!({"a":[{"y":2,"x":0},{"y":2,"x":1}]});
    assert_eq!(
        evaluated(&m, "stats", original.clone()),
        evaluated(&m, "stats", permuted)
    );
    assert_eq!(
        evaluated(&m, "stats", json!({"a":[]})),
        json!({"count":0,"sum":0,"first":{"none":true}})
    );
    assert_eq!(
        evaluated(&m, "defaults", json!({"a":[]})),
        json!({"x":0,"y":0})
    );
    assert_eq!(
        evaluated(&m, "keyed", json!({"a":[{"x":0,"y":1},{"x":0,"y":1}]})),
        json!([{"x":0,"y":1}])
    );
    for entry in ["keyed", "keyed_return"] {
        let input = json!({"a":[{"x":0,"y":1},{"x":0,"y":2}]}).to_string();
        let e = s2::invoke(&m, Invocation::new(entry, &input, 0), None).unwrap_err();
        assert_eq!(e.kind, ProblemKind::Refused);
        assert!(e.reason.contains("key"));
    }
    let input = original.to_string();
    assert!(
        s2::invoke(&m, Invocation::new("ambiguous", &input, 0), None)
            .unwrap_err()
            .reason
            .contains("key")
    );
    let input = json!({"a":[{"x":0,"y":u64::MAX},{"x":1,"y":1}]}).to_string();
    assert_eq!(
        s2::invoke(&m, Invocation::new("stats", &input, 0), None)
            .unwrap_err()
            .kind,
        ProblemKind::Stopped
    );
}

#[test]
fn methods_desugar_and_entity_equality_is_not_id_equality() {
    let m = s2::compile(DEMO).unwrap();
    let mut cases = 0;
    for id in 0..4 {
        for other in 0..4 {
            for version in 0..2 {
                let input = json!({"b":{"id":id,"version":version,"outer":8,"editable":5},"o":{"board":other,"instrument":"chord","price":2}});
                for entry in ["receiver_call", "static_call", "accepts_explicit"] {
                    assert_eq!(evaluated(&m, entry, input.clone()), json!(id == other));
                }
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 32);
    let m=s2::compile("profile omega.finite.v1 entity User {id:Id<User>,version:Nat64,active:Bool} record Equality {id:Bool,snapshot:Bool} fn eq(a:User,b:User)->Equality = Equality{id:a.id==b.id,snapshot:a==b};").unwrap();
    assert_eq!(
        evaluated(
            &m,
            "eq",
            json!({"a":{"id":1,"version":2,"active":true},"b":{"id":1,"version":3,"active":true}})
        ),
        json!({"id":true,"snapshot":false})
    );
    let bad="profile omega.finite.v1 entity A {id:Id<A>,version:Nat64} entity B {id:Id<B>,version:Nat64} fn eq(a:A,b:B)->Bool = a.id==b.id;";
    assert!(s2::compile(bad).is_err());
}

#[test]
fn exact_scalars_options_and_checked_arithmetic() {
    let src="profile omega.finite.v1 enum Color {red,blue} record R {n:Nat64,flag:Bool,color:Color} fn make(n:Nat64)->R = let x = n*2 in R {n:x+1,flag:!false&&true,color:Color.blue}; fn option()->Bool = is_some(some(1)); fn subtract(n:Nat64)->Nat64 = n-1; fn same()->Bool = {x:1,y:2}=={y:2,x:1};";
    let m = s2::compile(src).unwrap();
    assert_eq!(
        evaluated(&m, "make", json!({"n":5})),
        json!({"n":11,"flag":true,"color":"blue"})
    );
    assert_eq!(evaluated(&m, "option", json!({})), json!(true));
    assert_eq!(evaluated(&m, "same", json!({})), json!(true));
    assert_eq!(
        s2::invoke(&m, Invocation::new("subtract", "{\"n\":0}", 0), None)
            .unwrap_err()
            .kind,
        ProblemKind::Stopped
    );
    let input = json!({"n":u64::MAX}).to_string();
    assert_eq!(
        s2::invoke(&m, Invocation::new("make", &input, 0), None)
            .unwrap_err()
            .kind,
        ProblemKind::Stopped
    );
    for heading in ["x:Nat64,y:Bool", "y:Bool,x:Nat64"] {
        let m = s2::compile(&format!(
            "profile omega.finite.v1 record R {{{heading}}} fn f()->R = R{{y:true,x:2}};"
        ))
        .unwrap();
        assert_eq!(evaluated(&m, "f", json!({})), json!({"x":2,"y":true}));
    }
}

#[test]
fn rejects_malformed_unsupported_and_ill_typed_programs() {
    let bad=[
        "profile omega.c5.v1 fn f()->Nat64=1;",
        "record R{x:Nat64,x:Bool}","record R{x:Missing}","record R{x:R}",
        "record R{x:Nat64} relation Rs:R key(y);","record R{x:Nat64} relation Rs:R key(x,x);",
        "fn f()->Nat64=1; fn f()->Nat64=2;","fn f()->Nat64=missing;","fn f()->Bool=1;",
        "record R{x:Nat64} fn f()->R=R{y:1};","record R{x:Nat64} fn f()->R=R{x:true};",
        "fn f()->Nat64=f();","fn f()->Nat64=g(); fn g()->Nat64=f();",
        "record A{x:Nat64} record B{y:Nat64} fn f(a:Relation<A>,b:Relation<B>)->Relation<A>=union(a,b);",
        "fn f()->Nat64=c5.resolve(1,2,3,4);","fn f(c:ObserveCap)->Nat64=0;",
        "record Fake{cap:ObserveCap}","fn f()->C5Outcome=1;",
        "record R{x:Nat64} fn f(a:Relation<R>)->Relation<R>=from r in a select NULL;",
        "record R{x:Nat64} fn f(a:Relation<R>)->Relation<R>=SELECT ALL FROM a;",
        "record R{x:Nat64} fn f(a:Relation<R>,b:Relation<R>)->Relation<R>=from l in a join r in b on true select l;",
        "record R{x:Nat64} fn f(a:Relation<R>)->Option<R>=choose_min r in a by ();",
    ];
    for suffix in bad {
        // A type-closing > must remain separate from the assignment token;
        // these cases should exercise semantic rejection, not that lexer rule.
        let suffix = suffix.replace(">=", "> =");
        let source = if suffix.starts_with("profile") {
            suffix.to_string()
        } else {
            format!("profile omega.finite.v1 {suffix}")
        };
        assert!(s2::compile(&source).is_err(), "accepted {suffix}");
    }
}

#[test]
fn source_literals_keys_options_and_bit_helpers_share_the_value_model() {
    let source="profile omega.finite.v1 entity Board {id:BoardId,version:Nat64,outer:Bits4,editable:EdgeMask} record R {k:BoardId,b:Bool} fn f()->Relation<R> = set<R>[R{k:id<Board>(4),b:allows(edges(16),Edge.e03)},R{k:id<Board>(4),b:true}]; fn g(x:Option<Nat64>)->Nat64 = unwrap_or(x,9); fn bit()->Bool = bits4(8)==bits4(8);";
    let m = s2::compile(source).unwrap();
    assert_eq!(evaluated(&m, "f", json!({})), json!([{"k":4,"b":true}]));
    assert_eq!(evaluated(&m, "g", json!({"x":{"none":true}})), json!(9));
    assert_eq!(evaluated(&m, "g", json!({"x":{"some":2}})), json!(2));
    assert_eq!(evaluated(&m, "bit", json!({})), json!(true));
    assert!(
        s2::compile("profile omega.finite.v1 fn f()->Nat64 = let x=none<ObserveCap> in 0;")
            .is_err()
    );
    for value in [
        json!({"none":false}),
        json!({"some":2,"none":true}),
        json!(null),
    ] {
        let input = json!({"x":value}).to_string();
        assert!(s2::invoke(&m, Invocation::new("g", &input, 0), None).is_err());
    }
}

#[test]
fn strict_input_no_null_duplicate_keys_coercions_or_extra_fields() {
    let m = s2::compile(REL).unwrap();
    for input in [
        "{\"a\":null}",
        "{\"a\":[],\"a\":[]}",
        "{\"a\":[],\"extra\":0}",
        "{\"a\":[{\"x\":0,\"y\":1,\"z\":2}]}",
        "{\"a\":[{\"x\":0,\"y\":1.0}]}",
        "{\"a\":[{\"x\":0,\"y\":-1}]}",
        "{\"a\":[{\"x\":0,\"y\":\"1\"}]}",
        "{\"a\":[{\"x\":0,\"y\":1,\"y\":2}]}",
    ] {
        assert!(
            s2::invoke(&m, Invocation::new("stats", input, 0), None).is_err(),
            "accepted {input}"
        );
    }
}
