mod s3_support;

use omega_autop_s1 as s1;
use omega_autop_s2::{
    self as s2, formal, BoardSnapshot, FixtureCapability, Invocation, ProblemKind, RunOutcome,
    Verification,
};
use serde_json::{json, Value};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

const REL: &str = include_str!("../examples/relations.autop");
const C5: &str = include_str!("../examples/resolve.autop");
fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap()
        .to_owned()
}
fn rows(mask: u8) -> Value {
    json!((0..4)
        .filter(|i| mask & (1 << i) != 0)
        .map(|i| json!({"x":i/2,"y":i%2}))
        .collect::<Vec<_>>())
}
fn rust_result(m: &s2::Module, entry: &str, input: &str) -> Value {
    match s2::invoke(m, Invocation::new(entry, input, 17), None) {
        Ok(r) => {
            let RunOutcome::Evaluated { value } = r.body.outcome else {
                panic!("ordinary result required")
            };
            json!({"status":"ok","value":serde_json::from_str::<Value>(value.get()).unwrap()})
        }
        Err(e) => json!({"status":match e.kind {ProblemKind::Stopped=>"stopped",_=>"refused"}}),
    }
}
struct Case {
    label: String,
    request: Value,
    expected: Value,
    differs: bool,
}
fn compare(cases: &mut Vec<Case>, m: &s2::Module, entry: &str, input: Value) {
    let input = input.to_string();
    let core = formal::export_entry(m, entry, &input).unwrap_or_else(|e| panic!("{entry}: {e:?}"));
    cases.push(Case {
        label: entry.into(),
        request: core.request(512),
        expected: rust_result(m, entry, &input),
        differs: false,
    });
}
fn literal_cases(cases: &mut Vec<Case>) {
    let source = r#"profile omega.finite.v1
      enum Color {red,blue} record R {n:Nat64,flag:Bool,color:Color}
      fn make(n:Nat64)->R = let x=n*2 in R{n:x+1,flag:!false&&true,color:Color.blue};
      fn sub(n:Nat64)->Nat64=n-1;
      fn short()->Bool=false&&(18446744073709551615+1==0);
      fn short_or()->Bool=true||(18446744073709551615+1==0);
      fn branch()->Nat64=if true then 7 else 18446744073709551615+1;
      fn same()->Bool={x:1,y:2}=={y:2,x:1};
      fn empty()->Option<R> =none<R>;
      fn fallback()->R=unwrap_or(none<R>,R{n:0,flag:false,color:Color.red});
      fn add(x:Nat64,y:Nat64)->Nat64=x+y;
      fn capture(x:Nat64)->Nat64=let y=8 in add(1,add(x,y));
      fn bits(n:Nat64)->Bits4=bits4(n);
      fn mask(n:Nat64)->EdgeMask=edges(n);
      fn is_set()->Bool=is_some(some(R{n:2,flag:true,color:Color.blue}));
    "#;
    let m = s2::compile(source).unwrap();
    for entry in [
        "short", "short_or", "branch", "same", "empty", "fallback", "is_set",
    ] {
        compare(cases, &m, entry, json!({}));
    }
    for (entry, n) in [
        ("make", 5),
        ("make", u64::MAX),
        ("sub", 0),
        ("sub", 1),
        ("sub", u64::MAX),
        ("capture", 5),
        ("bits", 15),
        ("bits", 16),
        ("mask", 31),
        ("mask", 32),
    ] {
        compare(
            cases,
            &m,
            entry,
            if entry == "capture" {
                json!({"x":n})
            } else {
                json!({"n":n})
            },
        );
    }
    let m=s2::compile("profile omega.finite.v1 entity User{id:Id<User>,version:Nat64,active:Bool} record Equal{id:Bool,snapshot:Bool} fn equal(a:User,b:User)->Equal=Equal{id:a.id==b.id,snapshot:a==b};").unwrap();
    compare(
        cases,
        &m,
        "equal",
        json!({"a":{"id":1,"version":1,"active":true},"b":{"id":1,"version":2,"active":true}}),
    );
    let src="profile omega.finite.v1 record R{x:Nat64,y:Nat64} fn sum_order(a:Relation<R>)->Nat64=sum r in a of if r.x==2 then (if bits4(16)==bits4(0) then 0 else 0) else 18446744073709551615; fn min_order(a:Relation<R>)->Option<R> =choose_min r in a by (if r.x==2 then 18446744073709551615+1 else r.y);";
    let m = s2::compile(src).unwrap();
    for e in ["sum_order", "min_order"] {
        compare(
            cases,
            &m,
            e,
            json!({"a":[{"x":0,"y":1},{"x":1,"y":1},{"x":2,"y":0}]}),
        );
    }
    for (expr, status) in [
        (
            json!(["app", ["add"], [["lit", ["bool"], 1], ["lit", ["nat"], 2]]]),
            "refused",
        ),
        (json!(["lit", ["bits"], 16]), "refused"),
        (json!(["var", 0]), "refused"),
        (
            json!([
                "app",
                ["eq"],
                [["lit", ["id", "A"], 0], ["lit", ["id", "B"], 0]]
            ]),
            "refused",
        ),
    ] {
        cases.push(Case {
            label: "invalid core type".into(),
            request: json!({"expr":expr,"check_fuel":512,"eval_fuel":512}),
            expected: json!({"status":status}),
            differs: false,
        });
    }
    cases.push(Case {
        label: "core depth stop".into(),
        request: json!({"expr":["lit",["nat"],1],"check_fuel":512,"eval_fuel":0}),
        expected: json!({"status":"stopped"}),
        differs: false,
    });
}

fn set_cases(cases: &mut Vec<Case>) {
    let m=s2::compile(&format!("{REL}\nfn count_only(a:Relation<Pair>)->Nat64=count(a); fn sum_only(a:Relation<Pair>)->Nat64=sum r in a of r.y; fn first(a:Relation<Pair>)->Option<Pair> =choose_min r in a by (r.y,r.x);")).unwrap();
    // Expression-depth fuel must not accidentally limit flat relation width.
    compare(
        cases,
        &m,
        "count_only",
        json!({"a": (0..513).map(|x| json!({"x":x,"y":0})).collect::<Vec<_>>()}),
    );
    for a in 0..16 {
        for entry in ["selection", "projection", "count_only", "sum_only", "first"] {
            compare(cases, &m, entry, json!({"a":rows(a)}));
        }
        for b in 0..16 {
            for entry in ["united", "joined"] {
                compare(cases, &m, entry, json!({"a":rows(a),"b":rows(b)}));
            }
        }
    }
    for entry in ["keyed", "keyed_return"] {
        for a in [
            json!([]),
            json!([{"x":0,"y":1},{"x":0,"y":1}]),
            json!([{"x":0,"y":1},{"x":0,"y":2}]),
        ] {
            compare(cases, &m, entry, json!({"a":a}));
        }
    }
    for entry in ["projection", "first", "ambiguous", "sum_only"] {
        compare(
            cases,
            &m,
            entry,
            json!({"a":[{"y":2,"x":1},{"x":0,"y":2},{"x":1,"y":2}]}),
        );
    }
    compare(
        cases,
        &m,
        "sum_only",
        json!({"a":[{"x":0,"y":u64::MAX},{"x":1,"y":1}]}),
    );
    // A unique minimum is insufficient: later rows must also have distinct keys.
    compare(
        cases,
        &m,
        "ambiguous",
        json!({"a":[{"x":0,"y":0},{"x":1,"y":1},{"x":2,"y":1}]}),
    );
    let m = s2::compile(C5).unwrap();
    for id in 0..4 {
        for other in 0..4 {
            for version in 0..2 {
                for entry in ["receiver_call", "static_call", "accepts_explicit"] {
                    compare(
                        cases,
                        &m,
                        entry,
                        json!({"b":{"id":id,"version":version,"outer":8,"editable":5},"o":{"board":other,"instrument":"chord","price":2}}),
                    );
                }
            }
        }
    }
}

fn direct_edits(outer: u8, hidden: bool) -> Vec<u8> {
    let word = outer | (u8::from(hidden) << 4);
    let edits: Vec<_> = (0..16u8)
        .map(|labels| {
            [(0, 1), (1, 3), (3, 2), (2, 0), (0, 3)]
                .iter()
                .enumerate()
                .fold(0, |m, (i, (a, b))| {
                    m | ((((labels >> a) ^ (labels >> b) ^ (word >> i)) & 1) << i)
                })
        })
        .collect();
    let min = edits.iter().map(|m| m.count_ones()).min().unwrap();
    let mut edits: Vec<_> = edits
        .into_iter()
        .filter(|m| m.count_ones() == min)
        .collect();
    edits.sort();
    edits.dedup();
    edits
}
fn c5_cases(cases: &mut Vec<Case>) -> usize {
    let m = s2::compile(C5).unwrap();
    let names = ["chord", "left_face", "right_face", "outer_parity"];
    let board = BoardSnapshot {
        id: 1,
        version: 1,
        outer: 1,
        editable: 31,
    };
    let mut count = 0;
    for subset in 0..16 {
        for a in 0..4 {
            for b in 0..4 {
                for c in 0..4 {
                    let prices = [a, b, c, 0];
                    let offers: Vec<_> = (0..4)
                        .filter(|i| subset & (1 << i) != 0)
                        .map(|i| json!({"board":1,"instrument":names[i],"price":prices[i]}))
                        .collect();
                    let numeric: Vec<_> = (0..4)
                        .filter(|i| subset & (1 << i) != 0)
                        .map(|i| json!([1, i, prices[i]]))
                        .collect();
                    let input = json!({"b":board,"offers":offers,"budget":8}).to_string();
                    let prep = formal::export_preparation(&m, "resolve", &input).unwrap();
                    for (export, expected) in
                        prep.into_iter()
                            .zip([json!(board), json!(offers), json!(8)])
                    {
                        cases.push(Case {
                            label: "C5 public core preparation".into(),
                            request: export.request(512),
                            expected: json!({"status":"ok","value":expected}),
                            differs: false,
                        });
                    }
                    cases.push(Case{label:"C5 exact passed offers".into(),request:json!({"mode":"prepare","board":board,"offers":numeric,"budget":8}),expected:json!({"status":"ok","board":board,"offers":numeric,"budget":8}),differs:false});
                    let best = (0..3)
                        .filter(|i| subset & (1 << i) != 0)
                        .min_by_key(|i| (prices[*i], *i));
                    for hidden in [false, true] {
                        let inv = Invocation::new("resolve", &input, count as u64);
                        let mut cap = FixtureCapability::new(board.clone(), hidden).unwrap();
                        let r = s2::invoke(&m, inv, Some(&mut cap)).unwrap();
                        let r = s2::Receipt::parse(&r.to_json().unwrap()).unwrap();
                        let result = s2::verify(&m, inv, &r, Some(&cap)).unwrap();
                        let RunOutcome::C5 { record, .. } = &r.body.outcome else {
                            panic!()
                        };
                        let payload = &record.payload;
                        if let Some(best) = best {
                            assert_eq!(result, Verification::AnswerChecked);
                            let s1::Outcome::Checked { certificate } = &payload.outcome else {
                                panic!()
                            };
                            assert_eq!(certificate.edit_mask, direct_edits(1, hidden)[0]);
                            assert_eq!(
                                payload.selected.unwrap(),
                                s1::Offer {
                                    instrument: [
                                        s1::Instrument::Chord,
                                        s1::Instrument::LeftFace,
                                        s1::Instrument::RightFace
                                    ][best],
                                    price: prices[best]
                                }
                            );
                            assert_eq!(payload.work.read_price_spent, prices[best]);
                            assert_eq!(payload.work.read_count, 1);
                            assert_eq!(cap.issued_count(), 1);
                        } else {
                            assert_eq!(result, Verification::ResidualChecked);
                            assert_eq!(payload.work.read_count, 0);
                            assert_eq!(cap.issued_count(), 0);
                        }
                        count += 1;
                    }
                }
            }
        }
    }
    for hidden in [false, true] {
        cases.push(Case {
            label: "Lean C5 finite minimum".into(),
            request: json!({"mode":"repair","board":board,"hidden":hidden}),
            expected: json!({"status":"ok","edits":direct_edits(1,hidden)}),
            differs: false,
        });
    }
    assert_eq!(count, 2048);
    count
}

fn evidence_cases(cases: &mut Vec<Case>) -> usize {
    let context = json!({"profile":"omega.finite.v1","contract":"contract digest","source":"source digest","input":"input digest","entry":"resolve","request":1,"public":{"board":{"id":1,"version":1,"outer":1,"editable":31},"offers":[[1,0,2]],"budget":8}});
    let reading = json!({"context":context,"offer":[1,0,2],"value":false});
    let frame = json!({"mode":"evidence","expected":context,"actual":context,"issued":[reading],"reading":reading});
    cases.push(Case {
        label: "issued model reading".into(),
        request: frame.clone(),
        expected: json!({"status":"ok","accepted":true}),
        differs: false,
    });
    let mut count = 0;
    for key in ["profile", "contract", "source", "input", "entry", "request"] {
        let mut f = frame.clone();
        f["actual"][key] = if key == "request" {
            json!(2)
        } else {
            json!("changed")
        };
        cases.push(Case {
            label: format!("binding {key}"),
            request: f,
            expected: json!({"status":"ok","accepted":false}),
            differs: false,
        });
        count += 1;
    }
    for key in ["id", "version", "outer", "editable"] {
        let mut f = frame.clone();
        f["actual"]["public"]["board"][key] = json!(2);
        cases.push(Case {
            label: format!("board binding {key}"),
            request: f,
            expected: json!({"status":"ok","accepted":false}),
            differs: false,
        });
        count += 1;
    }
    for variant in 0..4 {
        let mut f = frame.clone();
        match variant {
            0 => f["issued"] = json!([]),
            1 => f["reading"]["value"] = json!(true),
            2 => f["reading"]["context"]["request"] = json!(2),
            _ => f["reading"]["offer"] = json!([1, 1, 2]),
        };
        cases.push(Case {
            label: format!("reading mutation {variant}"),
            request: f,
            expected: json!({"status":"ok","accepted":false}),
            differs: false,
        });
        count += 1;
    }
    for variant in 0..3 {
        let mut f = frame.clone();
        match variant {
            0 => f["actual"]["public"]["offers"] = json!([]),
            1 => f["actual"]["public"]["offers"][0][2] = json!(3),
            _ => f["actual"]["public"]["budget"] = json!(7),
        }
        cases.push(Case {
            label: format!("public request mutation {variant}"),
            request: f,
            expected: json!({"status":"ok","accepted":false}),
            differs: false,
        });
        count += 1;
    }
    let mut f = frame["expected"]["public"].clone();
    f["mode"] = json!("prepare");
    f["offers"] = json!([[2, 0, 2]]);
    cases.push(Case {
        label: "wrong-board offer".into(),
        request: f.clone(),
        expected: json!({"status":"refused"}),
        differs: false,
    });
    f["offers"] = json!([[1, 0, 2], [1, 0, 3]]);
    cases.push(Case {
        label: "conflicting instrument price".into(),
        request: f,
        expected: json!({"status":"refused"}),
        differs: false,
    });
    count
}
fn replace_first(j: &mut Value, from: &Value, to: &Value) -> bool {
    if j == from {
        *j = to.clone();
        return true;
    }
    if let Some(xs) = j.as_array_mut() {
        for x in xs {
            if replace_first(x, from, to) {
                return true;
            }
        }
    }
    false
}
fn semantic_mutations(cases: &mut Vec<Case>) -> usize {
    let m = s2::compile(REL).unwrap();
    let mut count = 0;
    for (entry, input, from, to) in [
        (
            "selection",
            json!({"a":rows(15)}),
            json!(["eq"]),
            json!(["ne"]),
        ),
        (
            "joined",
            json!({"a":rows(3),"b":rows(1)}),
            json!(["field", 0]),
            json!(["field", 1]),
        ),
        (
            "projection",
            json!({"a":rows(3)}),
            json!(["field", 0]),
            json!(["field", 1]),
        ),
    ] {
        let input = input.to_string();
        let mut export = formal::export_entry(&m, entry, &input).unwrap();
        assert!(replace_first(&mut export.expression, &from, &to));
        cases.push(Case {
            label: format!("semantic mutation {entry}"),
            request: export.request(512),
            expected: rust_result(&m, entry, &input),
            differs: true,
        });
        count += 1;
    }
    let m=s2::compile("profile omega.finite.v1 record P{x:Nat64} fn P.echo()->Nat64=self.x; fn f(a:P,b:P)->Nat64=a.echo();").unwrap();
    let input = json!({"a":{"x":3},"b":{"x":8}}).to_string();
    let mut export = formal::export_entry(&m, "f", &input).unwrap();
    assert!(replace_first(
        &mut export.expression,
        &json!(["var", 1]),
        &json!(["var", 0])
    ));
    cases.push(Case {
        label: "wrong receiver".into(),
        request: export.request(512),
        expected: rust_result(&m, "f", &input),
        differs: true,
    });
    count + 1
}

#[test]
fn unsupported_shapes_are_explicit_and_do_not_change_s2() {
    for source in ["profile omega.finite.v1 fn f()->Option<Nat64> =some(1);","profile omega.finite.v1 record Inner{x:Nat64} record Outer{x:Inner} fn f()->Outer=Outer{x:Inner{x:1}};"] {
        let m=s2::compile(source).unwrap();assert!(s2::invoke(&m,Invocation::new("f","{}",0),None).is_ok());
        assert!(formal::export_entry(&m,"f","{}").unwrap_err().reason.contains("S3 flat core"));
    }
    let m = s2::compile(REL).unwrap();
    assert!(formal::export_entry(&m, "stats", "{\"a\":[]}").is_err());
}

#[test]
fn adapter_bounds_expansion_and_does_not_observe() {
    let mut source = "profile omega.finite.v1 fn f0(x:Nat64)->Nat64=x;".to_string();
    for i in 1..13 {
        source.push_str(&format!(
            "fn f{i}(x:Nat64)->Nat64=f{}(x)+f{}(x);",
            i - 1,
            i - 1
        ));
    }
    let m = s2::compile(&source).unwrap();
    let err = formal::export_entry(&m, "f12", "{\"x\":1}").unwrap_err();
    assert!(err.reason.contains("limit"), "{err:?}");
    let m = s2::compile(C5).unwrap();
    let cap = FixtureCapability::new(
        BoardSnapshot {
            id: 1,
            version: 1,
            outer: 1,
            editable: 31,
        },
        false,
    )
    .unwrap();
    assert!(formal::export_entry(&m, "resolve", "{}").is_err());
    assert_eq!(cap.issued_count(), 0);
}

#[test]
#[ignore = "requires pinned Lean; required autop_s3 gate enables this and builds its scoped target"]
fn lean_core_conformance_and_boundary_corpus() {
    let started = std::time::Instant::now();
    let repo = root();
    let build = Command::new("lake")
        .args(["build", "AutoPFiniteCore", "+AutoPFiniteCensus:olean"])
        .current_dir(&repo)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let mut cases = vec![];
    set_cases(&mut cases);
    literal_cases(&mut cases);
    let c5 = c5_cases(&mut cases);
    let binding = evidence_cases(&mut cases);
    let mutations = semantic_mutations(&mut cases);
    let dir = repo
        .join(".lake/s3")
        .join(format!("conformance-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let input = cases
        .iter()
        .map(|c| c.request.to_string())
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    let path = dir.join("requests.jsonl");
    fs::write(&path, input).unwrap();
    let out = Command::new("lake")
        .args([
            "env",
            "lean",
            "--run",
            "code/rust/autop_s2/lean/AutoPFiniteCensus.lean",
        ])
        .current_dir(&repo)
        .stdin(Stdio::from(fs::File::open(&path).unwrap()))
        .output()
        .unwrap();
    fs::write(dir.join("responses.jsonl"), &out.stdout).unwrap();
    fs::write(dir.join("stderr.log"), &out.stderr).unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    let replies: Vec<_> = stdout
        .lines()
        .map(|s| serde_json::from_str::<Value>(s).unwrap_or_else(|e| panic!("{e}: {s}")))
        .collect();
    assert_eq!(
        replies.len(),
        cases.len(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    for (i, (case, actual)) in cases.iter().zip(&replies).enumerate() {
        if case.differs {
            assert_eq!(
                actual["status"], "ok",
                "semantic mutant must remain executable: {}",
                case.label
            );
            assert_ne!(actual, &case.expected, "mutation survived: {}", case.label);
        } else {
            assert_eq!(actual, &case.expected, "case {i}: {}", case.label);
        }
    }
    let proof_audit = s3_support::run(&repo, &dir);
    let summary = json!({"schema":"omega.autop.s3.conformance.v1","lean_requests":cases.len(),"relations":16,"relation_pairs":256,"receiver_inputs":32,"c5_subset_executions":c5,"binding_mutations":binding,"semantic_mutations":mutations,"false_accepts_on_corpus":0,"valid_cases_rejected_on_corpus":0,"elapsed_ms":started.elapsed().as_millis(),"request_bytes":fs::metadata(&path).unwrap().len(),"response_bytes":stdout.len(),"proof_audit":proof_audit,"status":"passed"});
    fs::write(
        dir.join("results.json"),
        serde_json::to_string_pretty(&summary).unwrap(),
    )
    .unwrap();
    println!("{summary}");
}
