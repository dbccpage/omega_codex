//! Tower golden corpus replay: every corpus string (doc sections 3.3, 11, 17
//! and 19 of the Grammar-000 spec, from `tower/golden_corpus.py`) plus a set
//! of extra probes is run through both parsers, the level-activation checks,
//! the levels 0-8 semantic validator and TBNF. The expected values were
//! produced by the Python source (`python3 -I`, commit 17a9adf) and are pinned
//! below verbatim.

use normal_forms::domain::tower::golden_corpus as gc;
use normal_forms::domain::tower::{grammar, parser};
use normal_forms::domain::tower_forms::check_tbnf;
use serde_json::Value;

fn check_active(got: Result<bool, normal_forms::domain::DomainError>, want: &Value, label: &str) {
    match (got, want) {
        (Ok(b), Value::Bool(w)) => assert_eq!(b, *w, "{label}"),
        (Err(e), Value::Object(w)) => {
            assert_eq!(e.class_name(), w["class"], "{label}");
            assert_eq!(e.message, w["text"], "{label}");
        }
        (g, w) => panic!("{label}: got {g:?}, want {w}"),
    }
}

#[test]
fn golden_corpus_replays_python_outcomes() {
    let cases: Vec<Value> = serde_json::from_str(PINNED).expect("pinned JSON");
    assert_eq!(cases.len(), 114);
    for case in &cases {
        let text = case["text"].as_str().unwrap();
        // grammar.py
        match (grammar::parse(text), &case["grammar"]) {
            (Ok(p), w) if w.get("ok").is_some() => {
                assert_eq!(grammar::serialize(&p), w["ok"], "grammar serialize {text:?}");
                let act = case["grammar_active"].as_array().unwrap();
                for (lvl, want) in act.iter().enumerate() {
                    check_active(grammar::is_active_at_level(&p, lvl as i64), want, &format!("grammar level {lvl} {text:?}"));
                }
            }
            (Err(e), w) if w.get("err").is_some() => {
                let w = &w["err"];
                assert_eq!(w["class"], "GrammarError");
                assert_eq!(e.to_string(), w["text"], "grammar error {text:?}");
                assert_eq!(e.reason, w["reason"], "grammar reason {text:?}");
                assert_eq!(e.position as u64, w["position"].as_u64().unwrap(), "grammar position {text:?}");
            }
            (g, w) => panic!("grammar {text:?}: got {g:?}, want {w}"),
        }
        // parser.py
        match (parser::parse_packet(text), &case["parser"]) {
            (Ok(p), w) if w.get("ok").is_some() => {
                assert_eq!(parser::serialize_packet(&p), w["ok"], "parser serialize {text:?}");
                assert_eq!(parser::serialize_packet(&p), text, "serialize . parse is the identity");
                let act = case["parser_active"].as_array().unwrap();
                for (lvl, want) in act.iter().enumerate() {
                    check_active(parser::is_active_at_level(&p, lvl as i64), want, &format!("parser level {lvl} {text:?}"));
                }
                match (parser::validate_packet_semantics(&p), &case["semantics"]) {
                    (Ok(()), Value::String(s)) => assert_eq!(s, "ok", "{text:?}"),
                    (Err(e), Value::Object(w)) => {
                        assert_eq!(e.class_name(), w["class"], "semantic class {text:?}");
                        assert_eq!(e.to_string(), w["text"], "semantic text {text:?}");
                        assert!(e.is_validation_error());
                    }
                    (g, w) => panic!("semantics {text:?}: got {g:?}, want {w}"),
                }
            }
            (Err(e), w) if w.get("err").is_some() => {
                let w = &w["err"];
                assert_eq!(e.class_name(), w["class"], "parser class {text:?}");
                assert_eq!(e.to_string(), w["text"], "parser text {text:?}");
                let pos = e.positioned().expect("grammar errors carry a position");
                assert_eq!(pos.reason, w["reason"], "parser reason {text:?}");
                assert_eq!(pos.position as u64, w["position"].as_u64().unwrap(), "parser position {text:?}");
                assert!(e.is_grammar_error());
            }
            (g, w) => panic!("parser {text:?}: got {g:?}, want {w}"),
        }
        let (ok, msg) = check_tbnf(text);
        let want = case["tbnf"].as_array().unwrap();
        assert_eq!(ok, want[0].as_bool().unwrap(), "tbnf {text:?}");
        assert_eq!(msg.as_deref(), want[1].as_str(), "tbnf message {text:?}");
    }
}

#[test]
fn corpus_sets_have_the_documented_relationships() {
    // Section 3.3: every MSS-0 forbidden packet is a verbatim VALID member, legal syntax, inactive at level 0.
    for t in gc::MSS0_FORBIDDEN {
        assert!(gc::VALID.contains(&t));
        let p = grammar::parse(t).unwrap();
        assert!(!grammar::is_active_at_level(&p, 0).unwrap());
        assert!(grammar::is_active_at_level(&p, 1).unwrap());
    }
    // Section 17: the sixth INVALID entry parses but is inactive at level 1.
    let (text, why) = gc::INVALID[5];
    assert!(why.contains("inactive"));
    let p = grammar::parse(text).unwrap();
    assert!(!grammar::is_active_at_level(&p, 1).unwrap());
    for (text, _) in &gc::INVALID[..5] {
        assert!(grammar::parse(text).is_err(), "{text}");
    }
    // Section 11: the deficit fixture balances 6 = 5 + 1 and validates.
    assert_eq!(gc::DEFICIT_2D_FULL_TURN_SIXTHS, gc::DEFICIT_2D_ANGLE_SUM_SIXTHS + gc::DEFICIT_2D_DEFICIT_SIXTHS);
    let p = parser::parse_packet(gc::DEFICIT_RECEIPT_2D).unwrap();
    parser::validate_packet_semantics(&p).unwrap();
    // Section 19: the canonical sequence validates end to end.
    for t in gc::CANONICAL_SEQUENCE {
        parser::validate_packet_semantics(&parser::parse_packet(t).unwrap()).unwrap();
    }
    assert_eq!(gc::SIGMA_36.chars().count(), 36);
    assert_eq!(parser::GAMMA_38.chars().count(), 38);
    assert!(parser::GAMMA_38.chars().all(gc::in_gamma_38));
}

#[test]
fn ast_accessors_and_atom_rules() {
    let p = grammar::parse("op<<101><10><0><1><10>>").unwrap();
    let grammar::Packet::App(app) = &p else { panic!("app expected") };
    assert_eq!(app.opcode(), Some("101"));
    assert_eq!(app.arity(), 4);
    assert_eq!(app.arguments().len(), 4);
    assert_eq!(app.opcode_node().unwrap().serialize(), "<101>");
    assert_eq!(p.to_string(), "op<<101><10><0><1><10>>");
    assert_eq!(p.type_name(), "App");
    let empty = grammar::App::new(vec![]);
    assert_eq!(empty.opcode(), None);
    assert_eq!(empty.arity(), 0);
    assert_eq!(empty.opcode_node().unwrap_err().message, "untyped application has no opcode");
    let untyped = grammar::App::new(vec![grammar::Packet::Diff]);
    assert_eq!(untyped.opcode(), None);

    let a = grammar::Atom::new("101").unwrap();
    assert!(a.is_binary());
    assert_eq!(a.as_binary_int().unwrap(), 5u32.into());
    assert_eq!(a.value(), "101");
    let z = grammar::Atom::new("z9").unwrap();
    assert!(!z.is_binary());
    assert_eq!(z.as_binary_int().unwrap_err().message, "atom is not binary");
    assert_eq!(grammar::Atom::new("").unwrap_err().message, "Atom.word must be nonempty (use Diff() for <>)");
    assert_eq!(
        grammar::Atom::new("aB,").unwrap_err().message,
        "Atom.word contains glyphs outside Sigma36: [',', 'B']"
    );
    assert_eq!(grammar::active_alphabet_by_level(1), Some("01"));
    assert_eq!(grammar::active_alphabet_by_level(3), None);
}

#[test]
fn rational_and_parse_round_trip_over_small_box() {
    // Property loop: every reduced rational sign/num/den with num, den < 16 validates to its value;
    // every unreduced one is refused; serialize . parse is the identity on all of them.
    use num_bigint::BigInt;
    use num_rational::BigRational;
    fn gcd(a: u32, b: u32) -> u32 { if b == 0 { a } else { gcd(b, a % b) } }
    for sign in 0..2u32 {
        for num in 0..16u32 {
            for den in 0..16u32 {
                let text = format!("op<<10010><{sign:b}><{num:b}><{den:b}>>");
                let p = parser::parse_packet(&text).unwrap();
                assert_eq!(parser::serialize_packet(&p), text);
                let grammar::Packet::App(app) = &p else { unreachable!() };
                let res = parser::validate_rational(app);
                let legal = den > 0 && gcd(num, den) == 1 && (num != 0 || (sign == 0 && den == 1));
                assert_eq!(res.is_ok(), legal, "{text}");
                if legal {
                    let n = if sign == 1 { -(num as i64) } else { num as i64 };
                    assert_eq!(res.unwrap(), BigRational::new(BigInt::from(n), BigInt::from(den)));
                }
            }
        }
    }
}

#[test]
fn simplex_ordering_property_over_small_box() {
    // Every 2-subset/sequence of vertices 0..6 as a 1-simplex: valid iff strictly ascending.
    for u in 0..6u32 {
        for v in 0..6u32 {
            let text = format!("op<<101><1><{u:b}><{v:b}>>");
            let p = parser::parse_packet(&text).unwrap();
            let grammar::Packet::App(app) = &p else { unreachable!() };
            assert_eq!(parser::validate_level3_simplex(app).is_ok(), u < v, "{text}");
        }
    }
    // Orbit aperiodicity: a period-4 word over {0,1} is aperiodic iff no proper rotation fixes it.
    for bits in 0..16u32 {
        let seq: Vec<u32> = (0..4).map(|i| (bits >> i) & 1).collect();
        let aperiodic = (1..4).all(|k| (0..4).any(|i| seq[(i + k) % 4] != seq[i]));
        let body: String = seq.iter().map(|b| format!("<{b}>")).collect();
        let text = format!("op<<1110><100><1>{body}>");
        let p = parser::parse_packet(&text).unwrap();
        let grammar::Packet::App(app) = &p else { unreachable!() };
        assert_eq!(parser::validate_level7_orbit(app).is_ok(), aperiodic, "{text}");
    }
}

#[test]
fn individual_validators_refuse_wrong_opcodes() {
    let app = |t: &str| match parser::parse_packet(t).unwrap() {
        grammar::Packet::App(a) => a,
        _ => unreachable!(),
    };
    assert_eq!(
        parser::validate_rational(&app("op<<1><0>>")).unwrap_err().to_string(),
        "Expected opcode <10010> for RationalValue, got <1>"
    );
    assert_eq!(
        parser::validate_rational(&app("op<>")).unwrap_err().to_string(),
        "Expected opcode <10010> for RationalValue, got <None>"
    );
    assert_eq!(
        parser::validate_dual_cert(&app("op<<1><0>>")).unwrap_err().to_string(),
        "Expected opcode <10001> for DualCertReceipt, got <1>"
    );
    // Validators ignore opcodes outside their own family.
    parser::validate_level1_uplift(&app("op<<0><><0><1>>")).unwrap();
    parser::validate_level2_graph_element(&app("op<<101>>")).unwrap();
    parser::validate_level5_regge(&app("op<<1>>")).unwrap();
    parser::validate_level7_orbit(&app("op<<1>>")).unwrap();
    parser::validate_level8_harmonic(&app("op<<1>>")).unwrap();
}

const PINNED: &str = r##"
[
 {
  "text": "<>",
  "grammar": {
   "ok": "<>"
  },
  "grammar_active": [
   true,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "<>"
  },
  "parser_active": [
   true,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<0><><0><1>>",
  "grammar": {
   "ok": "op<<0><><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<0><><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "<0>",
  "grammar": {
   "ok": "<0>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "<0>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "<1>",
  "grammar": {
   "ok": "<1>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "<1>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "<101>",
  "grammar": {
   "ok": "<101>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "<101>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1><0>>",
  "grammar": {
   "ok": "op<<1><0>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1><0>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10><0><1>>",
  "grammar": {
   "ok": "op<<10><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<11>op<<1><0>>op<<1><1>>op<<10><0><1>>>",
  "grammar": {
   "ok": "op<<11>op<<1><0>>op<<1><1>>op<<10><0><1>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<11>op<<1><0>>op<<1><1>>op<<10><0><1>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<100><>op<<10><0><1>>>",
  "grammar": {
   "ok": "op<<100><>op<<10><0><1>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<100><>op<<10><0><1>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<101><10><0><1><10>>",
  "grammar": {
   "ok": "op<<101><10><0><1><10>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101><10><0><1><10>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<111>op<<101><10><0><1><10>>op<<110><0><1><1>>op<<110><0><10><1>>op<<110><1><10><1>>>",
  "grammar": {
   "ok": "op<<111>op<<101><10><0><1><10>>op<<110><0><1><1>>op<<110><0><10><1>>op<<110><1><10><1>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<111>op<<101><10><0><1><10>>op<<110><0><1><1>>op<<110><0><10><1>>op<<110><1><10><1>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "<a,b>",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected '>' to close an atom/diff, found ',' (at position 2): unterminated atom/diff before ','",
    "reason": "unterminated atom/diff before ','",
    "position": 2
   }
  },
  "parser": {
   "err": {
    "class": "LexicalError",
    "text": "Illegal character ',' (at position 2): character ',' outside wire alphabet Gamma38",
    "reason": "character ',' outside wire alphabet Gamma38",
    "position": 2
   }
  },
  "tbnf": [
   false,
   "Character ',' at position 2 outside Gamma38"
  ]
 },
 {
  "text": "a>b",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected a packet ('<...' or 'op<...') but found bare content starting with 'a' (at position 0): unwrapped/bare content starting with 'a'",
    "reason": "unwrapped/bare content starting with 'a'",
    "position": 0
   }
  },
  "parser": {
   "err": {
    "class": "SyntaxError",
    "text": "Expected packet starting with '<' or 'op<', found bare 'a' (at position 0): unwrapped bare content starting with 'a'",
    "reason": "unwrapped bare content starting with 'a'",
    "position": 0
   }
  },
  "tbnf": [
   false,
   "Parsing failure under TBNF: Expected packet starting with '<' or 'op<', found bare 'a' (at position 0): unwrapped bare content starting with 'a'"
  ]
 },
 {
  "text": "op<0,1>",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected a packet ('<...' or 'op<...') but found bare content starting with '0' (at position 3): unwrapped/bare content starting with '0'",
    "reason": "unwrapped/bare content starting with '0'",
    "position": 3
   }
  },
  "parser": {
   "err": {
    "class": "LexicalError",
    "text": "Illegal character ',' (at position 4): character ',' outside wire alphabet Gamma38",
    "reason": "character ',' outside wire alphabet Gamma38",
    "position": 4
   }
  },
  "tbnf": [
   false,
   "Character ',' at position 4 outside Gamma38"
  ]
 },
 {
  "text": "op<<1>0>",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected a packet ('<...' or 'op<...') but found bare content starting with '0' (at position 6): unwrapped/bare content starting with '0'",
    "reason": "unwrapped/bare content starting with '0'",
    "position": 6
   }
  },
  "parser": {
   "err": {
    "class": "SyntaxError",
    "text": "Expected packet starting with '<' or 'op<', found bare '0' (at position 6): unwrapped bare content starting with '0'",
    "reason": "unwrapped bare content starting with '0'",
    "position": 6
   }
  },
  "tbnf": [
   false,
   "Parsing failure under TBNF: Expected packet starting with '<' or 'op<', found bare '0' (at position 6): unwrapped bare content starting with '0'"
  ]
 },
 {
  "text": "op<<10><0><1>",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "reached end of input while inside an application (at position 13): unclosed application",
    "reason": "unclosed application",
    "position": 13
   }
  },
  "parser": {
   "err": {
    "class": "SyntaxError",
    "text": "Unexpected EOF inside application (at position 13): unclosed application",
    "reason": "unclosed application",
    "position": 13
   }
  },
  "tbnf": [
   false,
   "Parsing failure under TBNF: Unexpected EOF inside application (at position 13): unclosed application"
  ]
 },
 {
  "text": "op<<101><2><0><1><10>>",
  "grammar": {
   "ok": "op<<101><2><0><1><10>>"
  },
  "grammar_active": [
   false,
   false,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101><2><0><1><10>>"
  },
  "parser_active": [
   false,
   false,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Field 'dimension' expects binary integer string, got '2'"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<11>op<<1><0>>op<<1><1>>op<<100><>op<<10><0><1>>>>",
  "grammar": {
   "ok": "op<<11>op<<1><0>>op<<1><1>>op<<100><>op<<10><0><1>>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<11>op<<1><0>>op<<1><1>>op<<100><>op<<10><0><1>>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<101><0><0>>",
  "grammar": {
   "ok": "op<<101><0><0>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101><0><0>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<101><1><0><1>>",
  "grammar": {
   "ok": "op<<101><1><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101><1><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<101><11><0><1><10><11>>",
  "grammar": {
   "ok": "op<<101><11><0><1><10><11>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101><11><0><1><10><11>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<111>op<<101><11><0><1><10><11>>op<<110><0><1><1>>op<<110><0><10><1>>op<<110><0><11><1>>op<<110><1><10><1>>op<<110><1><11><1>>op<<110><10><11><1>>>",
  "grammar": {
   "ok": "op<<111>op<<101><11><0><1><10><11>>op<<110><0><1><1>>op<<110><0><10><1>>op<<110><0><11><1>>op<<110><1><10><1>>op<<110><1><11><1>>op<<110><10><11><1>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<111>op<<101><11><0><1><10><11>>op<<110><0><1><1>>op<<110><0><10><1>>op<<110><0><11><1>>op<<110><1><10><1>>op<<110><1><11><1>>op<<110><10><11><1>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1010><10>op<<1><0>><110><101><1>>",
  "grammar": {
   "ok": "op<<1010><10>op<<1><0>><110><101><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1010><10>op<<1><0>><110><101><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected a packet ('<...' or 'op<...') but found bare content starting with '<end of input>' (at position 0): unwrapped/bare content starting with '<end of input>'",
    "reason": "unwrapped/bare content starting with '<end of input>'",
    "position": 0
   }
  },
  "parser": {
   "err": {
    "class": "SyntaxError",
    "text": "Input string is empty (at position 0): empty input",
    "reason": "empty input",
    "position": 0
   }
  },
  "tbnf": [
   false,
   "Parsing failure under TBNF: Input string is empty (at position 0): empty input"
  ]
 },
 {
  "text": "op<",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "reached end of input while inside an application (at position 3): unclosed application",
    "reason": "unclosed application",
    "position": 3
   }
  },
  "parser": {
   "err": {
    "class": "SyntaxError",
    "text": "Unexpected EOF inside application (at position 3): unclosed application",
    "reason": "unclosed application",
    "position": 3
   }
  },
  "tbnf": [
   false,
   "Parsing failure under TBNF: Unexpected EOF inside application (at position 3): unclosed application"
  ]
 },
 {
  "text": "op",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected a packet ('<...' or 'op<...') but found bare content starting with 'o' (at position 0): unwrapped/bare content starting with 'o'",
    "reason": "unwrapped/bare content starting with 'o'",
    "position": 0
   }
  },
  "parser": {
   "err": {
    "class": "SyntaxError",
    "text": "Expected packet starting with '<' or 'op<', found bare 'o' (at position 0): unwrapped bare content starting with 'o'",
    "reason": "unwrapped bare content starting with 'o'",
    "position": 0
   }
  },
  "tbnf": [
   false,
   "Parsing failure under TBNF: Expected packet starting with '<' or 'op<', found bare 'o' (at position 0): unwrapped bare content starting with 'o'"
  ]
 },
 {
  "text": "<",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected '>' to close an atom/diff, found '<end of input>' (at position 1): unterminated atom/diff before '<end of input>'",
    "reason": "unterminated atom/diff before '<end of input>'",
    "position": 1
   }
  },
  "parser": {
   "err": {
    "class": "SyntaxError",
    "text": "Expected '>' to close atom/diff, found '<EOF>' (at position 1): unterminated atom/diff before '<EOF>'",
    "reason": "unterminated atom/diff before '<EOF>'",
    "position": 1
   }
  },
  "tbnf": [
   false,
   "Parsing failure under TBNF: Expected '>' to close atom/diff, found '<EOF>' (at position 1): unterminated atom/diff before '<EOF>'"
  ]
 },
 {
  "text": "<>>",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "trailing content after the outer packet: '>' (at position 2): more than one outer packet (parsing law 1 violation)",
    "reason": "more than one outer packet (parsing law 1 violation)",
    "position": 2
   }
  },
  "parser": {
   "err": {
    "class": "SyntaxError",
    "text": "Trailing content after outer packet: '>' (at position 2): multiple outer packets or trailing garbage",
    "reason": "multiple outer packets or trailing garbage",
    "position": 2
   }
  },
  "tbnf": [
   false,
   "Parsing failure under TBNF: Trailing content after outer packet: '>' (at position 2): multiple outer packets or trailing garbage"
  ]
 },
 {
  "text": "<A>",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected '>' to close an atom/diff, found 'A' (at position 1): unterminated atom/diff before 'A'",
    "reason": "unterminated atom/diff before 'A'",
    "position": 1
   }
  },
  "parser": {
   "err": {
    "class": "LexicalError",
    "text": "Illegal character 'A' (at position 1): character 'A' outside wire alphabet Gamma38",
    "reason": "character 'A' outside wire alphabet Gamma38",
    "position": 1
   }
  },
  "tbnf": [
   false,
   "Character 'A' at position 1 outside Gamma38"
  ]
 },
 {
  "text": "<0b101>",
  "grammar": {
   "ok": "<0b101>"
  },
  "grammar_active": [
   false,
   false,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "<0b101>"
  },
  "parser_active": [
   false,
   false,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<101><0b1><0><1>>",
  "grammar": {
   "ok": "op<<101><0b1><0><1>>"
  },
  "grammar_active": [
   false,
   false,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101><0b1><0><1>>"
  },
  "parser_active": [
   false,
   false,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<>",
  "grammar": {
   "ok": "op<>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<>>",
  "grammar": {
   "ok": "op<<>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<A>>",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected '>' to close an atom/diff, found 'A' (at position 4): unterminated atom/diff before 'A'",
    "reason": "unterminated atom/diff before 'A'",
    "position": 4
   }
  },
  "parser": {
   "err": {
    "class": "LexicalError",
    "text": "Illegal character 'A' (at position 4): character 'A' outside wire alphabet Gamma38",
    "reason": "character 'A' outside wire alphabet Gamma38",
    "position": 4
   }
  },
  "tbnf": [
   false,
   "Character 'A' at position 4 outside Gamma38"
  ]
 },
 {
  "text": "<a b>",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected '>' to close an atom/diff, found ' ' (at position 2): unterminated atom/diff before ' '",
    "reason": "unterminated atom/diff before ' '",
    "position": 2
   }
  },
  "parser": {
   "err": {
    "class": "LexicalError",
    "text": "Illegal character ' ' (at position 2): character ' ' outside wire alphabet Gamma38",
    "reason": "character ' ' outside wire alphabet Gamma38",
    "position": 2
   }
  },
  "tbnf": [
   false,
   "Character ' ' at position 2 outside Gamma38"
  ]
 },
 {
  "text": "<é>",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected '>' to close an atom/diff, found 'é' (at position 1): unterminated atom/diff before 'é'",
    "reason": "unterminated atom/diff before 'é'",
    "position": 1
   }
  },
  "parser": {
   "err": {
    "class": "LexicalError",
    "text": "Illegal character 'é' (at position 1): character 'é' outside wire alphabet Gamma38",
    "reason": "character 'é' outside wire alphabet Gamma38",
    "position": 1
   }
  },
  "tbnf": [
   false,
   "Character 'é' at position 1 outside Gamma38"
  ]
 },
 {
  "text": "<><>",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "trailing content after the outer packet: '<>' (at position 2): more than one outer packet (parsing law 1 violation)",
    "reason": "more than one outer packet (parsing law 1 violation)",
    "position": 2
   }
  },
  "parser": {
   "err": {
    "class": "SyntaxError",
    "text": "Trailing content after outer packet: '<>' (at position 2): multiple outer packets or trailing garbage",
    "reason": "multiple outer packets or trailing garbage",
    "position": 2
   }
  },
  "tbnf": [
   false,
   "Parsing failure under TBNF: Trailing content after outer packet: '<>' (at position 2): multiple outer packets or trailing garbage"
  ]
 },
 {
  "text": "<0>x",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "trailing content after the outer packet: 'x' (at position 3): more than one outer packet (parsing law 1 violation)",
    "reason": "more than one outer packet (parsing law 1 violation)",
    "position": 3
   }
  },
  "parser": {
   "err": {
    "class": "SyntaxError",
    "text": "Trailing content after outer packet: 'x' (at position 3): multiple outer packets or trailing garbage",
    "reason": "multiple outer packets or trailing garbage",
    "position": 3
   }
  },
  "tbnf": [
   false,
   "Parsing failure under TBNF: Trailing content after outer packet: 'x' (at position 3): multiple outer packets or trailing garbage"
  ]
 },
 {
  "text": "o",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected a packet ('<...' or 'op<...') but found bare content starting with 'o' (at position 0): unwrapped/bare content starting with 'o'",
    "reason": "unwrapped/bare content starting with 'o'",
    "position": 0
   }
  },
  "parser": {
   "err": {
    "class": "SyntaxError",
    "text": "Expected packet starting with '<' or 'op<', found bare 'o' (at position 0): unwrapped bare content starting with 'o'",
    "reason": "unwrapped bare content starting with 'o'",
    "position": 0
   }
  },
  "tbnf": [
   false,
   "Parsing failure under TBNF: Expected packet starting with '<' or 'op<', found bare 'o' (at position 0): unwrapped bare content starting with 'o'"
  ]
 },
 {
  "text": "op<<'>>",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected '>' to close an atom/diff, found \"'\" (at position 4): unterminated atom/diff before \"'\"",
    "reason": "unterminated atom/diff before \"'\"",
    "position": 4
   }
  },
  "parser": {
   "err": {
    "class": "LexicalError",
    "text": "Illegal character \"'\" (at position 4): character \"'\" outside wire alphabet Gamma38",
    "reason": "character \"'\" outside wire alphabet Gamma38",
    "position": 4
   }
  },
  "tbnf": [
   false,
   "Character \"'\" at position 4 outside Gamma38"
  ]
 },
 {
  "text": "<0'>",
  "grammar": {
   "err": {
    "class": "GrammarError",
    "text": "expected '>' to close an atom/diff, found \"'\" (at position 2): unterminated atom/diff before \"'\"",
    "reason": "unterminated atom/diff before \"'\"",
    "position": 2
   }
  },
  "parser": {
   "err": {
    "class": "LexicalError",
    "text": "Illegal character \"'\" (at position 2): character \"'\" outside wire alphabet Gamma38",
    "reason": "character \"'\" outside wire alphabet Gamma38",
    "position": 2
   }
  },
  "tbnf": [
   false,
   "Character \"'\" at position 2 outside Gamma38"
  ]
 },
 {
  "text": "op<<0><><0>>",
  "grammar": {
   "ok": "op<<0><><0>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<0><><0>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "Up-Lift opcode <0> expects exactly 3 children (diff, sym0, sym1), got 2"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<0><0><0><1>>",
  "grammar": {
   "ok": "op<<0><0><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<0><0><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Up-Lift child 1 must be Diff '<>'"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<0><><0>op<<1><0>>>",
  "grammar": {
   "ok": "op<<0><><0>op<<1><0>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<0><><0>op<<1><0>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Field 'sym1' must be an Atom, got App"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1><0><1>>",
  "grammar": {
   "ok": "op<<1><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "Vertex opcode <1> expects exactly 1 child, got 2"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1>op<<1><0>>>",
  "grammar": {
   "ok": "op<<1>op<<1><0>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1>op<<1><0>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Field 'vertex_id' must be an Atom, got App"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10><0><0>>",
  "grammar": {
   "ok": "op<<10><0><0>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10><0><0>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Irreflexivity violation: directed edge self-loop forbidden (0 -> 0)"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10><0><1>op<<10010><0><1><1>>>",
  "grammar": {
   "ok": "op<<10><0><1>op<<10010><0><1><1>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10><0><1>op<<10010><0><1><1>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10><0><1><1>>",
  "grammar": {
   "ok": "op<<10><0><1><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10><0><1><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Field 'weight' must be an App, got Atom"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10><0>>",
  "grammar": {
   "ok": "op<<10><0>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10><0>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "DirectedEdge opcode <10> expects 2 or 3 children, got 1"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<100><0><1>>",
  "grammar": {
   "ok": "op<<100><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<100><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "ObstructionWitness child 1 must be Diff '<>'"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<100><>>",
  "grammar": {
   "ok": "op<<100><>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<100><>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "ObstructionWitness opcode <100> expects 2 children (<> and carrier), got 1"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<101><1><1><0>>",
  "grammar": {
   "ok": "op<<101><1><1><0>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101><1><1><0>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "SimplexValidationError",
   "text": "Canonical ordering violation: vertices ['1', '0'] are not in strictly ascending order (1 >= 0)"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<101><1><1><1>>",
  "grammar": {
   "ok": "op<<101><1><1><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101><1><1><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "SimplexValidationError",
   "text": "Vertex distinctness violation: duplicate vertex <1> in simplex"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<101><10><0><1>>",
  "grammar": {
   "ok": "op<<101><10><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101><10><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "SimplexValidationError",
   "text": "Dimension mismatch: declared dimension 2 requires 3 vertices, got 2"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<101>>",
  "grammar": {
   "ok": "op<<101>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "Simplex opcode <101> requires at least a dimension atom"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<101><2><0>>",
  "grammar": {
   "ok": "op<<101><2><0>>"
  },
  "grammar_active": [
   false,
   false,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101><2><0>>"
  },
  "parser_active": [
   false,
   false,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Field 'dimension' expects binary integer string, got '2'"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<101><1><0>op<<1><0>>>",
  "grammar": {
   "ok": "op<<101><1><0>op<<1><0>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101><1><0>op<<1><0>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Field 'vertex_1' must be an Atom, got App"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<101><0b><0>>",
  "grammar": {
   "ok": "op<<101><0b><0>>"
  },
  "grammar_active": [
   false,
   false,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101><0b><0>>"
  },
  "parser_active": [
   false,
   false,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Field 'dimension' expects binary integer string, got '0b'"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<110><0><1><0>>",
  "grammar": {
   "ok": "op<<110><0><1><0>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<110><0><1><0>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Edge length must be strictly positive, got 0"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<110><0><0><1>>",
  "grammar": {
   "ok": "op<<110><0><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<110><0><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Self-loop edge length forbidden (0 == 0)"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<110><0><1>>",
  "grammar": {
   "ok": "op<<110><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<110><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "EdgeLength opcode <110> requires 3 children (u, v, val), got 2"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<111>op<<101><1><0><1>>>",
  "grammar": {
   "ok": "op<<111>op<<101><1><0><1>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<111>op<<101><1><0><1>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "MetricSimplex dimension 1 requires 1 edge length records, got 0"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<111>op<<101><1><0><1>>op<<110><0><1><1>>>",
  "grammar": {
   "ok": "op<<111>op<<101><1><0><1>>op<<110><0><1><1>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<111>op<<101><1><0><1>>op<<110><0><1><1>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<111><1>>",
  "grammar": {
   "ok": "op<<111><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<111><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Field 'abstract_simplex' must be an App, got Atom"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<111>op<<1><0>>>",
  "grammar": {
   "ok": "op<<111>op<<1><0>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<111>op<<1><0>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "MetricSimplex child 1 must be an AbstractSimplex opcode <101>"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<111>op<<101><1><0><1>>op<<1><0>>>",
  "grammar": {
   "ok": "op<<111>op<<101><1><0><1>>op<<1><0>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<111>op<<101><1><0><1>>op<<1><0>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "MetricSimplex edge records must have opcode <110>"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<111>>",
  "grammar": {
   "ok": "op<<111>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<111>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "MetricSimplex opcode <111> requires at least an abstract simplex child"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1010><10>op<<1><0>><110><101><10>>",
  "grammar": {
   "ok": "op<<1010><10>op<<1><0>><110><101><10>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1010><10>op<<1><0>><110><101><10>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Deficit arithmetic violation: full (6) != sum (5) + deficit (2)"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1010><10><0><110><101><1>>",
  "grammar": {
   "ok": "op<<1010><10><0><110><101><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1010><10><0><110><101><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1010><10>op<<1><0><1>><110><101><1>>",
  "grammar": {
   "ok": "op<<1010><10>op<<1><0><1>><110><101><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1010><10>op<<1><0><1>><110><101><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "Vertex opcode <1> expects exactly 1 child, got 2"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1110><10><1><0><0>>",
  "grammar": {
   "ok": "op<<1110><10><1><0><0>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1110><10><1><0><0>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "OrbitValidationError",
   "text": "MalformedPrimitiveClaim: orbit asserting primitive flag <1> has minimal period 1 < 2"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1110><10><0><0><0>>",
  "grammar": {
   "ok": "op<<1110><10><0><0><0>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1110><10><0><0><0>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1110><10><10><0><1>>",
  "grammar": {
   "ok": "op<<1110><10><10><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1110><10><10><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "OrbitValidationError",
   "text": "Primitive flag must be '<0>' or '<1>', found '10'"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1110><11><1><0><1>>",
  "grammar": {
   "ok": "op<<1110><11><1><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1110><11><1><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "OrbitValidationError",
   "text": "Length consistency violation: declared period 3 but vertex sequence has length 2"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1110><11><1><0><1><10>>",
  "grammar": {
   "ok": "op<<1110><11><1><0><1><10>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1110><11><1><0><1><10>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1110><1>>",
  "grammar": {
   "ok": "op<<1110><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1110><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "OrbitRecord opcode <1110> requires period, primitive_flag, and vertices, got 1"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1101>op<<11010><10><11>>op<<1110><1><1><0>>>",
  "grammar": {
   "ok": "op<<1101>op<<11010><10><11>>op<<1110><1><1><0>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1101>op<<11010><10><11>>op<<1110><1><1><0>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1101>op<<1110><1><1><0>>>",
  "grammar": {
   "ok": "op<<1101>op<<1110><1><1><0>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1101>op<<1110><1><1><0>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "PeriodicOrbitTable child 1 must be ShiftSpec opcode <11010>"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1101>op<<11010><10><11>><1>>",
  "grammar": {
   "ok": "op<<1101>op<<11010><10><11>><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1101>op<<11010><10><11>><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Field 'orbit_record_0' must be an App, got Atom"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1101>op<<11010><10><11>>op<<1><0>>>",
  "grammar": {
   "ok": "op<<1101>op<<11010><10><11>>op<<1><0>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1101>op<<11010><10><11>>op<<1><0>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "PeriodicOrbitTable children must be OrbitRecord opcode <1110>"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<11010><10>>",
  "grammar": {
   "ok": "op<<11010><10>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<11010><10>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "ShiftSpec opcode <11010> requires alphabet_size and block_length, got 1"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1101>>",
  "grammar": {
   "ok": "op<<1101>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1101>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "PeriodicOrbitTable opcode <1101> requires at least a shift_spec child"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10010><1><0><1>>",
  "grammar": {
   "ok": "op<<10010><1><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10010><1><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "RationalValidationError",
   "text": "Canonical zero must be encoded as op<<10010><0><0><1>>, got sign=1, den=1"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10010><0><10><100>>",
  "grammar": {
   "ok": "op<<10010><0><10><100>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10010><0><10><100>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "RationalValidationError",
   "text": "Rational fraction not reduced: 2/4 has gcd 2 != 1"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10010><0><1><0>>",
  "grammar": {
   "ok": "op<<10010><0><1><0>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10010><0><1><0>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "RationalValidationError",
   "text": "Rational denominator must be strictly positive, got 0"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10010><11><1><1>>",
  "grammar": {
   "ok": "op<<10010><11><1><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10010><11><1><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "RationalValidationError",
   "text": "Rational sign_flag must be '<0>' or '<1>', got '11'"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10010><0><0><10>>",
  "grammar": {
   "ok": "op<<10010><0><0><10>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10010><0><0><10>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "RationalValidationError",
   "text": "Rational fraction not reduced: 0/2 has gcd 2 != 1"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10010><1><11><10>>",
  "grammar": {
   "ok": "op<<10010><1><11><10>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10010><1><11><10>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10010><0><1>>",
  "grammar": {
   "ok": "op<<10010><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10010><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "RationalValue requires sign, num, and den, got 2"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>op<<10011><0><1>op<<10010><0><1><1>>>op<<10011><1><0>op<<10010><0><1><1>>>>>",
  "grammar": {
   "ok": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>op<<10011><0><1>op<<10010><0><1><1>>>op<<10011><1><0>op<<10010><0><1><1>>>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>op<<10011><0><1>op<<10010><0><1><1>>>op<<10011><1><0>op<<10010><0><1><1>>>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><10>>op<<11>>>",
  "grammar": {
   "ok": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><10>>op<<11>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><10>>op<<11>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "DualWitnessError",
   "text": "InfeasibleDualWitness: non-zero duality gap (primal=1, dual=1/2)"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>op<<10011><0><1>op<<10010><0><1><1>>>>>",
  "grammar": {
   "ok": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>op<<10011><0><1>op<<10010><0><1><1>>>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>op<<10011><0><1>op<<10010><0><1><1>>>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "DualWitnessError",
   "text": "Flow conservation violated at vertex <0>: net circulation = -1 != 0"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<1>>>",
  "grammar": {
   "ok": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<1>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<1>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "DualWitnessError",
   "text": "flow_vector must be GraphContainer opcode <11>"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>op<<1><0>>>>",
  "grammar": {
   "ok": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>op<<1><0>>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>op<<1><0>>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "DualWitnessError",
   "text": "flow_vector entries must have opcode <10011>"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>op<<10011><0>op<<10010><0><1><1>>>>>",
  "grammar": {
   "ok": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>op<<10011><0>op<<10010><0><1><1>>>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>op<<10011><0>op<<10010><0><1><1>>>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "EdgeFlow requires u, v, flow_val, got 2"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10001>op<<10010><0><1><1>>>",
  "grammar": {
   "ok": "op<<10001>op<<10010><0><1><1>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10001>op<<10010><0><1><1>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "DualCertReceipt requires primal_mass, dual_mass, and flow_vector, got 1"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10000><0>op<<11>>op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>>>>",
  "grammar": {
   "ok": "op<<10000><0>op<<11>>op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10000><0>op<<11>>op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10000><0>op<<10><0><0>>op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>>>>",
  "grammar": {
   "ok": "op<<10000><0>op<<10><0><0>>op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10000><0>op<<10><0><0>>op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Irreflexivity violation: directed edge self-loop forbidden (0 -> 0)"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<10000><0>op<<11>>>",
  "grammar": {
   "ok": "op<<10000><0>op<<11>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<10000><0>op<<11>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "HarmonicPacket requires 3 children, got 2"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1111><0><1>op<<11110>>op<<11111>>>",
  "grammar": {
   "ok": "op<<1111><0><1>op<<11110>>op<<11111>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1111><0><1>op<<11110>>op<<11111>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1111><0><1>op<<11111>>op<<11111>>>",
  "grammar": {
   "ok": "op<<1111><0><1>op<<11111>>op<<11111>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1111><0><1>op<<11111>>op<<11111>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Adjunction child 3 must be UnitMap opcode <11110>"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1111><0><1>op<<11110>>op<<11110>>>",
  "grammar": {
   "ok": "op<<1111><0><1>op<<11110>>op<<11110>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1111><0><1>op<<11110>>op<<11110>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Adjunction child 4 must be CounitMap opcode <11111>"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1111><0><1>>",
  "grammar": {
   "ok": "op<<1111><0><1>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1111><0><1>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "AdjunctionPacket requires 4 children, got 2"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1111><0><1><0>op<<11111>>>",
  "grammar": {
   "ok": "op<<1111><0><1><0>op<<11111>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1111><0><1><0>op<<11111>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Field 'unit_map' must be an App, got Atom"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1100><0>>",
  "grammar": {
   "ok": "op<<1100><0>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1100><0>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1100>>",
  "grammar": {
   "ok": "op<<1100>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1100>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "TypedRefusal opcode <1100> requires exactly 1 code child"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1100>op<<1><0>>>",
  "grammar": {
   "ok": "op<<1100>op<<1><0>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1100>op<<1><0>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Field 'refusal_code' must be an Atom, got App"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1011><0><0><0>>",
  "grammar": {
   "ok": "op<<1011><0><0><0>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1011><0><0><0>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ArityError",
   "text": "HigherCell opcode <1011> requires 4 children"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<1011><0><0><0><0>>",
  "grammar": {
   "ok": "op<<1011><0><0><0><0>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<1011><0><0><0><0>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": "ok",
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<111111>op<<10><0><0>>>",
  "grammar": {
   "ok": "op<<111111>op<<10><0><0>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<111111>op<<10><0><0>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Irreflexivity violation: directed edge self-loop forbidden (0 -> 0)"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<11>op<<10><1><1>>>",
  "grammar": {
   "ok": "op<<11>op<<10><1><1>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<11>op<<10><1><1>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Irreflexivity violation: directed edge self-loop forbidden (1 -> 1)"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<op<<10><0><0>>>",
  "grammar": {
   "ok": "op<op<<10><0><0>>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<op<<10><0><0>>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "ValidationError",
   "text": "Irreflexivity violation: directed edge self-loop forbidden (0 -> 0)"
  },
  "tbnf": [
   true,
   null
  ]
 },
 {
  "text": "op<<101><11><0><1><10><11><100>>",
  "grammar": {
   "ok": "op<<101><11><0><1><10><11><100>>"
  },
  "grammar_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "no declared active alphabet for level 2 (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
   }
  ],
  "parser": {
   "ok": "op<<101><11><0><1><10><11><100>>"
  },
  "parser_active": [
   false,
   true,
   {
    "class": "ValueError",
    "text": "Activation check not defined for level 2"
   }
  ],
  "semantics": {
   "class": "SimplexValidationError",
   "text": "Dimension mismatch: declared dimension 3 requires 4 vertices, got 5"
  },
  "tbnf": [
   true,
   null
  ]
 }
]
"##;
