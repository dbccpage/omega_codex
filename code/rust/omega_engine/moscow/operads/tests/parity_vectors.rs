use omega_moscow_operads::omega_operad_canon::OperadColour;
use omega_moscow_operads::parity::{load_parity_vectors, verify_canon_parity};
use omega_moscow_operads::subcolours::{
    check_exact_subcolour, check_facet_names, check_port_refines_base, check_tree_refines_coarse,
    erase, parse_port, parse_subcolour, refines, LifecycleFacets,
};

#[test]
fn canon_c10_and_subcolours_op18_match_parity_vectors() {
    let root = load_parity_vectors().expect("load parity_vectors.json");
    verify_canon_parity(&root).expect("canon parity");

    let sec = &root["subcolours_op18"];
    assert_eq!(sec["authority_effect"].as_str(), Some("None"));
    let cases = sec["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 17);

    for case in cases {
        let case_id = case["case_id"].as_str().unwrap();
        let kind = case["kind"].as_str().unwrap();
        let expected_outcome = case["expected_outcome"].as_str().unwrap();
        let expected_refusal = case["expected_refusal"].as_str();

        match kind {
            "port_base" => {
                let expected_base =
                    OperadColour::from_name(case["expected_base"].as_str().unwrap()).unwrap();
                let res = check_port_refines_base(expected_base, &case["actual"]);
                match expected_outcome {
                    "OK" => {
                        let port = res.unwrap_or_else(|e| panic!("{case_id} failed: {e}"));
                        assert_eq!(
                            erase(port).as_str(),
                            case["erased_base"].as_str().unwrap(),
                            "{case_id} erased_base mismatch"
                        );
                        if port.is_subcolour() {
                            assert!(refines(&case["actual"], expected_base));
                        }
                    }
                    "REFUSED" => {
                        let err = res.expect_err(&format!("{case_id} should refuse"));
                        assert_eq!(err.code.as_str(), expected_refusal.unwrap(), "{case_id}");
                    }
                    other => panic!("unexpected outcome {other}"),
                }
            }
            "strict_sub" => {
                let res = parse_subcolour(&case["actual"]);
                assert_eq!(expected_outcome, "REFUSED");
                let err = res.expect_err(&format!("{case_id} should refuse"));
                assert_eq!(err.code.as_str(), expected_refusal.unwrap(), "{case_id}");
                assert!(parse_port(&case["actual"]).is_ok());
            }
            "exact_sub" => {
                let res = check_exact_subcolour(&case["expected_sub"], &case["actual"]);
                assert_eq!(expected_outcome, "REFUSED");
                let err = res.expect_err(&format!("{case_id} should refuse"));
                assert_eq!(err.code.as_str(), expected_refusal.unwrap(), "{case_id}");
            }
            "tree_refines" => {
                let fine_leaves = case["fine_leaves"].as_array().unwrap();
                let fine_root = &case["fine_root"];
                let coarse_inputs: Vec<OperadColour> = case["coarse_inputs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|v| OperadColour::from_name(v.as_str().unwrap()).unwrap())
                    .collect();
                let coarse_output =
                    OperadColour::from_name(case["coarse_output"].as_str().unwrap()).unwrap();
                let res = check_tree_refines_coarse(
                    fine_leaves,
                    fine_root,
                    &coarse_inputs,
                    coarse_output,
                );
                match expected_outcome {
                    "OK" => res.unwrap_or_else(|e| panic!("{case_id} failed: {e}")),
                    "REFUSED" => {
                        let err = res.expect_err(&format!("{case_id} should refuse"));
                        assert_eq!(err.code.as_str(), expected_refusal.unwrap(), "{case_id}");
                    }
                    other => panic!("unexpected outcome {other}"),
                }
            }
            "facet_names" => {
                let arr = case["facets"].as_array().unwrap();
                let res = check_facet_names(arr);
                match expected_outcome {
                    "OK" => res.unwrap_or_else(|e| panic!("{case_id} failed: {e}")),
                    "REFUSED" => {
                        let err = res.expect_err(&format!("{case_id} should refuse"));
                        assert_eq!(err.code.as_str(), expected_refusal.unwrap(), "{case_id}");
                    }
                    other => panic!("unexpected outcome {other}"),
                }
            }
            "lifecycle" => {
                let lf = LifecycleFacets::parse(&case["mapping"]).unwrap();
                assert_eq!(expected_outcome, "OK");
                assert_eq!(
                    lf.is_executable(),
                    case["expected_executable"].as_bool().unwrap(),
                    "{case_id} executable mismatch"
                );
            }
            other => panic!("unexpected kind {other}"),
        }
    }
}
