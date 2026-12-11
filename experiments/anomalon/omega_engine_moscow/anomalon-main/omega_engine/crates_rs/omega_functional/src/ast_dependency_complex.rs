//! Dependency complex of a parsed Python source set, with exact weights.
//!
//! AuthorityEffect: None.
//!
//! The Python front end parses source with its own `ast` module and sends the
//! module names, the raw import names of each module and any syntax defects.
//! This module builds the oriented 1-complex of resolved imports, its
//! transitive triangles, the boundary matrices `d0` (edges x modules) and `d1`
//! (faces x edges), and the edge defect cochain `omega`. All weights are exact
//! rationals: a layer violation weighs 3/2, a mutual import 1, and the syntax
//! defect weights are spread evenly over the edges.
//!
//! The import names of one module are read in sorted order, so edge order is
//! fixed by the input. The complex is a projection of the declared source set,
//! not a whole-repository dependency claim.

use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};

/// One syntax defect found by the Python parser, in parser order.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SyntaxDefectV1 {
    pub defect_type: String,
    pub source_module: String,
    /// Exact rational weight as a wire string, for example `"2"`.
    pub weight: String,
}

/// The parsed source carrier sent by the Python front end.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AstDependencyRequestV1 {
    /// Module names in carrier order (the Python parser sorts them).
    pub modules: Vec<String>,
    /// Raw import names of each module.
    pub imports: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub syntax_defects: Vec<SyntaxDefectV1>,
    /// Layer rank of a dotted name part; a lower rank must not import a higher one.
    pub layer_ranks: BTreeMap<String, i64>,
}

/// The built complex. Rationals are wire strings such as `"3/2"`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AstDependencyComplexV1 {
    pub modules: Vec<String>,
    pub edges: Vec<[usize; 2]>,
    pub edge_defects: Vec<String>,
    pub faces: Vec<[usize; 3]>,
    pub defect_descriptions: Vec<String>,
    pub d0: Vec<Vec<String>>,
    pub d1: Vec<Vec<String>>,
    pub omega: Vec<String>,
    pub authority_effect: &'static str,
}

/// The layer rank of the first dotted part that has one.
pub fn module_layer(module: &str, ranks: &BTreeMap<String, i64>) -> Option<i64> {
    module.split('.').find_map(|part| ranks.get(part).copied())
}

/// The first known module the import names: itself, a prefix of it, or a dotted suffix.
pub fn resolve_target_module<'a>(target: &str, known: &'a [String]) -> Option<&'a str> {
    known
        .iter()
        .find(|module| {
            target == module.as_str()
                || target
                    .strip_prefix(module.as_str())
                    .is_some_and(|rest| rest.starts_with('.'))
                || module
                    .strip_suffix(target)
                    .is_some_and(|head| head.ends_with('.'))
        })
        .map(String::as_str)
}

fn parse_weight(text: &str) -> Result<BigRational, String> {
    BigRational::from_str(text)
        .map_err(|_| format!("AST_SYNTAX_WEIGHT_INVALID: {text:?} is not an exact rational"))
}

fn wire(value: &BigRational) -> String {
    value.to_string()
}

fn wire_row(row: &[BigRational]) -> Vec<String> {
    row.iter().map(wire).collect()
}

/// Build the complex. Refuses a request whose import map and module list disagree.
pub fn build(request: &AstDependencyRequestV1) -> Result<AstDependencyComplexV1, String> {
    let modules = &request.modules;
    let index: BTreeMap<&str, usize> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.as_str(), i))
        .collect();
    if index.len() != modules.len() {
        return Err("AST_MODULES_DUPLICATE: module names must be distinct".to_owned());
    }
    if let Some(unknown) = request
        .imports
        .keys()
        .find(|k| !index.contains_key(k.as_str()))
    {
        return Err(format!(
            "AST_IMPORTS_UNKNOWN_MODULE: imports name {unknown:?}, which is not a module"
        ));
    }
    let import_sets: BTreeMap<&str, BTreeSet<&str>> = request
        .imports
        .iter()
        .map(|(k, v)| (k.as_str(), v.iter().map(String::as_str).collect()))
        .collect();
    let mut descriptions: Vec<String> = request
        .syntax_defects
        .iter()
        .map(|d| format!("defect:{}:{}", d.defect_type, d.source_module))
        .collect();
    let layer_weight = BigRational::new(BigInt::from(3), BigInt::from(2));

    let mut edges: Vec<[usize; 2]> = Vec::new();
    let mut weights: Vec<BigRational> = Vec::new();
    for source in modules {
        let Some(targets) = import_sets.get(source.as_str()) else {
            continue;
        };
        let source_idx = index[source.as_str()];
        let source_layer = module_layer(source, &request.layer_ranks);
        for target in targets {
            let Some(matched) = resolve_target_module(target, modules) else {
                continue;
            };
            if matched == source {
                continue;
            }
            let target_idx = index[matched];
            let target_layer = module_layer(matched, &request.layer_ranks);
            let mut weight = BigRational::zero();
            if let (Some(s), Some(t)) = (source_layer, target_layer) {
                if s < t {
                    descriptions.push(format!("defect:clean_arch_violation:{source}->{matched}"));
                    weight += &layer_weight;
                }
            }
            let mutual = import_sets
                .get(matched)
                .is_some_and(|set| set.contains(source.as_str()));
            if mutual {
                if source_idx < target_idx {
                    descriptions.push(format!("defect:circular_import:{source}<->{matched}"));
                }
                weight += BigRational::one();
            }
            edges.push([source_idx, target_idx]);
            weights.push(weight);
        }
    }

    if edges.is_empty() {
        for i in 0..modules.len().saturating_sub(1) {
            edges.push([i, i + 1]);
            weights.push(BigRational::zero());
        }
        if edges.is_empty() && !modules.is_empty() {
            edges.push([0, 0]);
            weights.push(BigRational::zero());
        }
    }

    // Later duplicates win, as a Python dict comprehension does.
    let mut edge_to_idx: BTreeMap<[usize; 2], usize> = BTreeMap::new();
    for (i, edge) in edges.iter().enumerate() {
        edge_to_idx.insert(*edge, i);
    }
    let mut faces: Vec<[usize; 3]> = Vec::new();
    for &[u, v] in &edges {
        for &[v2, w] in &edges {
            if v2 == v {
                if let Some(&uw) = edge_to_idx.get(&[u, w]) {
                    faces.push([edge_to_idx[&[u, v]], edge_to_idx[&[v, w]], uw]);
                }
            }
        }
    }

    let zero = BigRational::zero();
    let one = BigRational::one();
    let minus_one = -BigRational::one();
    let mut d0 = vec![vec![zero.clone(); modules.len()]; edges.len()];
    for (row, &[u, v]) in d0.iter_mut().zip(&edges) {
        if u != v {
            row[u] = minus_one.clone();
            row[v] = one.clone();
        }
    }
    let d1 = if faces.is_empty() {
        vec![vec![zero.clone(); edges.len()]]
    } else {
        let mut d1 = vec![vec![zero.clone(); edges.len()]; faces.len()];
        for (row, &[e1, e2, e3]) in d1.iter_mut().zip(&faces) {
            row[e1] = one.clone();
            row[e2] = one.clone();
            row[e3] = minus_one.clone();
        }
        d1
    };

    let mut omega = weights.clone();
    if !request.syntax_defects.is_empty() {
        let mut total = BigRational::zero();
        for defect in &request.syntax_defects {
            total += parse_weight(&defect.weight)?;
        }
        let spread = total / BigRational::from_integer(BigInt::from(omega.len().max(1)));
        for value in &mut omega {
            *value += &spread;
        }
    }

    Ok(AstDependencyComplexV1 {
        modules: modules.clone(),
        edges,
        edge_defects: wire_row(&weights),
        faces,
        defect_descriptions: descriptions,
        d0: d0.iter().map(|row| wire_row(row)).collect(),
        d1: d1.iter().map(|row| wire_row(row)).collect(),
        omega: wire_row(&omega),
        authority_effect: "None",
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn request(value: serde_json::Value) -> AstDependencyRequestV1 {
        serde_json::from_value(value).expect("request")
    }

    fn ranks() -> serde_json::Value {
        json!({"domain": 1, "use_cases": 2, "infrastructure": 4})
    }

    #[test]
    fn layer_violation_weighs_three_halves() {
        let built = build(&request(json!({
            "modules": ["domain.entity", "infrastructure.db"],
            "imports": {"domain.entity": ["infrastructure.db", "infrastructure.db.query_db"],
                        "infrastructure.db": []},
            "layer_ranks": ranks(),
        })))
        .unwrap();
        assert_eq!(built.edges, vec![[0, 1], [0, 1]]);
        assert_eq!(built.edge_defects, vec!["3/2", "3/2"]);
        assert_eq!(
            built.defect_descriptions,
            vec![
                "defect:clean_arch_violation:domain.entity->infrastructure.db",
                "defect:clean_arch_violation:domain.entity->infrastructure.db",
            ]
        );
        assert_eq!(built.d0, vec![vec!["-1", "1"], vec!["-1", "1"]]);
        assert_eq!(built.d1, vec![vec!["0", "0"]]);
    }

    #[test]
    fn mutual_import_is_one_and_named_once() {
        let built = build(&request(json!({
            "modules": ["module_a", "module_b"],
            "imports": {"module_a": ["module_b", "module_b.func_b"],
                        "module_b": ["module_a", "module_a.func_a"]},
            "layer_ranks": ranks(),
        })))
        .unwrap();
        assert_eq!(built.edges, vec![[0, 1], [0, 1], [1, 0], [1, 0]]);
        assert_eq!(built.edge_defects, vec!["1", "1", "1", "1"]);
        assert_eq!(
            built.defect_descriptions,
            vec![
                "defect:circular_import:module_a<->module_b",
                "defect:circular_import:module_a<->module_b",
            ]
        );
    }

    #[test]
    fn empty_imports_get_a_zero_chain_and_a_single_module_a_loop() {
        let chain = build(&request(json!({
            "modules": ["a", "b", "c"], "imports": {"a": [], "b": [], "c": []},
            "layer_ranks": {},
        })))
        .unwrap();
        assert_eq!(chain.edges, vec![[0, 1], [1, 2]]);
        assert_eq!(chain.edge_defects, vec!["0", "0"]);
        let single = build(&request(json!({
            "modules": ["a"], "imports": {"a": []}, "layer_ranks": {},
        })))
        .unwrap();
        assert_eq!(single.edges, vec![[0, 0]]);
        assert_eq!(single.d0, vec![vec!["0"]]);
    }

    #[test]
    fn a_transitive_triangle_is_a_face() {
        let built = build(&request(json!({
            "modules": ["a", "b", "c"],
            "imports": {"a": ["b", "c"], "b": ["c"], "c": []},
            "layer_ranks": {},
        })))
        .unwrap();
        assert_eq!(built.edges, vec![[0, 1], [0, 2], [1, 2]]);
        assert_eq!(built.faces, vec![[0, 2, 1]]);
        assert_eq!(built.d1, vec![vec!["1", "-1", "1"]]);
    }

    #[test]
    fn syntax_weights_spread_exactly_over_the_edges() {
        let built = build(&request(json!({
            "modules": ["a", "b", "c", "d"],
            "imports": {"a": [], "b": [], "c": [], "d": []},
            "syntax_defects": [{"defect_type": "syntax_error", "source_module": "b", "weight": "2"}],
            "layer_ranks": {},
        })))
        .unwrap();
        assert_eq!(built.defect_descriptions, vec!["defect:syntax_error:b"]);
        assert_eq!(built.edge_defects, vec!["0", "0", "0"]);
        assert_eq!(built.omega, vec!["2/3", "2/3", "2/3"]);
    }

    #[test]
    fn resolution_matches_prefix_and_dotted_suffix_only() {
        let known = vec!["pkg.mod".to_owned(), "other".to_owned()];
        assert_eq!(resolve_target_module("pkg.mod.X", &known), Some("pkg.mod"));
        assert_eq!(resolve_target_module("mod", &known), Some("pkg.mod"));
        assert_eq!(resolve_target_module("pkg.modx", &known), None);
        assert_eq!(resolve_target_module("od", &known), None);
    }

    #[test]
    fn refuses_unknown_import_owner_and_bad_weight() {
        let unknown = build(&request(json!({
            "modules": ["a"], "imports": {"z": []}, "layer_ranks": {},
        })));
        assert!(unknown
            .unwrap_err()
            .starts_with("AST_IMPORTS_UNKNOWN_MODULE"));
        let weight = build(&request(json!({
            "modules": ["a"], "imports": {"a": []},
            "syntax_defects": [{"defect_type": "syntax_error", "source_module": "a", "weight": "x"}],
            "layer_ranks": {},
        })));
        assert!(weight.unwrap_err().starts_with("AST_SYNTAX_WEIGHT_INVALID"));
    }

    #[test]
    fn matches_the_frozen_python_builder() {
        let golden: serde_json::Value =
            serde_json::from_str(include_str!("ast_dependency_complex_golden.json")).unwrap();
        for entry in golden["cases"].as_array().unwrap() {
            let built = build(&request(entry["request"].clone())).unwrap();
            let mut got = serde_json::to_value(built).unwrap();
            got.as_object_mut().unwrap().remove("authority_effect");
            assert_eq!(got, entry["complex"], "request {}", entry["request"]);
        }
    }
}
