
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct JsonPath(pub String);

impl JsonPath {
    pub fn root() -> Self {
        JsonPath("$".into())
    }

    pub fn child(&self, key: &str) -> Self {
        JsonPath(format!("{}.{}", self.0, key))
    }

    pub fn index(&self, i: usize) -> Self {
        JsonPath(format!("{}[{}]", self.0, i))
    }

    pub fn parent(&self) -> Option<Self> {
        let s = &self.0;
        let last_dot = s.rfind('.');
        let last_bracket = s.rfind('[');
        match (last_dot, last_bracket) {
            (Some(d), Some(b)) => {
                let cut = d.max(b);
                Some(JsonPath(s[..cut].to_string()))
            }
            (Some(d), None) => Some(JsonPath(s[..d].to_string())),
            (None, Some(b)) => Some(JsonPath(s[..b].to_string())),
            (None, None) => None, // root has no parent
        }
    }

    pub fn depth(&self) -> usize {
        match self.0.as_str() {
            "$" => 0,
            s => s.matches('.').count() + s.matches('[').count(),
        }
    }

    pub fn is_ancestor_of(&self, other: &JsonPath) -> bool {
        other.0.starts_with(&self.0) && other.0.len() > self.0.len()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsonNodeType {
    Object,
    Array,
    Leaf,
}

#[derive(Debug, Clone)]
pub struct JsonNode {
    pub path: JsonPath,
    pub node_type: JsonNodeType,
    pub value: Option<String>,
    pub children: Vec<JsonPath>,
}

#[derive(Debug, Clone)]
pub struct JsonTreeSite {
    pub nodes: BTreeMap<JsonPath, JsonNode>,
    pub root: JsonPath,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TreeMorphism {
    pub source: JsonPath,
    pub target: JsonPath,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PresheafValue {
    Object(BTreeMap<String, PresheafValue>),
    Array(Vec<PresheafValue>),
    Scalar(String),
    Null,
}

impl PresheafValue {
    pub fn is_leaf(&self) -> bool {
        matches!(self, PresheafValue::Scalar(_) | PresheafValue::Null)
    }
}

#[derive(Debug, Clone)]
pub struct JsonPresheaf {
    pub site: JsonTreeSite,
    pub sections: BTreeMap<JsonPath, PresheafValue>,
}

#[derive(Debug, Clone)]
pub struct JsonStalk {
    pub path: JsonPath,
    pub value: PresheafValue,
    pub restriction_chain: Vec<TreeMorphism>,
}

#[derive(Debug, Clone)]
pub struct PathEvalResult {
    pub stalk: JsonStalk,
    pub resolved: bool,
    pub array_fiber: Option<usize>,
}

#[derive(Debug, Clone)]
pub struct PresheafVerdict {
    pub identity_preserved: bool,
    pub functoriality_holds: bool,
    pub sheaf_condition: bool,
    pub has_cycles: bool,
    pub h1_obstruction: f64,
    pub node_count: usize,
    pub max_depth: usize,
}

impl JsonTreeSite {
    pub fn from_value(root_value: &PresheafValue) -> Self {
        let mut nodes = BTreeMap::new();
        let root = JsonPath::root();
        Self::build_tree(&root, root_value, &mut nodes);
        JsonTreeSite { nodes, root }
    }

    fn build_tree(
        path: &JsonPath,
        value: &PresheafValue,
        nodes: &mut BTreeMap<JsonPath, JsonNode>,
    ) {
        match value {
            PresheafValue::Object(map) => {
                let children: Vec<JsonPath> = map.keys().map(|k| path.child(k)).collect();
                nodes.insert(
                    path.clone(),
                    JsonNode {
                        path: path.clone(),
                        node_type: JsonNodeType::Object,
                        value: None,
                        children: children.clone(),
                    },
                );
                map.iter().for_each(|(k, v)| {
                    let child_path = path.child(k);
                    Self::build_tree(&child_path, v, nodes);
                });
            }
            PresheafValue::Array(arr) => {
                let children: Vec<JsonPath> = (0..arr.len()).map(|i| path.index(i)).collect();
                nodes.insert(
                    path.clone(),
                    JsonNode {
                        path: path.clone(),
                        node_type: JsonNodeType::Array,
                        value: None,
                        children: children.clone(),
                    },
                );
                arr.iter().enumerate().for_each(|(i, v)| {
                    let child_path = path.index(i);
                    Self::build_tree(&child_path, v, nodes);
                });
            }
            PresheafValue::Scalar(s) => {
                nodes.insert(
                    path.clone(),
                    JsonNode {
                        path: path.clone(),
                        node_type: JsonNodeType::Leaf,
                        value: Some(s.clone()),
                        children: Vec::new(),
                    },
                );
            }
            PresheafValue::Null => {
                nodes.insert(
                    path.clone(),
                    JsonNode {
                        path: path.clone(),
                        node_type: JsonNodeType::Leaf,
                        value: None,
                        children: Vec::new(),
                    },
                );
            }
        }
    }

    pub fn all_morphisms(&self) -> Vec<TreeMorphism> {
        self.nodes
            .values()
            .flat_map(|node| {
                node.children.iter().map(move |child| TreeMorphism {
                    source: node.path.clone(),
                    target: child.clone(),
                })
            })
            .collect()
    }

    pub fn compose(f: &TreeMorphism, g: &TreeMorphism) -> Option<TreeMorphism> {
        match f.target == g.source {
            true => Some(TreeMorphism {
                source: f.source.clone(),
                target: g.target.clone(),
            }),
            false => None,
        }
    }

    pub fn max_depth(&self) -> usize {
        self.nodes.keys().map(|p| p.depth()).max().unwrap_or(0)
    }

    pub fn is_acyclic(&self) -> bool {
        let edges = self.all_morphisms().len();
        let vertices = self.nodes.len();
        vertices == 0 || edges == vertices - 1
    }
}

impl JsonPresheaf {
    pub fn from_value(root_value: PresheafValue) -> Self {
        let site = JsonTreeSite::from_value(&root_value);
        let mut sections = BTreeMap::new();
        Self::compute_sections(&site.root, &root_value, &mut sections);
        JsonPresheaf { site, sections }
    }

    fn compute_sections(
        path: &JsonPath,
        value: &PresheafValue,
        sections: &mut BTreeMap<JsonPath, PresheafValue>,
    ) {
        sections.insert(path.clone(), value.clone());
        match value {
            PresheafValue::Object(map) => {
                map.iter().for_each(|(k, v)| {
                    Self::compute_sections(&path.child(k), v, sections);
                });
            }
            PresheafValue::Array(arr) => {
                arr.iter().enumerate().for_each(|(i, v)| {
                    Self::compute_sections(&path.index(i), v, sections);
                });
            }
            _ => {} // Leaves have no children to recurse into
        }
    }

    pub fn section_at(&self, path: &JsonPath) -> Option<&PresheafValue> {
        self.sections.get(path)
    }

    pub fn restrict(
        &self,
        morphism: &TreeMorphism,
        section: &PresheafValue,
    ) -> Option<PresheafValue> {
        let target_str = &morphism.target.0;
        let source_str = &morphism.source.0;

        let suffix = &target_str[source_str.len()..];

        match section {
            PresheafValue::Object(map) => {
                let key = suffix.trim_start_matches('.');
                map.get(key).cloned()
            }
            PresheafValue::Array(arr) => {
                let idx_str = suffix.trim_start_matches('[').trim_end_matches(']');
                let idx: usize = idx_str.parse().ok()?;
                arr.get(idx).cloned()
            }
            _ => None, // Cannot restrict a leaf
        }
    }

    pub fn evaluate_path(&self, path_expr: &str) -> PathEvalResult {
        let target = JsonPath(path_expr.to_string());

        let chain = self.build_morphism_chain(&target);

        let mut current_value = match self.section_at(&self.site.root) {
            Some(v) => v.clone(),
            None => {
                return PathEvalResult {
                    stalk: JsonStalk {
                        path: target,
                        value: PresheafValue::Null,
                        restriction_chain: Vec::new(),
                    },
                    resolved: false,
                    array_fiber: None,
                };
            }
        };

        let mut resolved = true;
        chain
            .iter()
            .for_each(|morphism| match self.restrict(morphism, &current_value) {
                Some(v) => current_value = v,
                None => {
                    resolved = false;
                    current_value = PresheafValue::Null;
                }
            });

        let array_fiber = self.detect_array_fiber(&target);

        PathEvalResult {
            stalk: JsonStalk {
                path: target,
                value: current_value,
                restriction_chain: chain,
            },
            resolved,
            array_fiber,
        }
    }

    fn build_morphism_chain(&self, target: &JsonPath) -> Vec<TreeMorphism> {
        let mut chain = Vec::new();
        let mut current = target.clone();
        let mut ancestors = Vec::new();

        loop {
            match current.parent() {
                Some(parent) => {
                    ancestors.push((parent.clone(), current.clone()));
                    current = parent;
                }
                None => break,
            }
        }

        ancestors.reverse();
        ancestors.iter().for_each(|(src, tgt)| {
            chain.push(TreeMorphism {
                source: src.clone(),
                target: tgt.clone(),
            });
        });

        chain
    }

    fn detect_array_fiber(&self, path: &JsonPath) -> Option<usize> {
        let s = &path.0;
        match s.ends_with(']') {
            true => {
                let start = s.rfind('[')?;
                s[start + 1..s.len() - 1].parse().ok()
            }
            false => None,
        }
    }

    pub fn verify(&self) -> PresheafVerdict {
        let identity_preserved = self.site.nodes.keys().all(|path| {
            let section = self.section_at(path);
            section.is_some() // Every node has a section
        });

        let morphisms = self.site.all_morphisms();
        let functoriality_holds = morphisms.iter().all(|f| {
            morphisms.iter().filter(|g| f.target == g.source).all(|g| {
                let section_at_source = self.section_at(&f.source);
                match section_at_source {
                    Some(s) => {
                        let composed = JsonTreeSite::compose(f, g);
                        let direct = composed
                            .as_ref()
                            .and_then(|comp| self.section_at(&comp.target));

                        let step1 = self.restrict(f, s); // F(f): F(a) → F(b)
                        let step2 = step1.as_ref().and_then(|s1| self.restrict(g, s1)); // F(g): F(b) → F(c)

                        match (direct, step2) {
                            (Some(d), Some(s2)) => *d == s2,
                            (None, None) => true,
                            _ => false,
                        }
                    }
                    None => true, // No section, vacuously true
                }
            })
        });

        let is_acyclic = self.site.is_acyclic();

        PresheafVerdict {
            identity_preserved,
            functoriality_holds,
            sheaf_condition: is_acyclic,
            has_cycles: !is_acyclic,
            h1_obstruction: match is_acyclic {
                true => 0.0,
                false => 1.0,
            },
            node_count: self.site.nodes.len(),
            max_depth: self.site.max_depth(),
        }
    }

    pub fn array_fiber_selection(
        &self,
        array_path: &JsonPath,
        index: usize,
    ) -> Option<PresheafValue> {
        let section = self.section_at(array_path)?;
        match section {
            PresheafValue::Array(arr) => arr.get(index).cloned(),
            _ => None,
        }
    }

    pub fn all_leaf_stalks(&self) -> Vec<JsonStalk> {
        self.site
            .nodes
            .values()
            .filter(|n| n.node_type == JsonNodeType::Leaf)
            .map(|n| {
                let chain = self.build_morphism_chain(&n.path);
                JsonStalk {
                    path: n.path.clone(),
                    value: self
                        .section_at(&n.path)
                        .cloned()
                        .unwrap_or(PresheafValue::Null),
                    restriction_chain: chain,
                }
            })
            .collect()
    }

    pub fn wildcard_path(&self, array_path: &JsonPath, child_key: &str) -> Vec<PathEvalResult> {
        let node = match self.site.nodes.get(array_path) {
            Some(n) => n,
            None => return Vec::new(),
        };

        node.children
            .iter()
            .enumerate()
            .filter_map(|(i, child_path)| {
                let target = child_path.child(child_key);
                let result = self.evaluate_path(&target.0);
                match result.resolved {
                    true => Some(result),
                    false => None,
                }
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_document() -> PresheafValue {
        PresheafValue::Object(BTreeMap::from([(
            "store".into(),
            PresheafValue::Object(BTreeMap::from([
                (
                    "book".into(),
                    PresheafValue::Array(vec![
                        PresheafValue::Object(BTreeMap::from([
                            ("title".into(), PresheafValue::Scalar("Moby Dick".into())),
                            ("price".into(), PresheafValue::Scalar("8.99".into())),
                        ])),
                        PresheafValue::Object(BTreeMap::from([
                            ("title".into(), PresheafValue::Scalar("Ulysses".into())),
                            ("price".into(), PresheafValue::Scalar("12.99".into())),
                        ])),
                    ]),
                ),
                ("name".into(), PresheafValue::Scalar("Bookshop".into())),
            ])),
        )]))
    }

    #[test]
    fn test_presheaf_identity_axiom() {
        let psh = JsonPresheaf::from_value(sample_document());
        let verdict = psh.verify();
        assert!(
            verdict.identity_preserved,
            "F(id_n) = id_{{F(n)}} must hold for all nodes"
        );
    }

    #[test]
    fn test_presheaf_functoriality_axiom() {
        let psh = JsonPresheaf::from_value(sample_document());
        let verdict = psh.verify();
        assert!(
            verdict.functoriality_holds,
            "F(g∘f) = F(f)∘F(g) must hold for all composable morphisms"
        );
    }

    #[test]
    fn test_presheaf_section_count() {
        let psh = JsonPresheaf::from_value(sample_document());
        assert!(
            psh.site.nodes.len() >= 10,
            "Tree site should have at least 10 nodes, got {}",
            psh.site.nodes.len()
        );
    }

    #[test]
    fn test_tree_acyclicity_implies_sheaf() {
        let psh = JsonPresheaf::from_value(sample_document());
        let verdict = psh.verify();
        assert!(
            verdict.sheaf_condition,
            "H¹(Tree(J), F) = 0 for tree-structured JSON"
        );
        assert!(!verdict.has_cycles, "No cycles in tree site");
        assert!(
            verdict.h1_obstruction < 1e-10,
            "H¹ obstruction must be zero for trees"
        );
    }

    #[test]
    fn test_tree_edge_count() {
        let psh = JsonPresheaf::from_value(sample_document());
        let edges = psh.site.all_morphisms().len();
        let vertices = psh.site.nodes.len();
        assert_eq!(
            edges,
            vertices - 1,
            "|E| = |V| - 1 for a tree: {} edges, {} vertices",
            edges,
            vertices
        );
    }

    #[test]
    fn test_path_to_leaf_is_stalk() {
        let psh = JsonPresheaf::from_value(sample_document());
        let result = psh.evaluate_path("$.store.name");
        assert!(result.resolved, "$.store.name should resolve");
        assert_eq!(
            result.stalk.value,
            PresheafValue::Scalar("Bookshop".into()),
            "Stalk at $.store.name = 'Bookshop'"
        );
    }

    #[test]
    fn test_path_to_nested_leaf() {
        let psh = JsonPresheaf::from_value(sample_document());
        let result = psh.evaluate_path("$.store.book[0].title");
        assert!(result.resolved, "$.store.book[0].title should resolve");
        assert_eq!(
            result.stalk.value,
            PresheafValue::Scalar("Moby Dick".into()),
            "Stalk at $.store.book[0].title = 'Moby Dick'"
        );
    }

    #[test]
    fn test_path_to_intermediate_node() {
        let psh = JsonPresheaf::from_value(sample_document());
        let result = psh.evaluate_path("$.store");
        assert!(result.resolved, "$.store should resolve");
        match &result.stalk.value {
            PresheafValue::Object(map) => {
                assert!(map.contains_key("book"), "store sub-document has 'book'");
                assert!(map.contains_key("name"), "store sub-document has 'name'");
            }
            other => panic!("Expected Object at $.store, got {:?}", other),
        }
    }

    #[test]
    fn test_path_restriction_chain_length() {
        let psh = JsonPresheaf::from_value(sample_document());
        let result = psh.evaluate_path("$.store.book[0].title");
        assert_eq!(
            result.stalk.restriction_chain.len(),
            4,
            "$.store.book[0].title requires 4 restriction steps"
        );
    }

    #[test]
    fn test_path_functoriality_equals_direct_lookup() {
        let psh = JsonPresheaf::from_value(sample_document());

        let via_path = psh.evaluate_path("$.store.book[1].price");

        let target = JsonPath("$.store.book[1].price".into());
        let direct = psh.section_at(&target);

        assert!(via_path.resolved, "Path should resolve");
        assert_eq!(
            Some(&via_path.stalk.value),
            direct,
            "Functorial composition F(f)∘F(g) must equal direct F(g∘f)"
        );
    }

    #[test]
    fn test_missing_path_returns_null() {
        let psh = JsonPresheaf::from_value(sample_document());
        let result = psh.evaluate_path("$.store.nonexistent");
        assert!(!result.resolved, "Nonexistent path should not resolve");
        assert_eq!(
            result.stalk.value,
            PresheafValue::Null,
            "Missing stalk = Null (empty colimit)"
        );
    }

    #[test]
    fn test_array_fiber_selection() {
        let psh = JsonPresheaf::from_value(sample_document());
        let array_path = JsonPath("$.store.book".into());

        let fiber_0 = psh.array_fiber_selection(&array_path, 0);
        let fiber_1 = psh.array_fiber_selection(&array_path, 1);

        assert!(fiber_0.is_some(), "Fiber 0 should exist");
        assert!(fiber_1.is_some(), "Fiber 1 should exist");

        match fiber_0.unwrap() {
            PresheafValue::Object(map) => {
                assert_eq!(
                    map.get("title"),
                    Some(&PresheafValue::Scalar("Moby Dick".into())),
                    "Fiber 0 title = 'Moby Dick'"
                );
            }
            other => panic!("Expected Object for fiber 0, got {:?}", other),
        }
    }

    #[test]
    fn test_array_out_of_bounds_fiber() {
        let psh = JsonPresheaf::from_value(sample_document());
        let array_path = JsonPath("$.store.book".into());
        let fiber = psh.array_fiber_selection(&array_path, 99);
        assert!(fiber.is_none(), "Out-of-bounds fiber should be None");
    }

    #[test]
    fn test_array_fiber_detected_in_path() {
        let psh = JsonPresheaf::from_value(sample_document());
        let result = psh.evaluate_path("$.store.book[0]");
        assert_eq!(
            result.array_fiber,
            Some(0),
            "Path $.store.book[0] should detect fiber index 0"
        );
    }

    #[test]
    fn test_wildcard_path_all_titles() {
        let psh = JsonPresheaf::from_value(sample_document());
        let array_path = JsonPath("$.store.book".into());
        let results = psh.wildcard_path(&array_path, "title");
        assert_eq!(
            results.len(),
            2,
            "$.store.book[*].title should yield 2 results"
        );

        let titles: Vec<&PresheafValue> = results.iter().map(|r| &r.stalk.value).collect();
        assert!(titles.contains(&&PresheafValue::Scalar("Moby Dick".into())));
        assert!(titles.contains(&&PresheafValue::Scalar("Ulysses".into())));
    }

    #[test]
    fn test_all_leaf_stalks() {
        let psh = JsonPresheaf::from_value(sample_document());
        let stalks = psh.all_leaf_stalks();
        assert!(
            stalks.len() >= 5,
            "Should have at least 5 leaf stalks, got {}",
            stalks.len()
        );
        stalks.iter().for_each(|s| {
            assert!(
                s.value.is_leaf(),
                "Leaf stalk at {:?} should be a scalar or null",
                s.path
            );
        });
    }

    #[test]
    fn test_root_section_is_full_document() {
        let doc = sample_document();
        let psh = JsonPresheaf::from_value(doc.clone());
        let root_section = psh.section_at(&JsonPath::root());
        assert_eq!(
            root_section,
            Some(&doc),
            "F($) = entire document (global section = root section)"
        );
    }

    #[test]
    fn test_full_presheaf_verification() {
        let psh = JsonPresheaf::from_value(sample_document());
        let v = psh.verify();
        assert!(v.identity_preserved, "Identity axiom");
        assert!(v.functoriality_holds, "Functoriality axiom");
        assert!(v.sheaf_condition, "Sheaf condition (tree acyclicity)");
        assert!(!v.has_cycles, "No cycles");
        assert!(v.h1_obstruction < 1e-10, "H¹ = 0");
        assert!(v.node_count >= 10, "Node count");
        assert!(v.max_depth >= 4, "Max depth >= 4 for nested document");
    }
}
