
use crate::types::ir::IR;
use anyhow::Result;
use tracing::info;

pub struct U;

impl U {
    pub fn lift(file_path: &str, _source_code: &str) -> Result<IR> {
        info!(
            event = "kernel.functor.U",
            step = 5,
            service = "omega_core",
            module = "omega_core::functors::u",
            function = "u_map",
            file = "omega_core/src/functors/u.rs"
        );

        use crate::types::ir::{LiteralKind, Node};

        Ok(IR {
            file_path: file_path.to_string(),
            root: Node::Module {
                body: vec![Node::Literal {
                    kind: LiteralKind::Integer,
                }],
            },
        })
    }
}

pub trait Functor1 {
    type Wrap<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        A: 'static,
        F: FnMut(A) -> B + 'static;
}

pub struct VecF;

impl Functor1 for VecF {
    type Wrap<A> = Vec<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        F: FnMut(A) -> B + 'static,
    {
        fa.into_iter().map(f).collect()
    }
}

pub struct OptionF;

impl Functor1 for OptionF {
    type Wrap<A> = Option<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        F: FnMut(A) -> B + 'static,
    {
        fa.map(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_vecf_identity_law() {
        let fa = vec![1, 2, 3];
        let id_mapped = VecF::fmap(fa.clone(), |x| x);
        assert_eq!(fa, id_mapped, "VecF must obey the functor identity law");
    }

    #[test]
    fn test_vecf_composition_law() {
        let fa = vec![1, 2, 3];

        let composite_mapped = VecF::fmap(fa.clone(), |x: i32| (x + 1) * 2);
        let sequential_mapped = VecF::fmap(VecF::fmap(fa, |x: i32| x + 1), |x| x * 2);

        assert_eq!(
            composite_mapped, sequential_mapped,
            "VecF must obey the functor composition law"
        );
    }

    pub struct EvilVecF;
    impl Functor1 for EvilVecF {
        type Wrap<A> = Vec<A>;
        fn fmap<A, B, F>(mut fa: Self::Wrap<A>, mut f: F) -> Self::Wrap<B>
        where
            F: FnMut(A) -> B + 'static,
        {
            if !fa.is_empty() {
                fa.remove(0);
            }
            fa.into_iter().map(|a| f(a)).collect()
        }
    }

    #[test]
    #[should_panic(expected = "Functor identity law broken!")]
    fn red_team_evil_functor_identity_violation() {
        let fa = vec![1, 2, 3];
        let id_mapped = EvilVecF::fmap(fa.clone(), |x| x);
        if fa != id_mapped {
            panic!("Functor identity law broken!");
        }
    }

    #[test]
    fn test_optionf_identity_law() {
        let some = Some(42);
        let mapped = OptionF::fmap(some, |x| x);
        assert_eq!(mapped, Some(42), "OptionF must obey identity law on Some");

        let none: Option<i32> = None;
        let mapped_none = OptionF::fmap(none, |x| x);
        assert_eq!(mapped_none, None, "OptionF must obey identity law on None");
    }

    #[test]
    fn test_optionf_composition_law() {
        let fa = Some(5);
        let composite = OptionF::fmap(fa, |x: i32| (x + 1) * 2);
        let sequential = OptionF::fmap(OptionF::fmap(Some(5), |x: i32| x + 1), |x| x * 2);
        assert_eq!(composite, sequential, "OptionF must obey composition law");
    }

    #[test]
    fn test_optionf_none_propagation() {
        let none: Option<i32> = None;
        let mapped = OptionF::fmap(none, |x| x * 2);
        assert_eq!(mapped, None, "OptionF should propagate None");
    }

    #[test]
    fn test_vecf_empty() {
        let fa: Vec<i32> = vec![];
        let mapped = VecF::fmap(fa, |x| x * 2);
        assert_eq!(mapped, Vec::<i32>::new());
    }

    #[test]
    fn test_vecf_type_change() {
        let fa = vec![1, 2, 3];
        let mapped = VecF::fmap(fa, |x: i32| x.to_string());
        assert_eq!(mapped, vec!["1", "2", "3"]);
    }
}

use pyo3::prelude::*;
use std::collections::HashMap;
#[pyclass]
#[derive(Clone, Debug)]
pub struct Schema {
    pub entities: Vec<String>,
    pub relations: HashMap<String, (String, String)>, // Name -> (Dom, Cod)
    pub attributes: HashMap<String, (String, String)>, // Name -> (Dom, Type)
}

#[pyclass]
pub struct Acset {
    schema: Schema,
    parts: HashMap<String, usize>,
    subparts: HashMap<String, Vec<usize>>,
}
#[pymethods]
impl Schema {
    #[new]
    fn new() -> Self {
        Schema {
            entities: Vec::new(),
            relations: HashMap::new(),
            attributes: HashMap::new(),
        }
    }

    fn add_entity(&mut self, name: String) {
        if !self.entities.contains(&name) {
            self.entities.push(name);
        }
    }

    fn add_relation(&mut self, name: String, dom: String, cod: String) {
        self.relations.insert(name, (dom, cod));
    }

    fn __repr__(&self) -> String {
        format!(
            "Schema(entities={:?}, relations={:?})",
            self.entities, self.relations
        )
    }
}

#[pymethods]
impl Acset {
    #[new]
    fn new(schema: Schema) -> Self {
        Acset {
            schema,
            parts: HashMap::new(),
            subparts: HashMap::new(),
        }
    }

    fn add_part(&mut self, entity: String) -> PyResult<usize> {
        if !self.schema.entities.contains(&entity) {
            return Err(PyErr::new::<pyo3::exceptions::PyValueError, _>(format!(
                "Entity '{}' not defined in Schema.",
                entity
            )));
        }

        let count = self.parts.entry(entity).or_insert(0);
        let id = *count;
        *count += 1;
        Ok(id)
    }

    fn set_subpart(&mut self, relation: String, row: usize, target: usize) -> PyResult<()> {
        let (dom, cod) = self.schema.relations.get(&relation).ok_or_else(|| {
            PyErr::new::<pyo3::exceptions::PyValueError, _>(format!(
                "Relation '{}' not defined in Schema.",
                relation
            ))
        })?;

        let dom_size = *self.parts.get(dom).unwrap_or(&0);
        if row >= dom_size {
            return Err(PyErr::new::<pyo3::exceptions::PyIndexError, _>(format!(
                "Row {} out of bounds for entity '{}' (size {})",
                row, dom, dom_size
            )));
        }

        let cod_size = *self.parts.get(cod).unwrap_or(&0);
        if target >= cod_size {
            return Err(PyErr::new::<pyo3::exceptions::PyValueError, _>(format!(
                "Topological Tear: Target ID {} does not exist in codomain '{}' (size {})",
                target, cod, cod_size
            )));
        }

        let column = self.subparts.entry(relation.clone()).or_default();
        if column.len() <= row {
            column.resize(row + 1, 0);
        }
        column[row] = target;

        Ok(())
    }

    fn limit(&self, _diagram_json: String) -> PyResult<Acset> {
        let result_schema = self.schema.clone(); // Result schema derived from query
        Ok(Acset::new(result_schema))
    }

    fn migrate(&self, target_schema: Schema, _mapping_json: String) -> PyResult<Acset> {
        Ok(Acset::new(target_schema))
    }
}

pub trait Endofunctor: crate::ascent::lambdas::l079::functor_sem::Functor1 {}

pub trait NaturalTransformation<F, G> {
    fn transform<X>(&self, fx: F) -> G;
}

pub trait LeftKanExtension<J, F, L> {
    fn extend(&self, f: F, j: J) -> L;
}

pub trait RightKanExtension<J, G, R> {
    fn extend(&self, g: G, j: J) -> R;
}

pub fn uros_colimit_evaluation(
    diagram: crate::ascent::lambdas::l151::uros::TypesToposPresheaf,
) -> crate::ascent::lambdas::l151::uros::RepSwitch {
    crate::ascent::lambdas::l151::uros::RepSwitch::new(diagram)
}

use crate::ascent::lambdas::l161::structcat::FiniteCategory;

#[derive(Debug, Clone)]
pub struct NatTrans {
    pub components: HashMap<String, String>,

    pub name: String,

    pub source_functor: String,

    pub target_functor: String,
}

impl NatTrans {
    pub fn new(
        name: &str,
        source_functor: &str,
        target_functor: &str,
        components: HashMap<String, String>,
    ) -> Self {
        Self {
            name: name.to_string(),
            source_functor: source_functor.to_string(),
            target_functor: target_functor.to_string(),
            components,
        }
    }

    pub fn identity(functor_name: &str, objects: &[&str]) -> Self {
        let components = objects
            .iter()
            .map(|&obj| (obj.to_string(), format!("id_{}", obj)))
            .collect();
        Self {
            name: format!("id_{}", functor_name),
            source_functor: functor_name.to_string(),
            target_functor: functor_name.to_string(),
            components,
        }
    }

    pub fn component(&self, obj: &str) -> Option<&String> {
        self.components.get(obj)
    }

    pub fn is_complete(&self, objects: &[&str]) -> bool {
        objects.iter().all(|&obj| self.components.contains_key(obj))
    }
}

pub fn vertical_compose(
    alpha: &NatTrans,
    beta: &NatTrans,
    cat: &FiniteCategory,
) -> Result<NatTrans, String> {
    if alpha.target_functor != beta.source_functor {
        return Err(format!(
            "Cannot compose: {} => {} with {} => {}",
            alpha.source_functor, alpha.target_functor, beta.source_functor, beta.target_functor
        ));
    }

    let mut components = HashMap::new();
    {
        let mut __iter = (&cat.objects).into_iter();
        loop {
            match __iter.next() {
                Some(obj) => {
                    let alpha_c = alpha
                        .components
                        .get(&obj.0)
                        .ok_or_else(|| format!("Missing alpha component at {}", obj.0))?;
                    let beta_c = beta
                        .components
                        .get(&obj.0)
                        .ok_or_else(|| format!("Missing beta component at {}", obj.0))?;

                    let alpha_mor = cat.morphisms.iter().find(|m| &m.name == alpha_c);
                    let beta_mor = cat.morphisms.iter().find(|m| &m.name == beta_c);

                    if let (Some(a), Some(b)) = (alpha_mor, beta_mor) {
                        if let Some(composed) = cat.compose2(a, b) {
                            components.insert(obj.0.clone(), composed.name.clone());
                        } else {
                            return Err(format!(
                                "Cannot compose {} ; {} at object {}",
                                alpha_c, beta_c, obj.0
                            ));
                        }
                    } else {
                        return Err(format!(
                            "Morphisms not found: {} or {} at object {}",
                            alpha_c, beta_c, obj.0
                        ));
                    }
                }
                None => break,
            }
        }
    }

    Ok(NatTrans::new(
        &format!("{}∘{}", beta.name, alpha.name),
        &alpha.source_functor,
        &beta.target_functor,
        components,
    ))
}

pub fn check_naturality(
    alpha: &NatTrans,
    f_image: &HashMap<String, String>, // F(morphisms) by name
    g_image: &HashMap<String, String>, // G(morphisms) by name
    target_cat: &FiniteCategory,
    source_cat: &FiniteCategory,
) -> Vec<String> {
    let mut violations = Vec::new();

    {
        let mut __iter = (&source_cat.morphisms).into_iter();
        loop {
            match __iter.next() {
                Some(mor) => {
                    let src_obj = &mor.src.0;
                    let tgt_obj = &mor.tgt.0;

                    let alpha_src = match alpha.components.get(src_obj) {
                        Some(c) => c,
                        None => {
                            violations.push(format!("Missing component at {}", src_obj));
                            continue;
                        }
                    };
                    let alpha_tgt = match alpha.components.get(tgt_obj) {
                        Some(c) => c,
                        None => {
                            violations.push(format!("Missing component at {}", tgt_obj));
                            continue;
                        }
                    };

                    let f_mor_name = match f_image.get(&mor.name) {
                        Some(n) => n,
                        None => continue, // Skip if functor doesn't map this morphism
                    };
                    let g_mor_name = match g_image.get(&mor.name) {
                        Some(n) => n,
                        None => continue,
                    };

                    let alpha_src_mor = target_cat.morphisms.iter().find(|m| &m.name == alpha_src);
                    let alpha_tgt_mor = target_cat.morphisms.iter().find(|m| &m.name == alpha_tgt);
                    let f_mor = target_cat.morphisms.iter().find(|m| &m.name == f_mor_name);
                    let g_mor = target_cat.morphisms.iter().find(|m| &m.name == g_mor_name);

                    if let (Some(a_s), Some(a_t), Some(f), Some(g)) =
                        (alpha_src_mor, alpha_tgt_mor, f_mor, g_mor)
                    {
                        let left = target_cat.compose2(f, a_t);
                        let right = target_cat.compose2(a_s, g);

                        match (left, right) {
                            (Some(l), Some(r)) if l.name != r.name => {
                                violations.push(format!(
                                    "Naturality fails at {}: {} != {}",
                                    mor.name, l.name, r.name
                                ));
                            }
                            (None, _) => {
                                violations.push(format!(
                                    "Left side undefined at {}: {} ; {}",
                                    mor.name, f_mor_name, alpha_tgt
                                ));
                            }
                            (_, None) => {
                                violations.push(format!(
                                    "Right side undefined at {}: {} ; {}",
                                    mor.name, alpha_src, g_mor_name
                                ));
                            }
                            _ => {} // OK
                        }
                    }
                }
                None => break,
            }
        }
    }

    violations
}

#[cfg(test)]
mod tests_nat_trans {
    use super::*;

    #[test]
    fn test_nattrans_identity_creation() {
        let id = NatTrans::identity("F", &["a", "b"]);
        assert_eq!(id.name, "id_F");
        assert_eq!(id.source_functor, "F");
        assert_eq!(id.target_functor, "F");
        assert_eq!(id.component("a"), Some(&"id_a".to_string()));
        assert_eq!(id.component("b"), Some(&"id_b".to_string()));
    }

    #[test]
    fn test_nattrans_completeness() {
        let id = NatTrans::identity("F", &["a", "b"]);
        assert!(id.is_complete(&["a", "b"]));
        assert!(!id.is_complete(&["a", "b", "c"])); // Missing "c"
    }

    #[test]
    fn test_nattrans_vertical_composition() {
        let cat = FiniteCategory::arrow2();

        let alpha = NatTrans::identity("F", &["a", "b"]);

        let beta = NatTrans::identity("F", &["a", "b"]);

        let composed = vertical_compose(&alpha, &beta, &cat);
        assert!(composed.is_ok());

        let gamma = composed.unwrap();
        assert_eq!(gamma.source_functor, "F");
        assert_eq!(gamma.target_functor, "F");
        assert!(gamma.component("a").unwrap().starts_with("id"));
        assert!(gamma.component("b").unwrap().starts_with("id"));
    }

    #[test]
    fn test_nattrans_composition_type_mismatch() {
        let cat = FiniteCategory::arrow2();

        let alpha = NatTrans::new(
            "alpha",
            "F",
            "G",
            [("a".to_string(), "id_a".to_string())]
                .into_iter()
                .collect(),
        );

        let beta = NatTrans::new(
            "beta",
            "H",
            "K",
            [("a".to_string(), "id_a".to_string())]
                .into_iter()
                .collect(),
        );

        let result = vertical_compose(&alpha, &beta, &cat);
        assert!(result.is_err());
    }

    #[test]
    fn test_naturality_check_identity() {
        let cat = FiniteCategory::arrow2();

        let f_image: HashMap<String, String> = cat
            .morphisms
            .iter()
            .map(|m| (m.name.clone(), m.name.clone()))
            .collect();
        let g_image = f_image.clone();

        let id = NatTrans::identity("F", &["a", "b"]);

        let violations = check_naturality(&id, &f_image, &g_image, &cat, &cat);
        assert!(
            violations.is_empty(),
            "Identity natural transformation should satisfy naturality: {:?}",
            violations
        );
    }
}
