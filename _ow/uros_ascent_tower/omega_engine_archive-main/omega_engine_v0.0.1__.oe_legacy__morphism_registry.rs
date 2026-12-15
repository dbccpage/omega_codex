
use std::any::{Any, TypeId};
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt;
use std::sync::Arc;

use crate::ascent::lambdas::l161::structcat::Morphism;

pub struct RegisteredMorphism {
    pub id: usize,
    pub name: String,
    pub source_type: TypeId,
    pub target_type: TypeId,
    pub source_name: &'static str,
    pub target_name: &'static str,
    inner: Arc<dyn Any + Send + Sync>,
}

impl RegisteredMorphism {
    pub fn downcast<M: 'static>(&self) -> Option<&M> {
        self.inner.downcast_ref::<M>()
    }

    pub fn downcast_arc<A: 'static, B: 'static>(&self) -> Option<Arc<dyn Morphism<A, B>>>
where
    {
        self.inner
            .downcast_ref::<MorphismWrapper<A, B>>()
            .map(|w| w.0.clone())
    }
}

impl fmt::Debug for RegisteredMorphism {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RegisteredMorphism")
            .field("id", &self.id)
            .field("name", &self.name)
            .field("source_name", &self.source_name)
            .field("target_name", &self.target_name)
            .finish()
    }
}

struct MorphismWrapper<A: 'static, B: 'static>(Arc<dyn Morphism<A, B>>);

#[allow(unsafe_code)]
unsafe impl<A: 'static, B: 'static> Send for MorphismWrapper<A, B> {}
#[allow(unsafe_code)]
unsafe impl<A: 'static, B: 'static> Sync for MorphismWrapper<A, B> {}

#[derive(Clone, Debug)]
pub struct CompositionPath {
    pub morphism_ids: Vec<usize>,
    pub source_type: TypeId,
    pub target_type: TypeId,
}

impl CompositionPath {
    pub fn new(morphism_ids: Vec<usize>, source_type: TypeId, target_type: TypeId) -> Self {
        Self {
            morphism_ids,
            source_type,
            target_type,
        }
    }

    pub fn len(&self) -> usize {
        self.morphism_ids.len()
    }

    pub fn is_empty(&self) -> bool {
        self.morphism_ids.is_empty()
    }

    pub fn is_direct(&self) -> bool {
        self.morphism_ids.len() == 1
    }
}

pub struct MorphismRegistry {
    morphisms: Vec<RegisteredMorphism>,
    source_index: HashMap<TypeId, Vec<usize>>,
    target_index: HashMap<TypeId, Vec<usize>>,
    next_id: usize,
}

impl MorphismRegistry {
    pub fn new() -> Self {
        Self {
            morphisms: Vec::new(),
            source_index: HashMap::new(),
            target_index: HashMap::new(),
            next_id: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.morphisms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.morphisms.is_empty()
    }

    pub fn register<A, B, M>(&mut self, name: impl Into<String>, morphism: M) -> usize
    where
        A: 'static,
        B: 'static,
        M: Morphism<A, B> + 'static,
    {
        let id = self.next_id;
        self.next_id += 1;

        let source_type = TypeId::of::<A>();
        let target_type = TypeId::of::<B>();

        let wrapper = MorphismWrapper::<A, B>(Arc::new(morphism));
        let inner: Arc<dyn Any + Send + Sync> = Arc::new(wrapper);

        let registered = RegisteredMorphism {
            id,
            name: name.into(),
            source_type,
            target_type,
            source_name: std::any::type_name::<A>(),
            target_name: std::any::type_name::<B>(),
            inner,
        };

        self.source_index.entry(source_type).or_default().push(id);
        self.target_index.entry(target_type).or_default().push(id);

        self.morphisms.push(registered);

        id
    }

    pub fn register_arc<A, B>(
        &mut self,
        name: impl Into<String>,
        morphism: Arc<dyn Morphism<A, B>>,
    ) -> usize
    where
        A: 'static,
        B: 'static,
    {
        let id = self.next_id;
        self.next_id += 1;

        let source_type = TypeId::of::<A>();
        let target_type = TypeId::of::<B>();

        let wrapper = MorphismWrapper::<A, B>(morphism);
        let inner: Arc<dyn Any + Send + Sync> = Arc::new(wrapper);

        let registered = RegisteredMorphism {
            id,
            name: name.into(),
            source_type,
            target_type,
            source_name: std::any::type_name::<A>(),
            target_name: std::any::type_name::<B>(),
            inner,
        };

        self.source_index.entry(source_type).or_default().push(id);
        self.target_index.entry(target_type).or_default().push(id);

        self.morphisms.push(registered);

        id
    }

    pub fn get(&self, id: usize) -> Option<&RegisteredMorphism> {
        self.morphisms.get(id)
    }

    pub fn find_by_source<A: 'static>(&self) -> Vec<&RegisteredMorphism> {
        self.find_by_source_id(TypeId::of::<A>())
    }

    pub fn find_by_source_id(&self, source: TypeId) -> Vec<&RegisteredMorphism> {
        self.source_index
            .get(&source)
            .map(|ids| {
                ids.iter()
                    .filter_map(|&id| self.morphisms.get(id))
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn find_by_target<B: 'static>(&self) -> Vec<&RegisteredMorphism> {
        self.find_by_target_id(TypeId::of::<B>())
    }

    pub fn find_by_target_id(&self, target: TypeId) -> Vec<&RegisteredMorphism> {
        self.target_index
            .get(&target)
            .map(|ids| {
                ids.iter()
                    .filter_map(|&id| self.morphisms.get(id))
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn find_direct<A: 'static, B: 'static>(&self) -> Option<&RegisteredMorphism> {
        self.find_direct_by_id(TypeId::of::<A>(), TypeId::of::<B>())
    }

    pub fn find_direct_by_id(&self, source: TypeId, target: TypeId) -> Option<&RegisteredMorphism> {
        self.source_index.get(&source).and_then(|ids| {
            ids.iter()
                .filter_map(|&id| self.morphisms.get(id))
                .find(|m| m.target_type == target)
        })
    }

    pub fn find_all_direct_by_id(
        &self,
        source: TypeId,
        target: TypeId,
    ) -> Vec<&RegisteredMorphism> {
        self.source_index
            .get(&source)
            .map(|ids| {
                ids.iter()
                    .filter_map(|&id| self.morphisms.get(id))
                    .filter(|m| m.target_type == target)
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn find_paths(
        &self,
        source: TypeId,
        target: TypeId,
        max_depth: usize,
    ) -> Vec<CompositionPath> {
        if max_depth == 0 {
            return Vec::new();
        }

        let mut results = Vec::new();
        let mut queue: VecDeque<(TypeId, Vec<usize>)> = VecDeque::new();

        queue.push_back((source, Vec::new()));

        let mut visited_at_depth: HashMap<TypeId, usize> = HashMap::new();
        visited_at_depth.insert(source, 0);

        while let Some((current, path)) = queue.pop_front() {
            if path.len() > max_depth {
                continue;
            }

            if current == target && !path.is_empty() {
                results.push(CompositionPath::new(path.clone(), source, target));
                continue;
            }

            if let Some(outgoing_ids) = self.source_index.get(&current) {
                for &morph_id in outgoing_ids {
                    if let Some(morph) = self.morphisms.get(morph_id) {
                        let new_path_len = path.len() + 1;

                        if morph.target_type != target {
                            if let Some(&prev_depth) = visited_at_depth.get(&morph.target_type) {
                                if prev_depth <= new_path_len {
                                    continue;
                                }
                            }
                        }

                        if new_path_len <= max_depth {
                            let mut new_path = path.clone();
                            new_path.push(morph_id);

                            visited_at_depth
                                .entry(morph.target_type)
                                .and_modify(|d| *d = (*d).min(new_path_len))
                                .or_insert(new_path_len);

                            queue.push_back((morph.target_type, new_path));
                        }
                    }
                }
            }
        }

        results.sort_by_key(|p| p.len());
        results
    }

    pub fn find_shortest_path(&self, source: TypeId, target: TypeId) -> Option<CompositionPath> {
        if source == target {
            return Some(CompositionPath::new(Vec::new(), source, target));
        }

        let mut queue: VecDeque<(TypeId, Vec<usize>)> = VecDeque::new();
        let mut visited: HashSet<TypeId> = HashSet::new();

        queue.push_back((source, Vec::new()));
        visited.insert(source);

        while let Some((current, path)) = queue.pop_front() {
            if let Some(outgoing_ids) = self.source_index.get(&current) {
                for &morph_id in outgoing_ids {
                    if let Some(morph) = self.morphisms.get(morph_id) {
                        let next_type = morph.target_type;

                        let mut new_path = path.clone();
                        new_path.push(morph_id);

                        if next_type == target {
                            return Some(CompositionPath::new(new_path, source, target));
                        }

                        if visited.insert(next_type) {
                            queue.push_back((next_type, new_path));
                        }
                    }
                }
            }
        }

        None
    }

    pub fn type_universe(&self) -> HashSet<TypeId> {
        let mut types = HashSet::new();
        for m in &self.morphisms {
            types.insert(m.source_type);
            types.insert(m.target_type);
        }
        types
    }

    pub fn type_names(&self) -> HashMap<TypeId, &'static str> {
        let mut names = HashMap::new();
        for m in &self.morphisms {
            names.insert(m.source_type, m.source_name);
            names.insert(m.target_type, m.target_name);
        }
        names
    }

    pub fn get_path_morphisms(&self, path: &CompositionPath) -> Vec<&RegisteredMorphism> {
        path.morphism_ids
            .iter()
            .filter_map(|&id| self.get(id))
            .collect()
    }

    pub fn compose_path_2<A, B, C>(&self, path: &CompositionPath) -> Option<Arc<dyn Morphism<A, C>>>
    where
        A: Send + Sync + 'static,
        B: Send + Sync + 'static,
        C: Send + Sync + 'static,
    {
        if path.len() != 2 {
            return None;
        }

        let f = self.get(path.morphism_ids[0])?.downcast_arc::<A, B>()?;
        let g = self.get(path.morphism_ids[1])?.downcast_arc::<B, C>()?;

        Some(crate::ascent::lambdas::l161::structcat::compose(f, g))
    }

    pub fn compose_path_3<A, B, C, D>(
        &self,
        path: &CompositionPath,
    ) -> Option<Arc<dyn Morphism<A, D>>>
    where
        A: Send + Sync + 'static,
        B: Send + Sync + 'static,
        C: Send + Sync + 'static,
        D: Send + Sync + 'static,
    {
        if path.len() != 3 {
            return None;
        }

        let f = self.get(path.morphism_ids[0])?.downcast_arc::<A, B>()?;
        let g = self.get(path.morphism_ids[1])?.downcast_arc::<B, C>()?;
        let h = self.get(path.morphism_ids[2])?.downcast_arc::<C, D>()?;

        Some(crate::ascent::lambdas::l161::structcat::compose(
            crate::ascent::lambdas::l161::structcat::compose(f, g),
            h,
        ))
    }

    pub fn report(&self) -> String {
        let mut lines = Vec::new();
        lines.push(format!(
            "# MorphismRegistry Report ({} morphisms)",
            self.len()
        ));
        lines.push(String::new());

        let names = self.type_names();
        lines.push(format!("## Type Universe ({} types)", names.len()));
        for (tid, name) in &names {
            let outgoing = self.find_by_source_id(*tid).len();
            let incoming = self.find_by_target_id(*tid).len();
            lines.push(format!(
                "  - `{}`: {} outgoing, {} incoming",
                name, outgoing, incoming
            ));
        }
        lines.push(String::new());

        lines.push("## Registered Morphisms".to_string());
        for m in &self.morphisms {
            lines.push(format!(
                "  - [{}] `{}`: {} -> {}",
                m.id, m.name, m.source_name, m.target_name
            ));
        }

        lines.join("\n")
    }
}

impl Default for MorphismRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for MorphismRegistry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MorphismRegistry")
            .field("morphisms", &self.morphisms.len())
            .field("types", &self.type_universe().len())
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l161::structcat::{arr, FnMorphism, MorphismKind, MorphismMeta};

    #[test]
    fn test_registry_empty() {
        let reg = MorphismRegistry::new();
        assert!(reg.is_empty());
        assert_eq!(reg.len(), 0);
    }

    #[test]
    fn test_register_and_lookup() {
        let mut reg = MorphismRegistry::new();

        let id = reg.register(
            "to_string",
            FnMorphism::new(
                MorphismMeta::new(
                    "to_string",
                    "to_string",
                    "i32",
                    "String",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x.to_string()),
            ),
        );

        assert_eq!(id, 0);
        assert_eq!(reg.len(), 1);

        let by_source = reg.find_by_source::<i32>();
        assert_eq!(by_source.len(), 1);
        assert_eq!(by_source[0].name, "to_string");

        let by_target = reg.find_by_target::<String>();
        assert_eq!(by_target.len(), 1);

        let direct = reg.find_direct::<i32, String>();
        assert!(direct.is_some());
        assert_eq!(direct.unwrap().name, "to_string");
    }

    #[test]
    fn test_multiple_morphisms_same_types() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "double",
            FnMorphism::new(
                MorphismMeta::new(
                    "double",
                    "double",
                    "i32",
                    "i32",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x * 2),
            ),
        );

        reg.register(
            "triple",
            FnMorphism::new(
                MorphismMeta::new(
                    "triple",
                    "triple",
                    "i32",
                    "i32",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x * 3),
            ),
        );

        let all = reg.find_all_direct_by_id(TypeId::of::<i32>(), TypeId::of::<i32>());
        assert_eq!(all.len(), 2);
    }

    #[test]
    fn test_shortest_path_direct() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "String", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x.to_string()),
            ),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 1);
        assert!(p.is_direct());
    }

    #[test]
    fn test_shortest_path_composed() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x as u64),
            ),
        );

        reg.register(
            "g",
            FnMorphism::new(
                MorphismMeta::new("g", "g", "u64", "String", MorphismKind::Compute, vec![]),
                |x: u64| Ok(x.to_string()),
            ),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 2);
        assert!(!p.is_direct());
    }

    #[test]
    fn test_no_path() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x as u64),
            ),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<bool>());
        assert!(path.is_none());
    }

    #[test]
    fn test_find_all_paths() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "to_u64",
            FnMorphism::new(
                MorphismMeta::new(
                    "to_u64",
                    "to_u64",
                    "i32",
                    "u64",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x as u64),
            ),
        );

        reg.register(
            "u64_to_string",
            FnMorphism::new(
                MorphismMeta::new(
                    "u64_to_string",
                    "u64_to_string",
                    "u64",
                    "String",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: u64| Ok(x.to_string()),
            ),
        );

        reg.register(
            "to_f64",
            FnMorphism::new(
                MorphismMeta::new(
                    "to_f64",
                    "to_f64",
                    "i32",
                    "f64",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x as f64),
            ),
        );

        reg.register(
            "f64_to_string",
            FnMorphism::new(
                MorphismMeta::new(
                    "f64_to_string",
                    "f64_to_string",
                    "f64",
                    "String",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: f64| Ok(x.to_string()),
            ),
        );

        let paths = reg.find_paths(TypeId::of::<i32>(), TypeId::of::<String>(), 5);
        assert_eq!(paths.len(), 2);
        assert!(paths.iter().all(|p| p.len() == 2));
    }

    #[test]
    fn test_identity_path() {
        let reg = MorphismRegistry::new();
        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<i32>());
        assert!(path.is_some());
        assert!(path.unwrap().is_empty());
    }

    #[test]
    fn test_compose_path_2() {
        let mut reg = MorphismRegistry::new();

        reg.register_arc(
            "double",
            arr::<i32, i32, _>("double", "double", "i32", "i32", |x| Ok(x * 2)),
        );

        reg.register_arc(
            "to_string",
            arr::<i32, String, _>("to_string", "to_string", "i32", "String", |x| {
                Ok(x.to_string())
            }),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();

        assert_eq!(p.len(), 1); // Direct path exists
    }

    #[test]
    fn test_compose_path_2_actual() {
        let mut reg = MorphismRegistry::new();

        reg.register_arc(
            "to_u64",
            arr::<i32, u64, _>("to_u64", "to_u64", "i32", "u64", |x| Ok(x as u64)),
        );

        reg.register_arc(
            "u64_to_string",
            arr::<u64, String, _>("u64_to_string", "u64_to_string", "u64", "String", |x| {
                Ok(x.to_string())
            }),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 2);

        let composed = reg.compose_path_2::<i32, u64, String>(&p);
        assert!(composed.is_some());

        let result = composed.unwrap().apply(42);
        assert!(result.is_ok());
        assert_eq!(result.unwrap(), "42");
    }

    #[test]
    fn test_type_universe() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x as u64),
            ),
        );

        reg.register(
            "g",
            FnMorphism::new(
                MorphismMeta::new("g", "g", "u64", "String", MorphismKind::Compute, vec![]),
                |x: u64| Ok(x.to_string()),
            ),
        );

        let universe = reg.type_universe();
        assert_eq!(universe.len(), 3); // i32, u64, String
        assert!(universe.contains(&TypeId::of::<i32>()));
        assert!(universe.contains(&TypeId::of::<u64>()));
        assert!(universe.contains(&TypeId::of::<String>()));
    }

    #[test]
    fn test_report() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x as u64),
            ),
        );

        let report = reg.report();
        assert!(report.contains("MorphismRegistry Report"));
        assert!(report.contains("1 morphisms"));
        assert!(report.contains("Type Universe"));
    }

    #[test]
    fn test_diamond_pipeline() {
        let mut reg = MorphismRegistry::new();

        #[derive(Debug, Clone)]
        struct Task(String);
        #[derive(Debug, Clone)]
        struct RawCode(String);
        #[derive(Debug, Clone)]
        struct CritiquedCode(String);
        #[derive(Debug, Clone)]
        struct HardenedCode(String);

        reg.register(
            "monkey",
            FnMorphism::new(
                MorphismMeta::new(
                    "monkey",
                    "Monkey",
                    "Task",
                    "RawCode",
                    MorphismKind::Operator,
                    vec![],
                ),
                |t: Task| Ok(RawCode(format!("// Generated: {}\nfn main() {{}}", t.0))),
            ),
        );

        reg.register(
            "jester",
            FnMorphism::new(
                MorphismMeta::new(
                    "jester",
                    "Jester",
                    "RawCode",
                    "CritiquedCode",
                    MorphismKind::Operator,
                    vec![],
                ),
                |c: RawCode| Ok(CritiquedCode(format!("// Reviewed\n{}", c.0))),
            ),
        );

        reg.register(
            "sentinel",
            FnMorphism::new(
                MorphismMeta::new(
                    "sentinel",
                    "Sentinel",
                    "CritiquedCode",
                    "HardenedCode",
                    MorphismKind::Operator,
                    vec![],
                ),
                |c: CritiquedCode| Ok(HardenedCode(format!("// Hardened\n{}", c.0))),
            ),
        );

        let path = reg.find_shortest_path(TypeId::of::<Task>(), TypeId::of::<HardenedCode>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 3);

        let composed = reg.compose_path_3::<Task, RawCode, CritiquedCode, HardenedCode>(&p);
        assert!(composed.is_some());

        let result = composed.unwrap().apply(Task("solve hydrogen".into()));
        assert!(result.is_ok());
        let hardened = result.unwrap();
        assert!(hardened.0.contains("// Hardened"));
        assert!(hardened.0.contains("// Reviewed"));
        assert!(hardened.0.contains("// Generated"));
    }
}
