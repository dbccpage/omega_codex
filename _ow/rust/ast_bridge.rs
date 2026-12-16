// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__python_bridge__ast_bridge.rs bytes=17156 sha256=d4e1661485fe4e8f5d2bad2204560907370de7f679a06a0016be75029641c2ba
//! --- yaml
//! title: python_bridge
//! file_name: python_bridge.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/omega_engine/omega_engine_python_bridge.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 248827f8ccb277549355df96e19f4085c1de0709903b1fa356023bb8745434bf
//! version: 1
//! ---

//! Python → Rust categorical bridge.
//!
//! Ingests the JSON output of `ast_to_morphism.py` and represents
//! Python code structure as categorical objects in Rust's type system.
//!
//! The key mapping (from the Rosetta Stone):
//!
//! | Python Pattern        | Rust Type                | Categorical Meaning    |
//! |-----------------------|--------------------------|------------------------|
//! | Function def          | `ExtractedMorphism`      | Morphism               |
//! | Return type           | `CatObject::target`      | Codomain               |
//! | Parameter types       | `CatObject::source`      | Domain (product)       |
//! | Tuple                 | `CatObject::Product`     | Product                |
//! | Enum                  | `CatObject::Coproduct`   | Coproduct              |
//! | Generic type param    | `CatObject::FunctorVar`  | Functor variable       |
//! | map() on container    | `FunctorAction`          | Functor action         |
//! | flat_map / and_then   | `MonadBind`              | Monad bind             |
//! | Closure / lambda      | `CatObject::Exponential` | Exponential object     |
//! | bool return           | `CatObject::Subobject`   | Subobject classifier   |
//! | filter()              | `Pullback`               | Pullback               |
//! | Result<T,E>           | `CatObject::Result`      | Coproduct with error   |
//! | Option<T> / Optional  | `CatObject::Maybe`       | Maybe monad            |

use serde::{Deserialize, Serialize};

// ── Categorical Objects (Types) ─────────────────────────────────

/// An object in the category — represents a Python type mapped to its
/// categorical meaning.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct CatObject {
    pub name: String,
    pub kind: ObjectKind,
    #[serde(default)]
    pub components: Vec<String>,
}

/// Classification of type-level constructs into categorical concepts.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum ObjectKind {
    /// Terminal object / void return
    Unit,
    /// Base types: int, float, str, etc.
    Primitive,
    /// A × B × C — tuple, dataclass fields
    Product,
    /// A + B — Enum variants, union types
    Coproduct,
    /// B^A — Callable[[A], B], closures, lambdas
    Exponential,
    /// Maybe a — Optional[T], T | None
    Maybe,
    /// Result<T, E> — Ok(T) | Err(E)
    Result,
    /// Ω — bool return = characteristic function χ_A : X → Ω
    Subobject,
    /// F(a) — List[T], Set[T], generic containers
    Functor,
    /// Type variable in a generic — T in Generic[T]
    FunctorVar,
}

impl CatObject {
    pub fn unit() -> Self {
        CatObject {
            name: "()".into(),
            kind: ObjectKind::Unit,
            components: vec![],
        }
    }

    pub fn primitive(name: &str) -> Self {
        CatObject {
            name: name.into(),
            kind: ObjectKind::Primitive,
            components: vec![],
        }
    }

    pub fn product(components: Vec<String>) -> Self {
        let name = format!("({})", components.join(" × "));
        CatObject {
            name,
            kind: ObjectKind::Product,
            components,
        }
    }

    pub fn coproduct(components: Vec<String>) -> Self {
        let name = format!("({})", components.join(" + "));
        CatObject {
            name,
            kind: ObjectKind::Coproduct,
            components,
        }
    }

    /// True if this object is a subobject classifier (Ω).
    pub fn is_omega(&self) -> bool {
        self.kind == ObjectKind::Subobject
    }

    /// True if this is a partial morphism target (Maybe/Option).
    pub fn is_partial(&self) -> bool {
        self.kind == ObjectKind::Maybe
    }

    /// True if this carries error information (Result).
    pub fn has_error_channel(&self) -> bool {
        self.kind == ObjectKind::Result
    }
}

// ── Extracted Morphisms (Functions) ─────────────────────────────

/// A morphism extracted from Python source: f : A → B
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExtractedMorphism {
    pub name: String,
    pub source_type: String,
    pub target_type: String,
    pub source_kind: String,
    pub target_kind: String,
    pub module: String,
    pub file: String,
    pub line: usize,
    #[serde(default)]
    pub is_async: bool,
    #[serde(default)]
    pub decorators: Vec<String>,
    #[serde(default)]
    pub categorical_flags: Vec<CategoricalFlag>,
    #[serde(default)]
    pub imports: Vec<String>,
}

/// Categorical properties detected on a morphism.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
#[serde(rename_all = "snake_case")]
pub enum CategoricalFlag {
    /// Returns bool → this is a characteristic function χ_A : X → Ω
    SubobjectClassifier,
    /// Returns Optional → partial morphism (not defined on full domain)
    PartialMorphism,
    /// Returns Result → carries error coproduct channel
    ErrorCoproduct,
    /// async def → computational effect (Kleisli arrow)
    Effectful,
    /// @staticmethod → no self → pure morphism (no side effects assumed)
    Pure,
    /// @property → projection from product
    Projection,
}

// ── Extracted Objects (Classes) ─────────────────────────────────

/// An object extracted from a Python class definition.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExtractedObject {
    /// "Coproduct" (Enum), "Product" (dataclass), "Limit" (Protocol), "Object" (plain class)
    /// Default needed: when RegistryEntry uses #[serde(tag = "kind")], the tag field
    /// may or may not be passed through to the inner struct depending on serde version.
    #[serde(default)]
    pub kind: String,
    pub name: String,
    #[serde(default)]
    pub bases: Vec<String>,
    #[serde(default)]
    pub fields: Vec<FieldEntry>,
    #[serde(default)]
    pub method_count: usize,
    pub module: String,
    pub file: String,
    pub line: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FieldEntry {
    pub name: String,
    #[serde(rename = "type")]
    pub field_type: String,
}

// ── Categorical Patterns ────────────────────────────────────────

/// Detected functor action: obj.map(f)
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FunctorAction {
    pub line: usize,
    pub object: String,
}

/// Detected monad bind: obj.flat_map(f) / obj.and_then(f)  
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MonadBind {
    pub line: usize,
    pub object: String,
}

/// Detected pullback: filter(pred, xs) / xs.filter(pred)
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Pullback {
    pub line: usize,
    pub object: String,
}

// ── Module Category (Full Parse Result) ─────────────────────────

/// The complete categorical structure of a parsed Python module.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParsedModuleCategory {
    pub file_path: String,
    pub module_name: String,
    pub morphisms: Vec<ExtractedMorphism>,
    pub objects: Vec<ExtractedObject>,
    pub functor_actions: Vec<FunctorAction>,
    pub monad_binds: Vec<MonadBind>,
    pub pullbacks: Vec<Pullback>,
}

// ── Ingestion from JSON ─────────────────────────────────────────

/// A registry entry as output by `ast_to_morphism.py --format jsonl`.
/// This is a union type — the `kind` field determines which variant.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind")]
pub enum RegistryEntry {
    Morphism(ExtractedMorphism),
    Product(ExtractedObject),
    Coproduct(ExtractedObject),
    Limit(ExtractedObject),
    Object(ExtractedObject),
}

/// Ingest a JSONL file of registry entries from the Python parser.
pub fn ingest_jsonl(jsonl: &str) -> Vec<RegistryEntry> {
    jsonl
        .lines()
        .filter(|l| !l.trim().is_empty())
        .filter_map(|line| serde_json::from_str(line).ok())
        .collect()
}

/// Ingest a JSON array of registry entries.
pub fn ingest_json(json_str: &str) -> Vec<RegistryEntry> {
    serde_json::from_str(json_str).unwrap_or_default()
}

// ── Statistics ──────────────────────────────────────────────────

/// Summary statistics of categorical structure.
#[derive(Debug, Default)]
pub struct CategoryStats {
    pub total_morphisms: usize,
    pub total_objects: usize,
    pub products: usize,              // dataclasses
    pub coproducts: usize,            // enums
    pub limits: usize,                // protocols
    pub subobject_classifiers: usize, // bool-returning functions
    pub partial_morphisms: usize,     // Optional-returning
    pub effectful: usize,             // async functions
    pub pure: usize,                  // static methods
    pub functor_actions: usize,
    pub monad_binds: usize,
    pub pullbacks: usize,
}

impl CategoryStats {
    pub fn from_entries(entries: &[RegistryEntry]) -> Self {
        let mut stats = CategoryStats::default();
        for entry in entries {
            match entry {
                RegistryEntry::Morphism(m) => {
                    stats.total_morphisms += 1;
                    for flag in &m.categorical_flags {
                        match flag {
                            CategoricalFlag::SubobjectClassifier => {
                                stats.subobject_classifiers += 1
                            }
                            CategoricalFlag::PartialMorphism => stats.partial_morphisms += 1,
                            CategoricalFlag::Effectful => stats.effectful += 1,
                            CategoricalFlag::Pure => stats.pure += 1,
                            _ => {}
                        }
                    }
                }
                RegistryEntry::Product(_) => {
                    stats.total_objects += 1;
                    stats.products += 1;
                }
                RegistryEntry::Coproduct(_) => {
                    stats.total_objects += 1;
                    stats.coproducts += 1;
                }
                RegistryEntry::Limit(_) => {
                    stats.total_objects += 1;
                    stats.limits += 1;
                }
                RegistryEntry::Object(_) => {
                    stats.total_objects += 1;
                }
            }
        }
        stats
    }

    pub fn report(&self) -> String {
        format!(
            "=== Category Statistics ===\n\
             Morphisms:           {}\n\
             Objects:             {}\n\
             ├─ Products:         {}\n\
             ├─ Coproducts:       {}\n\
             └─ Limits:           {}\n\
             Subobject (χ→Ω):    {}\n\
             Partial (→Maybe):    {}\n\
             Effectful (async):   {}\n\
             Pure (static):       {}\n",
            self.total_morphisms,
            self.total_objects,
            self.products,
            self.coproducts,
            self.limits,
            self.subobject_classifiers,
            self.partial_morphisms,
            self.effectful,
            self.pure,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cat_object_product() {
        let p = CatObject::product(vec!["int".into(), "str".into()]);
        assert_eq!(p.kind, ObjectKind::Product);
        assert_eq!(p.name, "(int × str)");
        assert_eq!(p.components, vec!["int", "str"]);
    }

    #[test]
    fn test_cat_object_coproduct() {
        let c = CatObject::coproduct(vec!["Ok".into(), "Err".into()]);
        assert_eq!(c.kind, ObjectKind::Coproduct);
        assert_eq!(c.name, "(Ok + Err)");
    }

    #[test]
    fn test_ingest_morphism_jsonl() {
        let jsonl = r#"{"kind":"Morphism","name":"compute","source_type":"(int × float)","target_type":"Result<float, str>","source_kind":"product","target_kind":"result","module":"math_engine","file":"math.py","line":42}"#;
        let entries = ingest_jsonl(jsonl);
        assert_eq!(entries.len(), 1);
        match &entries[0] {
            RegistryEntry::Morphism(m) => {
                assert_eq!(m.name, "compute");
                assert_eq!(m.source_type, "(int × float)");
                assert_eq!(m.target_type, "Result<float, str>");
                assert_eq!(m.line, 42);
            }
            _ => panic!("Expected Morphism"),
        }
    }

    #[test]
    fn test_ingest_product_jsonl() {
        let jsonl = r#"{"kind":"Product","name":"Config","bases":[],"fields":[{"name":"host","type":"str"},{"name":"port","type":"int"}],"method_count":3,"module":"config","file":"config.py","line":10}"#;
        let entries = ingest_jsonl(jsonl);
        assert_eq!(entries.len(), 1);
        match &entries[0] {
            RegistryEntry::Product(o) => {
                assert_eq!(o.name, "Config");
                assert_eq!(o.fields.len(), 2);
                assert_eq!(o.fields[0].name, "host");
            }
            _ => panic!("Expected Product"),
        }
    }

    #[test]
    fn test_stats_from_entries() {
        let entries = vec![
            RegistryEntry::Morphism(ExtractedMorphism {
                name: "check".into(),
                source_type: "str".into(),
                target_type: "bool".into(),
                source_kind: "primitive".into(),
                target_kind: "subobject".into(),
                module: "test".into(),
                file: "test.py".into(),
                line: 1,
                is_async: false,
                decorators: vec![],
                categorical_flags: vec![CategoricalFlag::SubobjectClassifier],
                imports: vec![],
            }),
            RegistryEntry::Morphism(ExtractedMorphism {
                name: "fetch".into(),
                source_type: "str".into(),
                target_type: "Maybe<Response>".into(),
                source_kind: "primitive".into(),
                target_kind: "maybe".into(),
                module: "test".into(),
                file: "test.py".into(),
                line: 10,
                is_async: true,
                decorators: vec![],
                categorical_flags: vec![
                    CategoricalFlag::PartialMorphism,
                    CategoricalFlag::Effectful,
                ],
                imports: vec![],
            }),
            RegistryEntry::Product(ExtractedObject {
                kind: "Product".into(),
                name: "Point".into(),
                bases: vec![],
                fields: vec![
                    FieldEntry {
                        name: "x".into(),
                        field_type: "float".into(),
                    },
                    FieldEntry {
                        name: "y".into(),
                        field_type: "float".into(),
                    },
                ],
                method_count: 0,
                module: "geo".into(),
                file: "geo.py".into(),
                line: 1,
            }),
            RegistryEntry::Coproduct(ExtractedObject {
                kind: "Coproduct".into(),
                name: "Color".into(),
                bases: vec!["Enum".into()],
                fields: vec![],
                method_count: 0,
                module: "colors".into(),
                file: "colors.py".into(),
                line: 5,
            }),
        ];

        let stats = CategoryStats::from_entries(&entries);
        assert_eq!(stats.total_morphisms, 2);
        assert_eq!(stats.total_objects, 2);
        assert_eq!(stats.products, 1);
        assert_eq!(stats.coproducts, 1);
        assert_eq!(stats.subobject_classifiers, 1);
        assert_eq!(stats.partial_morphisms, 1);
        assert_eq!(stats.effectful, 1);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__python_bridge__ast_bridge.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__adapters__python__ast_bridge.rs bytes=11752 sha256=e717725d2ff707a9474f9efd324ba3a0fff647558f7a92d593b2caf0911ed039
use serde::{Deserialize, Serialize};
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct CatObject {
    pub name: String,
    pub kind: ObjectKind,
    #[serde(default)]
    pub components: Vec<String>,
}
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum ObjectKind {
    Unit,
    Primitive,
    Product,
    Coproduct,
    Exponential,
    Maybe,
    Result,
    Subobject,
    Functor,
    FunctorVar,
}
impl CatObject {
    pub fn unit() -> Self {
        CatObject {
            name: "()".into(),
            kind: ObjectKind::Unit,
            components: vec![],
        }
    }
    pub fn primitive(name: &str) -> Self {
        CatObject {
            name: name.into(),
            kind: ObjectKind::Primitive,
            components: vec![],
        }
    }
    pub fn product(components: Vec<String>) -> Self {
        let name = format!("({})", components.join(" × "));
        CatObject {
            name,
            kind: ObjectKind::Product,
            components,
        }
    }
    pub fn coproduct(components: Vec<String>) -> Self {
        let name = format!("({})", components.join(" + "));
        CatObject {
            name,
            kind: ObjectKind::Coproduct,
            components,
        }
    }
    pub fn is_omega(&self) -> bool {
        self.kind == ObjectKind::Subobject
    }
    pub fn is_partial(&self) -> bool {
        self.kind == ObjectKind::Maybe
    }
    pub fn has_error_channel(&self) -> bool {
        self.kind == ObjectKind::Result
    }
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExtractedMorphism {
    pub name: String,
    pub source_type: String,
    pub target_type: String,
    pub source_kind: String,
    pub target_kind: String,
    pub module: String,
    pub file: String,
    pub line: usize,
    #[serde(default)]
    pub is_async: bool,
    #[serde(default)]
    pub decorators: Vec<String>,
    #[serde(default)]
    pub categorical_flags: Vec<CategoricalFlag>,
    #[serde(default)]
    pub imports: Vec<String>,
}
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
#[serde(rename_all = "snake_case")]
pub enum CategoricalFlag {
    SubobjectClassifier,
    PartialMorphism,
    ErrorCoproduct,
    Effectful,
    Pure,
    Projection,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExtractedObject {
    #[serde(default)]
    pub kind: String,
    pub name: String,
    #[serde(default)]
    pub bases: Vec<String>,
    #[serde(default)]
    pub fields: Vec<FieldEntry>,
    #[serde(default)]
    pub method_count: usize,
    pub module: String,
    pub file: String,
    pub line: usize,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FieldEntry {
    pub name: String,
    #[serde(rename = "type")]
    pub field_type: String,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FunctorAction {
    pub line: usize,
    pub object: String,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MonadBind {
    pub line: usize,
    pub object: String,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Pullback {
    pub line: usize,
    pub object: String,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParsedModuleCategory {
    pub file_path: String,
    pub module_name: String,
    pub morphisms: Vec<ExtractedMorphism>,
    pub objects: Vec<ExtractedObject>,
    pub functor_actions: Vec<FunctorAction>,
    pub monad_binds: Vec<MonadBind>,
    pub pullbacks: Vec<Pullback>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind")]
pub enum RegistryEntry {
    Morphism(ExtractedMorphism),
    Product(ExtractedObject),
    Coproduct(ExtractedObject),
    Limit(ExtractedObject),
    Object(ExtractedObject),
}
pub fn ingest_jsonl(jsonl: &str) -> Vec<RegistryEntry> {
    jsonl
        .lines()
        .filter(|l| !l.trim().is_empty())
        .filter_map(|line| serde_json::from_str(line).ok())
        .collect()
}
pub fn ingest_json(json_str: &str) -> Vec<RegistryEntry> {
    serde_json::from_str(json_str).unwrap_or_default()
}
#[derive(Debug, Default)]
pub struct CategoryStats {
    pub total_morphisms: usize,
    pub total_objects: usize,
    pub products: usize,
    pub coproducts: usize,
    pub limits: usize,
    pub subobject_classifiers: usize,
    pub partial_morphisms: usize,
    pub effectful: usize,
    pub pure: usize,
    pub functor_actions: usize,
    pub monad_binds: usize,
    pub pullbacks: usize,
}
impl CategoryStats {
    pub fn from_entries(entries: &[RegistryEntry]) -> Self {
        let mut stats = CategoryStats::default();
        for entry in entries {
            match entry {
                RegistryEntry::Morphism(m) => {
                    stats.total_morphisms += 1;
                    for flag in &m.categorical_flags {
                        match flag {
                            CategoricalFlag::SubobjectClassifier => {
                                stats.subobject_classifiers += 1
                            }
                            CategoricalFlag::PartialMorphism => stats.partial_morphisms += 1,
                            CategoricalFlag::Effectful => stats.effectful += 1,
                            CategoricalFlag::Pure => stats.pure += 1,
                            _ => {}
                        }
                    }
                }
                RegistryEntry::Product(_) => {
                    stats.total_objects += 1;
                    stats.products += 1;
                }
                RegistryEntry::Coproduct(_) => {
                    stats.total_objects += 1;
                    stats.coproducts += 1;
                }
                RegistryEntry::Limit(_) => {
                    stats.total_objects += 1;
                    stats.limits += 1;
                }
                RegistryEntry::Object(_) => {
                    stats.total_objects += 1;
                }
            }
        }
        stats
    }
    pub fn report(&self) -> String {
        format!(
            "=== Category Statistics ===\n\
             Morphisms:           {}\n\
             Objects:             {}\n\
             ├─ Products:         {}\n\
             ├─ Coproducts:       {}\n\
             └─ Limits:           {}\n\
             Subobject (χ→Ω):    {}\n\
             Partial (→Maybe):    {}\n\
             Effectful (async):   {}\n\
             Pure (static):       {}\n",
            self.total_morphisms,
            self.total_objects,
            self.products,
            self.coproducts,
            self.limits,
            self.subobject_classifiers,
            self.partial_morphisms,
            self.effectful,
            self.pure,
        )
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_cat_object_product() {
        let p = CatObject::product(vec!["int".into(), "str".into()]);
        assert_eq!(p.kind, ObjectKind::Product);
        assert_eq!(p.name, "(int × str)");
        assert_eq!(p.components, vec!["int", "str"]);
    }
    #[test]
    fn test_cat_object_coproduct() {
        let c = CatObject::coproduct(vec!["Ok".into(), "Err".into()]);
        assert_eq!(c.kind, ObjectKind::Coproduct);
        assert_eq!(c.name, "(Ok + Err)");
    }
    #[test]
    fn test_ingest_morphism_jsonl() {
        let jsonl = r#"{"kind":"Morphism","name":"compute","source_type":"(int × float)","target_type":"Result<float, str>","source_kind":"product","target_kind":"result","module":"math_engine","file":"math.py","line":42}"#;
        let entries = ingest_jsonl(jsonl);
        assert_eq!(entries.len(), 1);
        match &entries[0] {
            RegistryEntry::Morphism(m) => {
                assert_eq!(m.name, "compute");
                assert_eq!(m.source_type, "(int × float)");
                assert_eq!(m.target_type, "Result<float, str>");
                assert_eq!(m.line, 42);
            }
            _ => panic!("Expected Morphism"),
        }
    }
    #[test]
    fn test_ingest_product_jsonl() {
        let jsonl = r#"{"kind":"Product","name":"Config","bases":[],"fields":[{"name":"host","type":"str"},{"name":"port","type":"int"}],"method_count":3,"module":"config","file":"config.py","line":10}"#;
        let entries = ingest_jsonl(jsonl);
        assert_eq!(entries.len(), 1);
        match &entries[0] {
            RegistryEntry::Product(o) => {
                assert_eq!(o.name, "Config");
                assert_eq!(o.fields.len(), 2);
                assert_eq!(o.fields[0].name, "host");
            }
            _ => panic!("Expected Product"),
        }
    }
    #[test]
    fn test_stats_from_entries() {
        let entries = vec![
            RegistryEntry::Morphism(ExtractedMorphism {
                name: "check".into(),
                source_type: "str".into(),
                target_type: "bool".into(),
                source_kind: "primitive".into(),
                target_kind: "subobject".into(),
                module: "test".into(),
                file: "test.py".into(),
                line: 1,
                is_async: false,
                decorators: vec![],
                categorical_flags: vec![CategoricalFlag::SubobjectClassifier],
                imports: vec![],
            }),
            RegistryEntry::Morphism(ExtractedMorphism {
                name: "fetch".into(),
                source_type: "str".into(),
                target_type: "Maybe<Response>".into(),
                source_kind: "primitive".into(),
                target_kind: "maybe".into(),
                module: "test".into(),
                file: "test.py".into(),
                line: 10,
                is_async: true,
                decorators: vec![],
                categorical_flags: vec![
                    CategoricalFlag::PartialMorphism,
                    CategoricalFlag::Effectful,
                ],
                imports: vec![],
            }),
            RegistryEntry::Product(ExtractedObject {
                kind: "Product".into(),
                name: "Point".into(),
                bases: vec![],
                fields: vec![
                    FieldEntry {
                        name: "x".into(),
                        field_type: "float".into(),
                    },
                    FieldEntry {
                        name: "y".into(),
                        field_type: "float".into(),
                    },
                ],
                method_count: 0,
                module: "geo".into(),
                file: "geo.py".into(),
                line: 1,
            }),
            RegistryEntry::Coproduct(ExtractedObject {
                kind: "Coproduct".into(),
                name: "Color".into(),
                bases: vec!["Enum".into()],
                fields: vec![],
                method_count: 0,
                module: "colors".into(),
                file: "colors.py".into(),
                line: 5,
            }),
        ];
        let stats = CategoryStats::from_entries(&entries);
        assert_eq!(stats.total_morphisms, 2);
        assert_eq!(stats.total_objects, 2);
        assert_eq!(stats.products, 1);
        assert_eq!(stats.coproducts, 1);
        assert_eq!(stats.subobject_classifiers, 1);
        assert_eq!(stats.partial_morphisms, 1);
        assert_eq!(stats.effectful, 1);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__adapters__python__ast_bridge.rs
