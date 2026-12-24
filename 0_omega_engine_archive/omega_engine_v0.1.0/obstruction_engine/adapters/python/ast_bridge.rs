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
