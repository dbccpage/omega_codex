//! --- yaml
//! title: row_types
//! file_name: row_types.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/store/row_types.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier
//! substrate: Rust
//! description: >
//!   SQL row types for AutoPDB. These structs map 1:1 to the relational schema
//!   in autopdb.objects and autopdb.morphisms. When sqlx is available, they
//!   derive FromRow for zero-copy decode.
//! content_hash: 316d6c65f198df8dac8704394d96db63f21b1aaf19049172fb2af1652e6ad8a7
//! version: 1
//! ---

use serde::{Deserialize, Serialize};

/// A row from `autopdb.objects`. Represents a vertex in the category.
///
/// PostgreSQL: `TEXT[]` maps natively to `Vec<String>` via sqlx.
/// SQLite: components stored as JSON text — use manual row mapping
/// (see `driver.rs` `SqliteObjectRow`).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[cfg_attr(feature = "sql", derive(sqlx::FromRow))]
pub struct ObjectRow {
    pub name: String,
    pub kind: String,
    pub components: Vec<String>,
    pub dim_bound: Option<i32>,
}

/// A row from `autopdb.morphisms`. Represents an arrow in the category.
///
/// PostgreSQL: `TEXT[]` maps natively to `Vec<String>` via sqlx.
/// SQLite: tags stored as JSON text — use manual row mapping
/// (see `driver.rs` `SqliteMorphismRow`).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[cfg_attr(feature = "sql", derive(sqlx::FromRow))]
pub struct MorphismRow {
    pub id: String,
    pub name: String,
    pub source_type: String,
    pub target_type: String,
    pub kind: String,
    pub domain: String,
    pub file_path: String,
    pub code_len: i32,
    pub sbe_score: f64,
    pub tags: Vec<String>,
}

/// A row from `autopdb.compositions` (materialized view).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[cfg_attr(feature = "sql", derive(sqlx::FromRow))]
pub struct CompositionRow {
    pub f_id: String,
    pub g_id: String,
    pub source: String,
    pub target: String,
    pub estimated_quality: f64,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_object_row_roundtrip() {
        let row = ObjectRow {
            name: "Natural".into(),
            kind: "Primitive".into(),
            components: vec![],
            dim_bound: Some(1),
        };
        let json = serde_json::to_string(&row).unwrap();
        let decoded: ObjectRow = serde_json::from_str(&json).unwrap();
        assert_eq!(decoded.name, "Natural");
        assert_eq!(decoded.dim_bound, Some(1));
    }

    #[test]
    fn test_morphism_row_roundtrip() {
        let row = MorphismRow {
            id: "m1".into(),
            name: "monkey".into(),
            source_type: "Task".into(),
            target_type: "Code".into(),
            kind: "Skill".into(),
            domain: "agent".into(),
            file_path: "monkey.py".into(),
            code_len: 100,
            sbe_score: 0.9,
            tags: vec!["retinue".into()],
        };
        let json = serde_json::to_string(&row).unwrap();
        let decoded: MorphismRow = serde_json::from_str(&json).unwrap();
        assert_eq!(decoded.name, "monkey");
        assert_eq!(decoded.sbe_score, 0.9);
        assert_eq!(decoded.tags, vec!["retinue"]);
    }
}
