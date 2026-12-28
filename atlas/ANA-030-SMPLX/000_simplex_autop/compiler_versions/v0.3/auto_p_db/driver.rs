//! --- yaml
//! title: driver
//! file_name: driver.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/store/driver.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier
//! substrate: Rust
//! description: >
//!   Layer A — async database driver for AutoPDB. Dispatches to PostgreSQL or
//!   SQLite via an enum (not trait object). Owns DDL init, row loading, upserts,
//!   and materialized view refresh.
//! content_hash: ae3de70dd09d03fd55b32eb267f3f422041f425d5b14029ff808bbcceb2ab291
//! version: 1
//! ---

use anyhow::Result;
use sqlx::postgres::PgPool;
use sqlx::sqlite::SqlitePool;
use sqlx::Row;

use super::row_types::{MorphismRow, ObjectRow};
use super::schema::{POSTGRES_DDL, SQLITE_DDL};

// ---------------------------------------------------------------------------
// AutoPDBPool — The Layer A Enum
// ---------------------------------------------------------------------------

/// Async database pool for AutoPDB. Exactly two backends, zero overhead dispatch.
pub enum AutoPDBPool {
    Postgres(PgPool),
    Sqlite(SqlitePool),
}

// ---------------------------------------------------------------------------
// SQLite intermediate row types (arrays stored as JSON text)
// ---------------------------------------------------------------------------

/// SQLite stores TEXT[] as JSON text. This intermediate struct decodes the raw
/// row before converting to the canonical `ObjectRow`.
struct SqliteObjectRow {
    name: String,
    kind: String,
    components: String, // JSON text: '["a","b"]'
    dim_bound: Option<i32>,
}

/// SQLite stores TEXT[] as JSON text for tags.
struct SqliteMorphismRow {
    id: String,
    name: String,
    source_type: String,
    target_type: String,
    kind: String,
    domain: String,
    file_path: String,
    code_len: i32,
    sbe_score: f64,
    tags: String, // JSON text: '["a","b"]'
}

impl SqliteObjectRow {
    fn into_object_row(self) -> ObjectRow {
        let components: Vec<String> = serde_json::from_str(&self.components).unwrap_or_default();
        ObjectRow {
            name: self.name,
            kind: self.kind,
            components,
            dim_bound: self.dim_bound,
        }
    }
}

impl SqliteMorphismRow {
    fn into_morphism_row(self) -> MorphismRow {
        let tags: Vec<String> = serde_json::from_str(&self.tags).unwrap_or_default();
        MorphismRow {
            id: self.id,
            name: self.name,
            source_type: self.source_type,
            target_type: self.target_type,
            kind: self.kind,
            domain: self.domain,
            file_path: self.file_path,
            code_len: self.code_len,
            sbe_score: self.sbe_score,
            tags,
        }
    }
}

// ---------------------------------------------------------------------------
// Core implementation
// ---------------------------------------------------------------------------

impl AutoPDBPool {
    /// Connect to PostgreSQL.
    pub async fn postgres(url: &str) -> Result<Self> {
        let pool = PgPool::connect(url).await?;
        Ok(AutoPDBPool::Postgres(pool))
    }

    /// Connect to SQLite (file path or `:memory:`).
    pub async fn sqlite(url: &str) -> Result<Self> {
        let pool = SqlitePool::connect(url).await?;
        Ok(AutoPDBPool::Sqlite(pool))
    }

    /// Execute DDL to initialize the schema. Idempotent (CREATE IF NOT EXISTS).
    pub async fn init(&self) -> Result<()> {
        match self {
            AutoPDBPool::Postgres(pool) => {
                sqlx::raw_sql(POSTGRES_DDL).execute(pool).await?;
            }
            AutoPDBPool::Sqlite(pool) => {
                sqlx::raw_sql(SQLITE_DDL).execute(pool).await?;
            }
        }
        Ok(())
    }

    /// Load all objects from the database.
    pub async fn load_objects(&self) -> Result<Vec<ObjectRow>> {
        match self {
            AutoPDBPool::Postgres(pool) => {
                let rows: Vec<ObjectRow> =
                    sqlx::query_as("SELECT name, kind, components, dim_bound FROM autopdb.objects")
                        .fetch_all(pool)
                        .await?;
                Ok(rows)
            }
            AutoPDBPool::Sqlite(pool) => {
                let rows = sqlx::query("SELECT name, kind, components, dim_bound FROM objects")
                    .fetch_all(pool)
                    .await?;
                let result = rows
                    .into_iter()
                    .map(|row| {
                        SqliteObjectRow {
                            name: row.get("name"),
                            kind: row.get("kind"),
                            components: row.get("components"),
                            dim_bound: row.get("dim_bound"),
                        }
                        .into_object_row()
                    })
                    .collect();
                Ok(result)
            }
        }
    }

    /// Load all morphisms from the database.
    pub async fn load_morphisms(&self) -> Result<Vec<MorphismRow>> {
        match self {
            AutoPDBPool::Postgres(pool) => {
                let rows: Vec<MorphismRow> = sqlx::query_as(
                    "SELECT id, name, source_type, target_type, kind, domain, \
                     file_path, code_len, sbe_score, tags \
                     FROM autopdb.morphisms",
                )
                .fetch_all(pool)
                .await?;
                Ok(rows)
            }
            AutoPDBPool::Sqlite(pool) => {
                let rows = sqlx::query(
                    "SELECT id, name, source_type, target_type, kind, domain, \
                     file_path, code_len, sbe_score, tags \
                     FROM morphisms",
                )
                .fetch_all(pool)
                .await?;
                let result = rows
                    .into_iter()
                    .map(|row| {
                        SqliteMorphismRow {
                            id: row.get("id"),
                            name: row.get("name"),
                            source_type: row.get("source_type"),
                            target_type: row.get("target_type"),
                            kind: row.get("kind"),
                            domain: row.get("domain"),
                            file_path: row.get("file_path"),
                            code_len: row.get("code_len"),
                            sbe_score: row.get("sbe_score"),
                            tags: row.get("tags"),
                        }
                        .into_morphism_row()
                    })
                    .collect();
                Ok(result)
            }
        }
    }

    /// Upsert an object row. INSERT...ON CONFLICT updates kind, components, dim_bound.
    pub async fn insert_object(&self, row: &ObjectRow) -> Result<()> {
        match self {
            AutoPDBPool::Postgres(pool) => {
                sqlx::query(
                    "INSERT INTO autopdb.objects (name, kind, components, dim_bound) \
                     VALUES ($1, $2, $3, $4) \
                     ON CONFLICT (name) DO UPDATE SET \
                       kind = EXCLUDED.kind, \
                       components = EXCLUDED.components, \
                       dim_bound = EXCLUDED.dim_bound, \
                       updated_at = now()",
                )
                .bind(&row.name)
                .bind(&row.kind)
                .bind(&row.components)
                .bind(row.dim_bound)
                .execute(pool)
                .await?;
            }
            AutoPDBPool::Sqlite(pool) => {
                let components_json = serde_json::to_string(&row.components)?;
                sqlx::query(
                    "INSERT INTO objects (name, kind, components, dim_bound) \
                     VALUES ($1, $2, $3, $4) \
                     ON CONFLICT (name) DO UPDATE SET \
                       kind = excluded.kind, \
                       components = excluded.components, \
                       dim_bound = excluded.dim_bound, \
                       updated_at = datetime('now')",
                )
                .bind(&row.name)
                .bind(&row.kind)
                .bind(&components_json)
                .bind(row.dim_bound)
                .execute(pool)
                .await?;
            }
        }
        Ok(())
    }

    /// Upsert a morphism row. INSERT...ON CONFLICT updates all mutable fields.
    pub async fn insert_morphism(&self, row: &MorphismRow) -> Result<()> {
        match self {
            AutoPDBPool::Postgres(pool) => {
                sqlx::query(
                    "INSERT INTO autopdb.morphisms \
                       (id, name, source_type, target_type, kind, domain, \
                        file_path, code_len, sbe_score, tags) \
                     VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10) \
                     ON CONFLICT (id) DO UPDATE SET \
                       name = EXCLUDED.name, \
                       source_type = EXCLUDED.source_type, \
                       target_type = EXCLUDED.target_type, \
                       kind = EXCLUDED.kind, \
                       domain = EXCLUDED.domain, \
                       file_path = EXCLUDED.file_path, \
                       code_len = EXCLUDED.code_len, \
                       sbe_score = EXCLUDED.sbe_score, \
                       tags = EXCLUDED.tags",
                )
                .bind(&row.id)
                .bind(&row.name)
                .bind(&row.source_type)
                .bind(&row.target_type)
                .bind(&row.kind)
                .bind(&row.domain)
                .bind(&row.file_path)
                .bind(row.code_len)
                .bind(row.sbe_score)
                .bind(&row.tags)
                .execute(pool)
                .await?;
            }
            AutoPDBPool::Sqlite(pool) => {
                let tags_json = serde_json::to_string(&row.tags)?;
                sqlx::query(
                    "INSERT INTO morphisms \
                       (id, name, source_type, target_type, kind, domain, \
                        file_path, code_len, sbe_score, tags) \
                     VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10) \
                     ON CONFLICT (id) DO UPDATE SET \
                       name = excluded.name, \
                       source_type = excluded.source_type, \
                       target_type = excluded.target_type, \
                       kind = excluded.kind, \
                       domain = excluded.domain, \
                       file_path = excluded.file_path, \
                       code_len = excluded.code_len, \
                       sbe_score = excluded.sbe_score, \
                       tags = excluded.tags",
                )
                .bind(&row.id)
                .bind(&row.name)
                .bind(&row.source_type)
                .bind(&row.target_type)
                .bind(&row.kind)
                .bind(&row.domain)
                .bind(&row.file_path)
                .bind(row.code_len)
                .bind(row.sbe_score)
                .bind(&tags_json)
                .execute(pool)
                .await?;
            }
        }
        Ok(())
    }

    /// Refresh the compositions cache.
    /// PostgreSQL: REFRESH MATERIALIZED VIEW.
    /// SQLite: DELETE + re-INSERT from join query.
    pub async fn refresh_compositions(&self) -> Result<()> {
        match self {
            AutoPDBPool::Postgres(pool) => {
                sqlx::query("REFRESH MATERIALIZED VIEW CONCURRENTLY autopdb.compositions")
                    .execute(pool)
                    .await?;
            }
            AutoPDBPool::Sqlite(pool) => {
                sqlx::query("DELETE FROM compositions")
                    .execute(pool)
                    .await?;
                sqlx::query(
                    "INSERT INTO compositions (f_id, g_id, source, target, estimated_quality) \
                     SELECT f.id, g.id, f.source_type, g.target_type, \
                            f.sbe_score * g.sbe_score \
                     FROM morphisms f \
                     JOIN morphisms g ON f.target_type = g.source_type \
                     WHERE f.id != g.id \
                     ORDER BY f.sbe_score * g.sbe_score DESC",
                )
                .execute(pool)
                .await?;
            }
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Tests (SQLite :memory: for CI — no external database needed)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    async fn sqlite_pool() -> AutoPDBPool {
        let pool = AutoPDBPool::sqlite("sqlite::memory:").await.unwrap();
        pool.init().await.unwrap();
        pool
    }

    #[tokio::test]
    async fn test_init_sqlite() {
        let _pool = sqlite_pool().await;
        // If init() didn't panic, DDL executed successfully
    }

    #[tokio::test]
    async fn test_insert_and_load_objects() {
        let pool = sqlite_pool().await;

        let obj = ObjectRow {
            name: "Task".into(),
            kind: "Primitive".into(),
            components: vec!["input".into(), "output".into()],
            dim_bound: Some(2),
        };
        pool.insert_object(&obj).await.unwrap();

        let loaded = pool.load_objects().await.unwrap();
        assert_eq!(loaded.len(), 1);
        assert_eq!(loaded[0].name, "Task");
        assert_eq!(loaded[0].kind, "Primitive");
        assert_eq!(loaded[0].components, vec!["input", "output"]);
        assert_eq!(loaded[0].dim_bound, Some(2));
    }

    #[tokio::test]
    async fn test_insert_and_load_morphisms() {
        let pool = sqlite_pool().await;

        // Insert prerequisite objects (FK constraint)
        let obj_task = ObjectRow {
            name: "Task".into(),
            kind: "Primitive".into(),
            components: vec![],
            dim_bound: None,
        };
        let obj_code = ObjectRow {
            name: "Code".into(),
            kind: "Primitive".into(),
            components: vec![],
            dim_bound: None,
        };
        pool.insert_object(&obj_task).await.unwrap();
        pool.insert_object(&obj_code).await.unwrap();

        let morph = MorphismRow {
            id: "m1".into(),
            name: "monkey".into(),
            source_type: "Task".into(),
            target_type: "Code".into(),
            kind: "Skill".into(),
            domain: "agent".into(),
            file_path: "monkey.py".into(),
            code_len: 100,
            sbe_score: 0.9,
            tags: vec!["retinue".into(), "chaos".into()],
        };
        pool.insert_morphism(&morph).await.unwrap();

        let loaded = pool.load_morphisms().await.unwrap();
        assert_eq!(loaded.len(), 1);
        assert_eq!(loaded[0].name, "monkey");
        assert_eq!(loaded[0].sbe_score, 0.9);
        assert_eq!(loaded[0].tags, vec!["retinue", "chaos"]);
    }

    #[tokio::test]
    async fn test_upsert_object_updates_on_conflict() {
        let pool = sqlite_pool().await;

        let obj1 = ObjectRow {
            name: "Task".into(),
            kind: "Primitive".into(),
            components: vec![],
            dim_bound: Some(1),
        };
        pool.insert_object(&obj1).await.unwrap();

        // Upsert with updated kind and dim_bound
        let obj2 = ObjectRow {
            name: "Task".into(),
            kind: "Product".into(),
            components: vec!["a".into(), "b".into()],
            dim_bound: Some(3),
        };
        pool.insert_object(&obj2).await.unwrap();

        let loaded = pool.load_objects().await.unwrap();
        assert_eq!(loaded.len(), 1);
        assert_eq!(loaded[0].kind, "Product");
        assert_eq!(loaded[0].dim_bound, Some(3));
        assert_eq!(loaded[0].components, vec!["a", "b"]);
    }

    #[tokio::test]
    async fn test_refresh_compositions_sqlite() {
        let pool = sqlite_pool().await;

        // Insert objects
        for name in &["A", "B", "C"] {
            pool.insert_object(&ObjectRow {
                name: name.to_string(),
                kind: "Primitive".into(),
                components: vec![],
                dim_bound: None,
            })
            .await
            .unwrap();
        }

        // Insert f: A->B, g: B->C
        pool.insert_morphism(&MorphismRow {
            id: "f".into(),
            name: "f".into(),
            source_type: "A".into(),
            target_type: "B".into(),
            kind: "Skill".into(),
            domain: "test".into(),
            file_path: "f.py".into(),
            code_len: 50,
            sbe_score: 0.8,
            tags: vec![],
        })
        .await
        .unwrap();

        pool.insert_morphism(&MorphismRow {
            id: "g".into(),
            name: "g".into(),
            source_type: "B".into(),
            target_type: "C".into(),
            kind: "Skill".into(),
            domain: "test".into(),
            file_path: "g.py".into(),
            code_len: 60,
            sbe_score: 0.9,
            tags: vec![],
        })
        .await
        .unwrap();

        pool.refresh_compositions().await.unwrap();

        // Verify compositions were populated
        if let AutoPDBPool::Sqlite(ref sqlite_pool) = pool {
            let count: (i64,) = sqlx::query_as("SELECT COUNT(*) FROM compositions")
                .fetch_one(sqlite_pool)
                .await
                .unwrap();
            assert_eq!(count.0, 1, "f;g should produce one composition");
        }
    }

    #[tokio::test]
    async fn test_full_hydration_cycle() {
        use super::super::category_graph::CategoryGraph;

        let pool = sqlite_pool().await;

        // Insert objects and morphisms
        for name in &["Task", "Code", "Review"] {
            pool.insert_object(&ObjectRow {
                name: name.to_string(),
                kind: "Primitive".into(),
                components: vec![],
                dim_bound: Some(1),
            })
            .await
            .unwrap();
        }

        pool.insert_morphism(&MorphismRow {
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
        })
        .await
        .unwrap();

        pool.insert_morphism(&MorphismRow {
            id: "m2".into(),
            name: "jester".into(),
            source_type: "Code".into(),
            target_type: "Review".into(),
            kind: "Skill".into(),
            domain: "agent".into(),
            file_path: "jester.py".into(),
            code_len: 80,
            sbe_score: 0.85,
            tags: vec!["retinue".into()],
        })
        .await
        .unwrap();

        // Load and hydrate
        let objects = pool.load_objects().await.unwrap();
        let morphisms = pool.load_morphisms().await.unwrap();

        let graph = CategoryGraph::hydrate(objects, morphisms);
        assert_eq!(graph.object_count(), 3);
        assert_eq!(graph.morphism_count(), 2);
        assert_eq!(graph.by_source("Task").len(), 1);
        assert_eq!(graph.by_target("Review").len(), 1);
    }
}
