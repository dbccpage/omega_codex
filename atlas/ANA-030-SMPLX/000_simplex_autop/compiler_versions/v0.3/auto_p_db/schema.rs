//! --- yaml
//! title: schema
//! file_name: schema.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/store/schema.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier
//! substrate: Rust
//! description: >
//!   DDL constants for the AutoPDB relational schema. PostgreSQL is the primary
//!   target. SQLite compatibility via feature flag.
//! content_hash: 1312861640e03dd688185bbfd44d9f0e9de9694e7c3c5e2d987af651afa1aa3e
//! version: 1
//! ---

/// PostgreSQL DDL for the AutoPDB schema.
///
/// Creates the `autopdb` schema with two tables (objects, morphisms),
/// four covering indexes (source, target, domain, name), and one
/// materialized view (compositions).
pub const POSTGRES_DDL: &str = r#"
CREATE SCHEMA IF NOT EXISTS autopdb;

-- The type universe: all objects in the category
CREATE TABLE IF NOT EXISTS autopdb.objects (
    name        TEXT PRIMARY KEY,
    kind        TEXT NOT NULL DEFAULT 'Primitive',
    components  TEXT[] NOT NULL DEFAULT '{}',
    dim_bound   INTEGER,
    created_at  TIMESTAMPTZ NOT NULL DEFAULT now(),
    updated_at  TIMESTAMPTZ NOT NULL DEFAULT now()
);

-- All morphisms (arrows) in the category
CREATE TABLE IF NOT EXISTS autopdb.morphisms (
    id          TEXT PRIMARY KEY,
    name        TEXT NOT NULL,
    source_type TEXT NOT NULL REFERENCES autopdb.objects(name),
    target_type TEXT NOT NULL REFERENCES autopdb.objects(name),
    kind        TEXT NOT NULL DEFAULT 'Skill',
    domain      TEXT NOT NULL DEFAULT 'unknown',
    file_path   TEXT NOT NULL DEFAULT 'unknown',
    code_len    INTEGER NOT NULL DEFAULT 0,
    sbe_score   DOUBLE PRECISION NOT NULL DEFAULT 1.0,
    tags        TEXT[] NOT NULL DEFAULT '{}',
    created_at  TIMESTAMPTZ NOT NULL DEFAULT now()
);

-- 4-index query model (mirrors the in-memory adj_out, adj_in, domain_index, name_index)
CREATE INDEX IF NOT EXISTS idx_morphisms_source ON autopdb.morphisms(source_type);
CREATE INDEX IF NOT EXISTS idx_morphisms_target ON autopdb.morphisms(target_type);
CREATE INDEX IF NOT EXISTS idx_morphisms_domain ON autopdb.morphisms(domain);
CREATE INDEX IF NOT EXISTS idx_morphisms_name   ON autopdb.morphisms(name);

-- Precomputed composition edges (refreshed on mutation)
CREATE MATERIALIZED VIEW IF NOT EXISTS autopdb.compositions AS
SELECT
    f.id AS f_id,
    g.id AS g_id,
    f.source_type AS source,
    g.target_type AS target,
    f.sbe_score * g.sbe_score AS estimated_quality
FROM autopdb.morphisms f
JOIN autopdb.morphisms g ON f.target_type = g.source_type
WHERE f.id != g.id
ORDER BY estimated_quality DESC;

CREATE UNIQUE INDEX IF NOT EXISTS idx_compositions_pair
    ON autopdb.compositions(f_id, g_id);
"#;

/// SQLite DDL for edge/embedded/testing mode.
///
/// Mirrors the PostgreSQL schema minus array types (uses JSON text),
/// TIMESTAMPTZ (uses TEXT ISO-8601), and materialized views (uses a
/// regular table with manual refresh).
pub const SQLITE_DDL: &str = r#"
CREATE TABLE IF NOT EXISTS objects (
    name        TEXT PRIMARY KEY,
    kind        TEXT NOT NULL DEFAULT 'Primitive',
    components  TEXT NOT NULL DEFAULT '[]',
    dim_bound   INTEGER,
    created_at  TEXT NOT NULL DEFAULT (datetime('now')),
    updated_at  TEXT NOT NULL DEFAULT (datetime('now'))
);

CREATE TABLE IF NOT EXISTS morphisms (
    id          TEXT PRIMARY KEY,
    name        TEXT NOT NULL,
    source_type TEXT NOT NULL REFERENCES objects(name),
    target_type TEXT NOT NULL REFERENCES objects(name),
    kind        TEXT NOT NULL DEFAULT 'Skill',
    domain      TEXT NOT NULL DEFAULT 'unknown',
    file_path   TEXT NOT NULL DEFAULT 'unknown',
    code_len    INTEGER NOT NULL DEFAULT 0,
    sbe_score   REAL NOT NULL DEFAULT 1.0,
    tags        TEXT NOT NULL DEFAULT '[]',
    created_at  TEXT NOT NULL DEFAULT (datetime('now'))
);

CREATE INDEX IF NOT EXISTS idx_morphisms_source ON morphisms(source_type);
CREATE INDEX IF NOT EXISTS idx_morphisms_target ON morphisms(target_type);
CREATE INDEX IF NOT EXISTS idx_morphisms_domain ON morphisms(domain);
CREATE INDEX IF NOT EXISTS idx_morphisms_name   ON morphisms(name);

-- Composition cache (manual refresh — no materialized views in SQLite)
CREATE TABLE IF NOT EXISTS compositions (
    f_id        TEXT NOT NULL,
    g_id        TEXT NOT NULL,
    source      TEXT NOT NULL,
    target      TEXT NOT NULL,
    estimated_quality REAL NOT NULL,
    PRIMARY KEY (f_id, g_id)
);
"#;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_postgres_ddl_not_empty() {
        assert!(POSTGRES_DDL.contains("CREATE SCHEMA"));
        assert!(POSTGRES_DDL.contains("autopdb.objects"));
        assert!(POSTGRES_DDL.contains("autopdb.morphisms"));
        assert!(POSTGRES_DDL.contains("autopdb.compositions"));
        assert!(POSTGRES_DDL.contains("idx_morphisms_source"));
    }

    #[test]
    fn test_sqlite_ddl_not_empty() {
        assert!(SQLITE_DDL.contains("CREATE TABLE"));
        assert!(SQLITE_DDL.contains("objects"));
        assert!(SQLITE_DDL.contains("morphisms"));
        assert!(SQLITE_DDL.contains("compositions"));
    }
}
