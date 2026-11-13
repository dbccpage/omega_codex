//! Gauge selection (GS-000..GS-003): finite probes of candidate gauges,
//! ported from `code/python/src/gauge_selection/` (omega_codex, 2026-11-12).
//!
//! These functions evaluate formulas and fixed test vectors. None of them
//! proves that a gauge satisfies an axiom for all inputs or that a closed form
//! is optimal; each function's documentation says what it computes.
//!
//! AuthorityEffect: None.

pub mod gs000_coord_additivity;
pub mod gs001_m_compatible;
pub mod gs002_so_k;
pub mod gs003_observer_geometries;
