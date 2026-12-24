//! # L060_2 — Geological Category Theory
//!
//! Category-theoretic models for stratigraphic correlation, diagenesis,
//! geological map gluing, depositional analogy, and biostratigraphic sheaves.
//!
//! Five sub-problems (Problems 6–10) united by a single operator primitive:
//! **categorical structure applied to geological observation**.
//!
//! ## Tower bridges (v2)
//!
//! | Direction | Lambda | Primitives consumed |
//! |-----------|--------|---------------------|
//! | down | L020 | `FiniteFunctor`, `check_identity_law`, `Coproduct`, `Equivalence` |
//! | down | L082 | `Presheaf` trait, `gluing_condition_check` |
//! | down | L161 | `FiniteCategory`, `validate_category`, `LawViolation` |
//! | up | L173 | sheaf cohomology (strat_sheaf) |
//! | up | L185 | ∞-Limits & Colimits (map_colimit) |
//! | up | L335 | cloth collapse / terminal colimit (map_colimit) |
//! | up | L405 | deep analogy (geological_analogy) |
//!
//! ## Goo register
//!
//! Two algorithmically irreducible union-find instances (O(α(n)) path
//! compression) quarantined in isolated functions:
//! - `diagenesis_functor::connected_components`
//! - `map_colimit::union_find_classes`

pub mod diagenesis_functor;
pub mod geological_analogy;
pub mod map_colimit;
pub mod strat_category;
pub mod strat_sheaf;
