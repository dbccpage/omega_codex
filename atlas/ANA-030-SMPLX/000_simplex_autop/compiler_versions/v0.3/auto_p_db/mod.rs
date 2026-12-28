// Auto-generated module map for auto_p_db (Refactored)
// absorbed -> lambdas (8 prior absorptions)
// absorbed -> ascent/algebra/lambdas/l427 (crystallization from autopdb)
// absorbed -> ascent/algebra/lambdas/l428 (merkle digest from autopdb)
// absorbed -> ascent/algebra/lambdas/l429 (compatibility predicates from category_graph)
// absorbed -> ascent/algebra/lambdas/l430 (query_evaluation_functor)
// absorbed -> ascent/algebra/lambdas/l431 (query_category_equivalence)
// absorbed -> ascent/algebra/lambdas/l432 (parallel_query_coproduct_decomposition)
// absorbed -> ascent/algebra/lambdas/l433 (predicate_pushdown_naturality)
// absorbed -> ascent/algebra/lambdas/l434 (query_containment_natural_transformation)
// absorbed -> ascent/algebra/lambdas/l435 (query_plan_operators_functor_composition)
// absorbed -> ascent/algebra/lambdas/l436 (recursive_queries + recursive_cte merged)
// absorbed -> ascent/engine/categorical_query_engine (categorical_optimizer)
pub mod autopdb;
pub mod categorical_optimizer; // facade retained — consumers import from ascent/engine/categorical_query_engine
pub mod category_graph; // facade retained — l429 extracted compatibility predicates only
#[cfg(feature = "sql")]
pub mod driver;
pub mod parallel_query_coproduct_decomposition; // facade retained — canonical at l432
pub mod predicate_pushdown_naturality; // facade retained — canonical at l433
pub mod query_category_equivalence; // facade retained — canonical at l431
pub mod query_containment_natural_transformation; // facade retained — canonical at l434
pub mod query_evaluation_functor; // facade retained — canonical at l430
pub mod query_plan_operators_functor_composition; // facade retained — canonical at l435
pub mod recursive_cte_initial_algebra; // facade retained — merged into l436
pub mod recursive_queries_initial_algebras; // facade retained — merged into l436
pub mod row_types;
pub mod schema;
