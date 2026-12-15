//! Observer constructor.
//!
//! Validates representation well-formedness only.
//! MUST NOT rank, reward, or decide candidate acceptance.

use crate::obstruction_engine::types::observer::Observer;
use std::collections::HashSet;

pub struct ObserverConstructor;

#[derive(Debug, PartialEq, Eq)]
pub enum ObserverConstructError {
    DuplicateScopeEntry(String),
    DuplicateEdge(String, String),
    EdgeEndpointNotInScope(String, String, String),
    EdgeOverlapBetweenInteriorAndBoundary(String, String),
}

impl ObserverConstructor {
    pub fn try_build(
        scope: Vec<String>,
        interior_edges: Vec<(String, String)>,
        boundary_edges: Vec<(String, String)>,
    ) -> Result<Observer, ObserverConstructError> {
        let mut scope_set = HashSet::new();
        for node in &scope {
            if !scope_set.insert(node.clone()) {
                return Err(ObserverConstructError::DuplicateScopeEntry(node.clone()));
            }
        }

        let mut interior_set = HashSet::new();
        for edge in &interior_edges {
            if !scope_set.contains(&edge.0) {
                return Err(ObserverConstructError::EdgeEndpointNotInScope(
                    edge.0.clone(),
                    edge.0.clone(),
                    edge.1.clone(),
                ));
            }
            if !scope_set.contains(&edge.1) {
                return Err(ObserverConstructError::EdgeEndpointNotInScope(
                    edge.1.clone(),
                    edge.0.clone(),
                    edge.1.clone(),
                ));
            }
            if !interior_set.insert(edge.clone()) {
                return Err(ObserverConstructError::DuplicateEdge(
                    edge.0.clone(),
                    edge.1.clone(),
                ));
            }
        }

        let mut boundary_set = HashSet::new();
        for edge in &boundary_edges {
            if !scope_set.contains(&edge.0) {
                return Err(ObserverConstructError::EdgeEndpointNotInScope(
                    edge.0.clone(),
                    edge.0.clone(),
                    edge.1.clone(),
                ));
            }
            if !scope_set.contains(&edge.1) {
                return Err(ObserverConstructError::EdgeEndpointNotInScope(
                    edge.1.clone(),
                    edge.0.clone(),
                    edge.1.clone(),
                ));
            }
            if interior_set.contains(edge) {
                return Err(
                    ObserverConstructError::EdgeOverlapBetweenInteriorAndBoundary(
                        edge.0.clone(),
                        edge.1.clone(),
                    ),
                );
            }
            if !boundary_set.insert(edge.clone()) {
                return Err(ObserverConstructError::DuplicateEdge(
                    edge.0.clone(),
                    edge.1.clone(),
                ));
            }
        }

        Ok(Observer {
            scope,
            interior_edges,
            boundary_edges,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_observer() {
        let res = ObserverConstructor::try_build(
            vec!["A".to_string(), "B".to_string()],
            vec![("A".to_string(), "B".to_string())],
            vec![],
        );
        assert!(res.is_ok());
    }

    #[test]
    fn test_duplicate_scope() {
        let res =
            ObserverConstructor::try_build(vec!["A".to_string(), "A".to_string()], vec![], vec![]);
        assert_eq!(
            res,
            Err(ObserverConstructError::DuplicateScopeEntry("A".to_string()))
        );
    }

    #[test]
    fn test_endpoint_not_in_scope() {
        let res = ObserverConstructor::try_build(
            vec!["A".to_string()],
            vec![("A".to_string(), "B".to_string())],
            vec![],
        );
        assert_eq!(
            res,
            Err(ObserverConstructError::EdgeEndpointNotInScope(
                "B".to_string(),
                "A".to_string(),
                "B".to_string()
            ))
        );
    }

    #[test]
    fn test_overlap_interior_boundary() {
        let res = ObserverConstructor::try_build(
            vec!["A".to_string(), "B".to_string()],
            vec![("A".to_string(), "B".to_string())],
            vec![("A".to_string(), "B".to_string())],
        );
        assert_eq!(
            res,
            Err(
                ObserverConstructError::EdgeOverlapBetweenInteriorAndBoundary(
                    "A".to_string(),
                    "B".to_string()
                )
            )
        );
    }
}
