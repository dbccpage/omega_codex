use anyhow::{anyhow, Result};

use crate::obstruction_engine::types::{
    AdjunctionInfo, AlgebraicLiftResult, CategoricalLiftResult, FunctorType,
    NaturalTransformationInfo, TopologicalLiftResult,
};

pub fn compose_algebraic_lifts(
    left: &AlgebraicLiftResult,
    right: &AlgebraicLiftResult,
) -> Result<AlgebraicLiftResult> {
    if left.structure_type != right.structure_type {
        return Err(anyhow!(
            "cannot compose algebraic lifts with different structure types"
        ));
    }

    let mut signature = left.signature.clone();
    for operation in &right.signature {
        match signature
            .iter()
            .find(|existing| existing.name == operation.name)
        {
            Some(existing) if existing == operation => {}
            Some(_) => {
                return Err(anyhow!(
                    "cannot compose algebraic lifts with incompatible operation `{}`",
                    operation.name
                ));
            }
            None => signature.push(operation.clone()),
        }
    }

    let mut identities = left.identities.clone();
    for identity in &right.identities {
        match identities
            .iter()
            .find(|existing| existing.name == identity.name)
        {
            Some(existing) if existing == identity => {}
            Some(_) => {
                return Err(anyhow!(
                    "cannot compose algebraic lifts with incompatible identity `{}`",
                    identity.name
                ));
            }
            None => identities.push(identity.clone()),
        }
    }

    AlgebraicLiftResult::new(left.structure_type, signature, identities)
        .map_err(|err| anyhow!(err.to_string()))
}

pub fn compose_topological_lifts(
    left: &TopologicalLiftResult,
    right: &TopologicalLiftResult,
) -> Result<TopologicalLiftResult> {
    Ok(TopologicalLiftResult {
        space_type: right.space_type,
        basis_description: right.basis_description.clone(),
        preserved_properties: left
            .preserved_properties
            .iter()
            .filter(|property| right.preserved_properties.contains(property))
            .copied()
            .collect(),
        continuity_flag: left.continuity_flag && right.continuity_flag,
        homeomorphism_flag: left.homeomorphism_flag && right.homeomorphism_flag,
        compact_flag: left.compact_flag && right.compact_flag,
        connected_flag: left.connected_flag && right.connected_flag,
    })
}

pub fn add_natural_transformation(
    result: &mut CategoricalLiftResult,
    name: &str,
    source_functor: &str,
    target_functor: &str,
    is_isomorphism: bool,
) {
    result
        .natural_transformations
        .push(NaturalTransformationInfo {
            name: name.to_string(),
            source_functor: source_functor.to_string(),
            target_functor: target_functor.to_string(),
            is_isomorphism,
        });
}

pub fn set_adjunction(
    result: &mut CategoricalLiftResult,
    left: &str,
    right: &str,
    unit: &str,
    counit: &str,
) {
    result.adjunction = Some(AdjunctionInfo {
        left_adjoint: left.to_string(),
        right_adjoint: right.to_string(),
        unit: unit.to_string(),
        counit: counit.to_string(),
    });
}

pub fn compose_categorical_lifts(
    left: &CategoricalLiftResult,
    right: &CategoricalLiftResult,
) -> Result<CategoricalLiftResult> {
    Ok(CategoricalLiftResult {
        source_category: left.source_category.clone(),
        target_category: right.target_category.clone(),
        functor_type: compose_functor_types(left.functor_type, right.functor_type),
        is_faithful: left.is_faithful && right.is_faithful,
        is_full: left.is_full && right.is_full,
        natural_transformations: Vec::new(),
        adjunction: None,
    })
}

pub fn compose_functor_types(left: FunctorType, right: FunctorType) -> FunctorType {
    match (left, right) {
        (FunctorType::Covariant, FunctorType::Covariant) => FunctorType::Covariant,
        (FunctorType::Contravariant, FunctorType::Contravariant) => FunctorType::Covariant,
        (FunctorType::Covariant, FunctorType::Contravariant) => FunctorType::Contravariant,
        (FunctorType::Contravariant, FunctorType::Covariant) => FunctorType::Contravariant,
        _ => FunctorType::Bifunctor,
    }
}
