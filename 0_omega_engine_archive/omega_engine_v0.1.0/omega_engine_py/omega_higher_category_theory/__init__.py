"""Higher Category Theory mirror module."""

from .fibration import (
    LayerTransition,
    GrothendieckConstruction,
)
from .higher_category_boundary import (
    TwoCell,
    AssociatorWitness,
    UnitWitness,
    PentagonWitness,
    TriangleWitness,
    BicategoryTransportSketch,
    NaturalTransformation,
)
from .tower import TowerLevel as TowerLevel, HigherCategoryTower as HigherCategoryTower

__all__ = [
    "LayerTransition",
    "GrothendieckConstruction",
    "TwoCell",
    "AssociatorWitness",
    "UnitWitness",
    "PentagonWitness",
    "TriangleWitness",
    "BicategoryTransportSketch",
    "NaturalTransformation",
    "TowerLevel",
    "HigherCategoryTower",
]

# BEGIN GENERATED RUST SURFACE
# Lazy Rust-surface exports; existing Python implementations win.
from importlib import import_module as _rust_surface_import_module

_RUST_SURFACE_EXPORTS = {
    "AmbientError": "omega_higher_category_theory.infinity_one.ambient",
    "AmbientInfinityOneCategory": "omega_higher_category_theory.infinity_one.ambient",
    "Cell2Id": "omega_higher_category_theory.infinity_one.ambient",
    "CofiberError": "omega_higher_category_theory.infinity_one.cofiber",
    "CofiberSequence": "omega_higher_category_theory.infinity_one.cofiber",
    "ConeLeg": "omega_higher_category_theory.infinity_one.limits",
    "DeltaMorphism": "omega_higher_category_theory.simplicial.simplex",
    "DeltaObject": "omega_higher_category_theory.simplicial.simplex",
    "FiniteNerve": "omega_higher_category_theory.simplicial.nerve",
    "FiniteShadow": "omega_higher_category_theory.pro_objects.shadow_tower",
    "HigherCell2": "omega_higher_category_theory.infinity_one.ambient",
    "HigherMorphism": "omega_higher_category_theory.infinity_one.ambient",
    "HigherObject": "omega_higher_category_theory.infinity_one.ambient",
    "HomologicalObstructionSignature": "omega_higher_category_theory.tower",
    "HornError": "omega_higher_category_theory.simplicial.horn",
    "HornFiller": "omega_higher_category_theory.simplicial.horn",
    "HornInclusion": "omega_higher_category_theory.simplicial.horn",
    "LimitCone": "omega_higher_category_theory.infinity_one.limits",
    "LimitError": "omega_higher_category_theory.infinity_one.limits",
    "MorphismId": "omega_higher_category_theory.infinity_one.ambient",
    "MorphismKind": "omega_higher_category_theory.infinity_one.ambient",
    "NerveError": "omega_higher_category_theory.simplicial.nerve",
    "NerveSimplex": "omega_higher_category_theory.simplicial.nerve",
    "ORDER": "omega_higher_category_theory.tower",
    "ObjectId": "omega_higher_category_theory.infinity_one.ambient",
    "OmegaLayer": "omega_higher_category_theory.tower",
    "OmegaTowerSpine": "omega_higher_category_theory.tower",
    "ProLimitCone": "omega_higher_category_theory.pro_objects.limit_cone",
    "ProLimitError": "omega_higher_category_theory.pro_objects.limit_cone",
    "PushoutError": "omega_higher_category_theory.infinity_one.pushout",
    "PushoutSquare": "omega_higher_category_theory.infinity_one.pushout",
    "ResidualStatus": "omega_higher_category_theory.infinity_one.cofiber",
    "ShadowIndex": "omega_higher_category_theory.pro_objects.shadow_tower",
    "ShadowProjection": "omega_higher_category_theory.pro_objects.limit_cone",
    "ShadowTower": "omega_higher_category_theory.pro_objects.shadow_tower",
    "ShadowTowerError": "omega_higher_category_theory.pro_objects.shadow_tower",
    "ShadowTransition": "omega_higher_category_theory.pro_objects.shadow_tower",
    "SimplexError": "omega_higher_category_theory.simplicial.simplex",
    "TowerEdge": "omega_higher_category_theory.tower",
    "TowerError": "omega_higher_category_theory.tower",
    "canonical": "omega_higher_category_theory.tower",
    "cardinality": "omega_higher_category_theory.simplicial.simplex",
    "coface": "omega_higher_category_theory.simplicial.simplex",
    "dimension": "omega_higher_category_theory.simplicial.horn",
    "identity": "omega_higher_category_theory.simplicial.simplex",
    "image": "omega_higher_category_theory.simplicial.simplex",
    "included_faces": "omega_higher_category_theory.simplicial.horn",
    "missing_face": "omega_higher_category_theory.simplicial.horn",
    "new": "omega_higher_category_theory.simplicial.horn",
    "next": "omega_higher_category_theory.tower",
    "role": "omega_higher_category_theory.tower",
    "source": "omega_higher_category_theory.simplicial.simplex",
    "symbol": "omega_higher_category_theory.tower",
    "target": "omega_higher_category_theory.simplicial.simplex",
    "transition_map": "omega_higher_category_theory.pro_objects.shadow_tower",
    "validate": "omega_higher_category_theory.infinity_one.ambient",
    "with_homological_core": "omega_higher_category_theory.tower",
}


def __getattr__(name: str):
    target = _RUST_SURFACE_EXPORTS.get(name)
    if target is None:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    module = _rust_surface_import_module(target)
    value = getattr(module, name)
    globals()[name] = value
    return value


__all__ = sorted(set(globals().get("__all__", ())) | set(_RUST_SURFACE_EXPORTS))
# END GENERATED RUST SURFACE
