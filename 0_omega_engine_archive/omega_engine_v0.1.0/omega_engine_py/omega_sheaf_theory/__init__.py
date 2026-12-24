"""Python mirror of the Rust crate ``crates/omega_sheaf_theory``.

Folder-name matched to the Rust workspace member. Port contents incrementally.
"""

# BEGIN GENERATED RUST SURFACE
# Lazy Rust-surface exports; existing Python implementations win.
from importlib import import_module as _rust_surface_import_module

_RUST_SURFACE_EXPORTS = {
    "AlgebraicStructure": "omega_sheaf_theory.sheaf_theory.presheaf.sieve_algebra",
    "CertifiedChainComplex": "omega_sheaf_theory.sheaf_theory.sheaf_complex",
    "CertifiedSheaf": "omega_sheaf_theory.sheaf_theory.restriction",
    "ChainComplex": "omega_sheaf_theory.sheaf_theory.sheaf_complex",
    "ChainComplexError": "omega_sheaf_theory.sheaf_theory.sheaf_complex",
    "ChainComplexWitness": "omega_sheaf_theory.sheaf_theory.sheaf_complex",
    "ConstantSheafComplex": "omega_sheaf_theory.sheaf_theory.sheaf_complex",
    "ConstantSheafI32": "omega_sheaf_theory.sheaf_theory.sheaf_complex",
    "Contains": "omega_sheaf_theory.sheaf_theory.restriction",
    "FiniteCategoryError": "omega_sheaf_theory.sheaf_theory.presheaf.finite_category",
    "ForcingWitness": "omega_sheaf_theory.sheaf_theory.presheaf.kripke_joyal",
    "GermWitness": "omega_sheaf_theory.sheaf_theory.stalk",
    "GlobalSection": "omega_sheaf_theory.sheaf_theory.section",
    "GluingWitness": "omega_sheaf_theory.sheaf_theory.restriction",
    "Intersect": "omega_sheaf_theory.sheaf_theory.restriction",
    "Interval": "omega_sheaf_theory.sheaf_theory.sheaf_complex",
    "KripkeJoyalError": "omega_sheaf_theory.sheaf_theory.presheaf.kripke_joyal",
    "KripkeJoyalSemantics": "omega_sheaf_theory.sheaf_theory.presheaf.kripke_joyal",
    "Presheaf": "omega_sheaf_theory.sheaf_theory.restriction",
    "Restriction": "omega_sheaf_theory.finite",
    "RestrictionError": "omega_sheaf_theory.sheaf_theory.restriction",
    "RestrictionPresheaf": "omega_sheaf_theory.sheaf_theory.sheaf_complex",
    "Section": "omega_sheaf_theory.finite",
    "SectionError": "omega_sheaf_theory.sheaf_theory.section",
    "SectionWitness": "omega_sheaf_theory.sheaf_theory.section",
    "Sheaf": "omega_sheaf_theory.sheaf_theory.restriction",
    "SheafCondition": "omega_sheaf_theory.finite",
    "SheafError": "omega_sheaf_theory.finite",
    "SheafMorphism": "omega_sheaf_theory.sheaf_theory.sheaf_complex",
    "SieveAlgebra": "omega_sheaf_theory.sheaf_theory.presheaf.sieve_algebra",
    "SieveError": "omega_sheaf_theory.sheaf_theory.presheaf.sieve",
    "Stalk": "omega_sheaf_theory.finite",
    "StalkError": "omega_sheaf_theory.sheaf_theory.stalk",
    "Support": "omega_sheaf_theory.sheaf_theory.section",
    "SymbolicFiniteCategory": "omega_sheaf_theory.sheaf_theory.presheaf.finite_category",
    "SymbolicFiniteCategoryWitness": "omega_sheaf_theory.sheaf_theory.presheaf.finite_category",
    "SymbolicSieve": "omega_sheaf_theory.sheaf_theory.presheaf.sieve",
    "SymbolicSieveMetadataWitness": "omega_sheaf_theory.sheaf_theory.presheaf.sieve",
    "TheoremProvenance": "omega_sheaf_theory.sheaf_theory.presheaf.finite_category",
    "ZeroMorphism": "omega_sheaf_theory.sheaf_theory.sheaf_complex",
    "add_checked": "omega_sheaf_theory.sheaf_theory.presheaf.sieve",
    "checked_indices": "omega_sheaf_theory.sheaf_theory.sheaf_complex",
    "contains": "omega_sheaf_theory.sheaf_theory.section",
    "elements": "omega_sheaf_theory.sheaf_theory.presheaf.sieve",
    "evaluate_obstruction": "omega_sheaf_theory.finite",
    "from_external_witness": "omega_sheaf_theory.sheaf_theory.presheaf.kripke_joyal",
    "from_values_checked": "omega_sheaf_theory.sheaf_theory.section",
    "glue_sections_checked": "omega_sheaf_theory.sheaf_theory.section",
    "implies_sieve": "omega_sheaf_theory.sheaf_theory.presheaf.sieve_algebra",
    "inner": "omega_sheaf_theory.sheaf_theory.restriction",
    "intersect": "omega_sheaf_theory.sheaf_theory.section",
    "is_empty": "omega_sheaf_theory.sheaf_theory.section",
    "is_global": "omega_sheaf_theory.sheaf_theory.section",
    "is_total": "omega_sheaf_theory.sheaf_theory.section",
    "len": "omega_sheaf_theory.sheaf_theory.section",
    "level": "omega_sheaf_theory.sheaf_theory.presheaf.kripke_joyal",
    "new": "omega_sheaf_theory.finite",
    "new_certified": "omega_sheaf_theory.sheaf_theory.restriction",
    "new_checked": "omega_sheaf_theory.sheaf_theory.section",
    "new_symbolic": "omega_sheaf_theory.sheaf_theory.presheaf.finite_category",
    "nodes": "omega_sheaf_theory.sheaf_theory.section",
    "object_count": "omega_sheaf_theory.sheaf_theory.presheaf.finite_category",
    "point": "omega_sheaf_theory.sheaf_theory.stalk",
    "provenance": "omega_sheaf_theory.sheaf_theory.presheaf.finite_category",
    "representative_open": "omega_sheaf_theory.sheaf_theory.stalk",
    "representative_section": "omega_sheaf_theory.sheaf_theory.stalk",
    "restrict": "omega_sheaf_theory.finite",
    "section_to_vector_checked": "omega_sheaf_theory.sheaf_theory.section",
    "sections_match_on_overlap": "omega_sheaf_theory.sheaf_theory.section",
    "support": "omega_sheaf_theory.sheaf_theory.section",
    "union": "omega_sheaf_theory.sheaf_theory.section",
    "value": "omega_sheaf_theory.sheaf_theory.section",
    "verification_source": "omega_sheaf_theory.sheaf_theory.presheaf.finite_category",
    "verify_axioms": "omega_sheaf_theory.sheaf_theory.presheaf.finite_category",
    "verify_forcing_semantics": "omega_sheaf_theory.sheaf_theory.presheaf.kripke_joyal",
    "verify_global_section": "omega_sheaf_theory.finite",
    "verify_right_ideal_axiom": "omega_sheaf_theory.sheaf_theory.presheaf.sieve",
    "witness": "omega_sheaf_theory.sheaf_theory.presheaf.finite_category",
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
