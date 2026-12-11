---
pattern_id: HP_PY_023
name: uow_test_fixture_epoch_parameterization_and_result_assertion
category: helpful_pattern
operad_type: Morphism
operad_source_colours: ["Code"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: AP_PY_023_discarded_uow_result_and_duplicate_epoch_seeding
language: python
authority_effect: None
---

# Helpful Pattern: UoW Test Fixture Epoch Parameterization & Result Assertion (`HP_PY_023`)

## Description

Test fixture helpers that write to transactional Unit of Work storage must explicitly parameterize identifying keys (such as `estate_ref` and `epoch`) to maintain relational integrity, and must assert the `Result` of persistence calls immediately to ensure test setups fail closed upon write error.

## Implementation Pattern

```python
def seed_catalog(
    uow: SqliteUnitOfWork,
    catalog_id: str,
    event_id: str,
    estate_ref: str = "canonical",
    epoch: int = 1,
) -> None:
    """Seed a catalog and associated domain event, failing fast on persistence errors."""
    catalog = EstateCatalogV3(
        catalog_id=catalog_id,
        estate_ref=EstateRef(estate_ref),
        epoch=epoch,
        compiled_at=datetime.now(timezone.utc),
        skills={},
        operations={},
        capability_slices={},
        aliases={},
        catalog_digest=ContentDigest.empty_sha256(),
    )
    event = EstateCapturedV3.create(
        event_id=event_id,
        correlation_id="corr-seed-01",
        causation_id="cause-seed-01",
    )
    result = uow.save_catalog(catalog, (event,))
    assert result.is_ok, f"Failed to seed catalog: {result.unwrap_err() if result.is_err else ''}"
```

## Benefits

- Guarantees immediate, descriptive test failure when persistence constraints are violated.
- Allows multiple catalogs and events to be seeded within the same test database by varying `epoch` or `estate_ref`.
- Eliminates silent test fixture poisoning and prevents false downstream failure diagnoses.
