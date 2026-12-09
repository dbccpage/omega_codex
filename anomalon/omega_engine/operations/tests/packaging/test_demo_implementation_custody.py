"""Current demo implementation custody; retained catalog bytes are immutable."""

from __future__ import annotations

from pathlib import PurePosixPath

import pytest

from anomalon.omega_engine.pfp.infrastructure.demos import catalog

CURRENT_MSSN_SOURCES = (
    "domain/mssn_research/__init__.py",
    *("domain/mssn_research/grammar/" + name for name in (
        "__init__.py", "authority.py", "authority_policies.py", "entities.py", "errors.py",
        "exact_structures.py", "foundational_policies.py", "lexical.py", "lift_policies.py",
        "ports.py", "quantification.py", "quantifier_policies.py", "rewriting.py",
        "rewriting_policies.py", "spectral_geometry.py", "spectral_policies.py",
    )),
    *("domain/mssn_research/packets/" + name for name in (
        "__init__.py", "entities.py", "errors.py", "invariants.py", "parser.py", "value_objects.py",
    )),
    *("domain/mssn_research/shared_kernel/" + name for name in (
        "__init__.py", "result.py", "value_objects.py",
    )),
    "infrastructure/adapters/mssn_research/contracts/grammar/ledger_codec.py",
    "infrastructure/adapters/mssn_research/contracts/grammar/ledger_repository.py",
)
RETIRED_MSSN_SOURCES = frozenset(
    "infrastructure/adapters/mssn_research/contracts/" + name for name in (
        "grammar/entities.py", "grammar/errors.py", "grammar/invariants.py",
        "grammar/repository.py", "grammar/value_objects.py", "packets/entities.py",
        "packets/errors.py", "packets/invariants.py", "packets/value_objects.py",
        "shared_kernel/__init__.py", "shared_kernel/result.py", "shared_kernel/value_objects.py",
    )
)
MUTATION_SOURCES = (
    "domain/mssn_research/grammar/entities.py",
    "domain/mssn_research/grammar/spectral_policies.py",
    "domain/mssn_research/packets/parser.py",
    "infrastructure/adapters/mssn_research/contracts/grammar/ledger_codec.py",
)


class CurrentResources:
    """Redirect selected bytes, while delegating all other resource reads."""

    def __init__(self, original, prefix, replacements, probes):
        self.original = original
        self.prefix = prefix
        self.replacements = replacements
        self.probes = probes

    def joinpath(self, *descendants):
        relative = str(PurePosixPath(self.prefix, *descendants))
        assert relative not in RETIRED_MSSN_SOURCES, "retired implementation source probed: " + relative
        self.probes.append(relative)
        return self.replacements.get(relative, self.original.joinpath(*descendants))


@pytest.fixture
def current_resources(monkeypatch):
    original_files = catalog.files
    catalog_resource = original_files(catalog.PACKAGE).joinpath("catalog.json")
    original_catalog = catalog_resource.read_bytes()
    replacements, probes = {}, []

    def files(package):
        name = package if isinstance(package, str) else package.__name__
        assert name != "omega_engine_providers", "retired provider owner must not be probed"
        original = original_files(package)
        if name == "anomalon.omega_engine.pfp" or name.startswith("anomalon.omega_engine.pfp."):
            prefix = name.removeprefix("anomalon.omega_engine.pfp").strip(".").replace(".", "/")
            return CurrentResources(original, prefix, replacements, probes)
        return original

    monkeypatch.setattr(catalog, "files", files)
    try:
        yield original_files("anomalon.omega_engine.pfp"), replacements, probes
    finally:
        assert catalog_resource.read_bytes() == original_catalog


def test_implementation_digest_binds_closed_current_mssn_source_set(current_resources):
    _original, _replacements, probes = current_resources
    assert len(CURRENT_MSSN_SOURCES) == len(set(CURRENT_MSSN_SOURCES)) == 28
    result = catalog.implementation_digest()
    assert len(result) == 64
    bound = {
        path for path in probes
        if path.startswith("domain/mssn_research/")
        or path in CURRENT_MSSN_SOURCES[-2:]
    }
    assert bound == set(CURRENT_MSSN_SOURCES)
    assert not set(probes) & RETIRED_MSSN_SOURCES


@pytest.mark.parametrize("source", MUTATION_SOURCES, ids=("grammar-entity", "split-policy", "packet-parser", "ledger-codec"))
def test_current_successor_mutation_changes_digest_and_missing_bytes_refuse(current_resources, tmp_path, source):
    original, replacements, probes = current_resources
    retained = original.joinpath(source).read_bytes()
    selected = tmp_path / "current-source.py"
    selected.write_bytes(retained)
    replacements[source] = selected
    baseline = catalog.implementation_digest()
    assert source in probes, "current successor bytes were omitted from the digest"
    selected.write_bytes(retained + b"\n# synthetic implementation mutation\n")
    assert catalog.implementation_digest() != baseline
    selected.unlink()
    with pytest.raises(FileNotFoundError):
        catalog.implementation_digest()
    assert not set(probes) & RETIRED_MSSN_SOURCES
