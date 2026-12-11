---
pattern_id: AP_PY_022
name: unwired_application_port_fallback_crash
category: anti_pattern
operad_type: AntiMorphism
operad_source_colours: ["Code"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: HP_PY_022_clean_arch_host_port_wiring
language: python
authority_effect: None
---

# Anti-Pattern: Unwired Application Port Fallback Crash (`AP_PY_022`)

## Description

Removing fallback dispatcher references or setting required runtime ports to `None` in application query handlers without updating CLI/framework composition roots induces unexpected `RuntimeError` crashes across downstream commands and consumers when called without explicit constructor arguments. Concurrently, replacing imported adapter class symbols with wrapper functions or private closures destroys existing monkeypatch test seams.

## Detection Signature

- AST Pattern: Application handler constructors that initialize runtime ports to `None` and immediately throw `RuntimeError` without checking registered fallback hooks or default adapters.
- Composition roots instantiating application handlers with empty constructors (`Handler()`) when dependency injection is required.
- Replacing module-level imported adapter classes (`from ... import RustSymbolGameHost`) with wrapper functions, breaking tests using `monkeypatch.setattr(owner.RustSymbolGameHost, "invoke_runtime", ...)`.

## Hazard & Failure Mode

- Downstream tool CLIs fail with unhandled `RuntimeError` or `GRAPH_VALIDATOR_UNAVAILABLE`.
- Breaks existing integration tests and client workflows that instantiate handlers without manually constructing foreign adapters.
- Throws `AttributeError: <function ...> has no attribute 'invoke_runtime'` in unit tests relying on established monkeypatch seams.
- Violates `RULE_CLEAN_ARCH_APPLICATION_PORT_WIRING_AND_SEAM_PARITY_001`.

## Dual Healthy Pattern

See [HP_PY_022_clean_arch_host_port_wiring](../../helpful/python/HP_PY_022_clean_arch_host_port_wiring.md).

