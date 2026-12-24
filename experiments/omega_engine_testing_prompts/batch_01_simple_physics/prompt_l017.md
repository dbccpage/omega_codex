--- yaml
title: prompt_l017
file_name: prompt_l017.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: fd128d5994e3932b0567181b20707fe2f02f28c74f6dc45496a5837ae64128ef
version: 2
---
# Lambda 017: Hydrostatic Pressure

## Problem Statement

Write a Rust function that computes the hydrostatic pressure exerted by a static fluid at a given depth. The formula is `P = rho * g * h`.

The function signature should be:

```rust
pub fn calculate_hydrostatic_pressure(density: f64, gravity: f64, depth: f64) -> Result<f64, &'static str>
```

## Constraints
- Density must be non-negative.
- Gravity component can be negative (e.g. if oriented opposite to depth, but normally standard `g` is used as magnitude `9.8`).
- Depth must be non-negative (distance below surface).
- If `density < 0.0` or `depth < 0.0`, return an `Err("Inputs cannot be physically negative.")`.
- Otherwise return `Ok(P)`.
