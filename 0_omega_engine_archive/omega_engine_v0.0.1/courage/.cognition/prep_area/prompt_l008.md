--- yaml
title: prompt_l008
file_name: prompt_l008.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 7589089335885cc8febfad7cb928257c27114ec9f7ee77cdb0aab1812ce60b49
version: 2
---
# Lambda 008: 3D Cross Product Magnitude

## Problem Statement

Write a Rust function that calculates the scalar magnitude of the cross product of two 3D vectors. This corresponds to the area of the parallelogram formed by the two vectors.

The function signature should be:

```rust
pub fn cross_magnitude(v1: [f64; 3], v2: [f64; 3]) -> f64
```

## Constraints
- Do not use any external crates or heap allocation (no `Vec`).
- Calculate the cross product components directly, then return the magnitude.
- The magnitude is calculated as `sqrt(x^2 + y^2 + z^2)`.
