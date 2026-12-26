--- yaml
title: prompt_l009
file_name: prompt_l009.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 3dbf576e3465d1fda32b20d049bb7ea30961eb05ca03ae38f4889ffb0af12d10
version: 2
---
# Lambda 009: Calculate Momentum Vector

## Problem Statement

Write a Rust function that computes the 3D momentum vector of an object given its mass (scalar) and 3D velocity vector. The formula is `p = m * v`.

The function signature should be:

```rust
pub fn calculate_momentum(mass: f64, velocity_vector: [f64; 3]) -> [f64; 3]
```

## Constraints
- Avoid external crates.
- Ensure proper array mapping or looping.
