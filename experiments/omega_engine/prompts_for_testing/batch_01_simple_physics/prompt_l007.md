--- yaml
title: prompt_l007
file_name: prompt_l007.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 995efc8224901051db5c39cf5666209f8dd2317e781c6b0c754e6b65923dd18f
version: 2
---
# Lambda 007: 3D Vector Dot Product

## Problem Statement

Write a Rust function that calculates the scalar dot product of two 3D vectors represented as arrays of three contiguous `f64` values.

The function signature should be:

```rust
pub fn dot_product_3d(v1: [f64; 3], v2: [f64; 3]) -> f64
```

## Constraints
- Do not use any external crates or heap allocation (no `Vec`).
- Calculate using direct multiplication and summation of index components.
