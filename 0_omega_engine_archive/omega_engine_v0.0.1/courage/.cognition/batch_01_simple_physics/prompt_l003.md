--- yaml
title: prompt_l003
file_name: prompt_l003.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 7915582f7236505ebff93932c2fdd2140f7cca95dca41207caa557c0d06fccb0
version: 2
---
# Lambda 003: Kinetic Energy Comparator

## Problem Statement

Write a Rust function that compares the kinetic energy of two objects. It takes the mass and velocity of both objects and returns `true` if Object 1 has strictly more kinetic energy than Object 2, and `false` otherwise.

The formula for kinetic energy is `KE = 0.5 * m * v^2`.

The function signature should be:

```rust
pub fn has_greater_kinetic_energy(m1: f64, v1: f64, m2: f64, v2: f64) -> bool
```

## Constraints
- `m1` and `m2` are strictly positive masses (in kg).
- `v1` and `v2` are velocities (in m/s). They can be negative.
- The function must perform exactly mathematically defined comparisons based on `0.5 * m * v^2`.
- Avoid unnecessary external crates; only `std` is allowed.
