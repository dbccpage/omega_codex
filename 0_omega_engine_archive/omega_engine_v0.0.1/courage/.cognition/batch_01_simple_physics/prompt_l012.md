--- yaml
title: prompt_l012
file_name: prompt_l012.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 7e9afae569d60ca5acd0cee37328365e7759cc54d44953c09295fabea9f8c93d
version: 2
---
# Lambda 012: Coulomb's Law (Electrostatic Force Magnitude)

## Problem Statement

Write a Rust function that computes the magnitude of the electrostatic force between two point charges separated by a distance `r` using Coulomb's law: `F = k * |q1 * q2| / r^2`.

The function signature should be:

```rust
pub fn calculate_coulomb_force(charge1: f64, charge2: f64, distance: f64) -> Result<f64, &'static str>
```

## Constraints
- Use Coulomb's constant `k = 8.9875517923e9`.
- The method must return the absolute magnitude (it is repulsive if charges are alike and attractive if opposite, but here we just return the magnitude of the force).
- If `distance` is `0.0`, return an `Err("Distance cannot be zero.")`.
- Otherwise return `Ok(F)`.
