--- yaml
title: prompt_l013
file_name: prompt_l013.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: e507c32f8b0aec2fcb86beb72af05f8f4af77da7d3a7c0d06e402f2934774e52
version: 2
---
# Lambda 013: Snell's Law (Refraction Angle)

## Problem Statement

Write a Rust function that calculates the angle of refraction `theta_2` using Snell's Law: `n1 * sin(theta_1) = n2 * sin(theta_2)`. The input angles are in radians.

The function signature should be:

```rust
pub fn calculate_refraction_angle(n1: f64, theta1_rad: f64, n2: f64) -> Result<f64, &'static str>
```

## Constraints
- The indices of refraction `n1` and `n2` must be strictly greater than 0.
- If total internal reflection occurs, return an `Err("Total internal reflection.")`.
- Otherwise return `Ok(theta_2)` in radians, using the principal value.
