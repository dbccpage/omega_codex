--- yaml
title: prompt_l002
file_name: prompt_l002.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 5e5ea8f066ac4a3ab99fe2d4e56601df19b9c437b20cf36e61820443ede0571f
version: 2
---
# Lambda 002: Kinematic Integral (Velocity to Distance)

## Problem Statement

Write a Rust function that calculates the total distance traveled over a series of time intervals, given the constant velocity during each interval. This represents a discrete Riemann sum (a basic numerical integral).

The function signature should be:

```rust
pub fn calculate_distance(velocities: &[f64], time_intervals: &[f64]) -> f64
```

## Constraints
- The `velocities` and `time_intervals` arrays will have the same length.
- If the arrays are empty, the distance is `0.0`.
- The implementation must only use basic scalar arithmetic and an iterator/loop.
- Return the sum of `v_i * t_i` for all intervals.
