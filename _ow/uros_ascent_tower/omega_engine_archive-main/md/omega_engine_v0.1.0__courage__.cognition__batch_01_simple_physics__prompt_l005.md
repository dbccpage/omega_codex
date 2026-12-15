--- yaml
title: prompt_l005
file_name: prompt_l005.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 6c4937092edc7a3baf7d9e74e876ddfd7ae2dc3c8b4cd1599e725a2f43312bc6
version: 2
---
# Lambda 005: Kinematic Derivative (Position to Velocity)

## Problem Statement

Write a Rust function that calculates the discrete derivative of a particle's position with respect to time to find its average velocity over a given interval.

The function signature should be:

```rust
pub fn calculate_average_velocity(initial_position: f64, final_position: f64, time_interval: f64) -> Result<f64, &'static str>
```

## Constraints
- If `time_interval` is exactly `0.0`, the function must return an `Err("Time interval cannot be zero.")`.
- Otherwise, it returns `Ok(v)` where `v = (final_position - initial_position) / time_interval`.
- The outputs must be exact with respect to standard IEEE 754 64-bit floating-point math.
