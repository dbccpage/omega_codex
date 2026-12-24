--- yaml
title: prompt_l015
file_name: prompt_l015.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: bd69fb2cc567be9c30212b1daa777b47d418b71b7448af03c695a28cdaf44ab0
version: 2
---
# Lambda 015: Lorentz Factor (Gamma)

## Problem Statement

Write a Rust function that calculates the Lorentz factor `gamma = 1 / sqrt(1 - v^2/c^2)`.

The function signature should be:

```rust
pub fn calculate_lorentz_factor(velocity: f64) -> Result<f64, &'static str>
```

## Constraints
- Use the speed of light `c = 299792458.0` (m/s).
- The absolute velocity `|v|` must be strictly less than `c`.
- If `|v| >= c`, return an `Err("Velocity must be less than the speed of light.")`.
- Otherwise return `Ok(gamma)`.
