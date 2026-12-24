--- yaml
title: prompt_l011
file_name: prompt_l011.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 83f389866535079131912b799708160f6169fdcf93b124b25514602bb000d748
version: 2
---
# Lambda 011: Ideal Gas Law Pressure

## Problem Statement

Write a Rust function that calculates the pressure of an ideal gas using the Ideal Gas Law: `PV = nRT`. The function should return the pressure `P` given the number of moles `n`, temperature `T` (in Kelvin), and volume `V`.

The function signature should be:

```rust
pub fn calculate_ideal_pressure(moles: f64, temperature_k: f64, volume: f64) -> Result<f64, &'static str>
```

## Constraints
- Use the ideal gas constant `R = 8.31446261815324`.
- If `volume` is exactly `0.0`, return an `Err("Volume cannot be zero.")`.
- If `temperature_k` is negative, return an `Err("Temperature cannot be below absolute zero.")`.
- Otherwise, return `Ok(P)`.
