--- yaml
title: prompt_l019
file_name: prompt_l019.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 8df42fba84d372fdfad2dd9b923c00c7c6c6dbd6cde5f68a3c0c7a80f3f313ff
version: 2
---
# Lambda 019: Doppler Effect (Observed Frequency)

## Problem Statement

Write a Rust function that calculates the observed frequency of a wave due to the Doppler effect, given the source frequency, speed of the wave, and the velocities of the observer and source. 

The formula for both moving relative to the medium is:
`f_obs = f_src * (c + v_obs) / (c + v_src)`
where `v_obs` is positive if moving toward the source, and `v_src` is positive if moving away from the observer. Note: signs depend on the exact convention, but follow the mathematical function provided here exactly.

The function signature should be:

```rust
pub fn calculate_observed_frequency(source_frequency: f64, wave_velocity: f64, observer_velocity: f64, source_velocity: f64) -> Result<f64, &'static str>
```

## Constraints
- `source_frequency` must be non-negative.
- `wave_velocity` must be strictly positive.
- If `wave_velocity <= 0.0` or `source_frequency < 0.0`, return an `Err("Invalid physical parameters.")`.
- If `(wave_velocity + source_velocity) == 0.0`, return an `Err("Division by zero (sonic boom singularity).")`.
- Otherwise return `Ok(f_obs)`.
