--- yaml
title: prompt_l004
file_name: prompt_l004.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 88e90b4931bdcd312b51743967ca07c51029e7efd5afb9db230ed3d41279c6c3
version: 2
---
# Lambda 004: Alternating Current RMS

## Problem Statement

Write a Rust function that converts the peak voltage of an alternating current (AC) signal to its Root Mean Square (RMS) voltage. 
Alternatively, if `convert_rms_to_peak` is true, it converts RMS voltage back to peak voltage.

The RMS voltage is mathematically defined as `V_rms = V_peak / sqrt(2)`.

The function signature should be:

```rust
pub fn compute_ac_voltage(voltage: f64, convert_rms_to_peak: bool) -> f64
```

## Constraints
- Input voltage will be a non-negative float.
- You must use `f64::consts::SQRT_2` or standard math library equivalents.
- Ensure type compliance and standard Rust conventions.
