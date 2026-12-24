--- yaml
title: prompt_l016
file_name: prompt_l016.md
file_location: ~/anomalon_kernel/.canon/batch_01_simple_physics/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 52d1ebec30aa5df5e0da2580ac91709208974be87365246c10d0c95a45787c80
version: 2
---
# Lambda 016: Photon Energy calculation

## Problem Statement

Write a Rust function that computes the energy of a photon given its wavelength in meters. The Planck-Einstein relation is `E = h * c / lambda`.

The function signature should be:

```rust
pub fn photon_energy_from_wavelength(wavelength_m: f64) -> Result<f64, &'static str>
```

## Constraints
- Use Planck's constant `h = 6.62607015e-34` (J s).
- Use the speed of light `c = 299792458.0` (m/s).
- Wavelength must be strictly greater than 0. If it is 0 or negative, return an `Err("Wavelength must be strictly positive.")`.
- The returned energy should be in Joules (J).
