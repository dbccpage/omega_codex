// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l281__penrose_tiling.rs bytes=4820 sha256=314950cfd6f18a37eaa0f050d615ffbdd245e50aa1cd989c9651c05ccfebc248
//! # L281 — Penrose Tiling
//!
//! Aperiodic tilings: a set of tiles that tile the plane but only
//! non-periodically. Discovered by Penrose (1974).
//!
//! Two rhombus types with matching rules:
//! - Thin rhombus: angles 36°, 144°
//! - Fat rhombus: angles 72°, 108°
//! - Ratio of fat to thin → golden ratio φ = (1+√5)/2
//!
//! ## Tower bridges
//! ```text
//! down → L251 (ordinals: transfinite hierarchy of tiling levels)
//! up   → L282 (twistors: Penrose's physics-geometry bridge)
//! ```

use serde::{Deserialize, Serialize};

/// The golden ratio φ = (1 + √5) / 2.
pub const PHI: f64 = 1.618033988749895;

/// Penrose tile types.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub enum PenroseTile {
    ThinRhombus, // 36°/144°
    FatRhombus,  // 72°/108°
}

/// A tile placement: (type, center, rotation).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TilePlacement {
    pub tile: PenroseTile,
    pub center: (f64, f64),
    pub rotation: f64,
}

/// A Penrose tiling (finite patch).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PenrosePatch {
    pub tiles: Vec<TilePlacement>,
    pub generation: usize,
}

impl PenrosePatch {
    /// Create a seed: a single fat rhombus.
    pub fn seed() -> Self {
        Self {
            tiles: vec![TilePlacement {
                tile: PenroseTile::FatRhombus,
                center: (0.0, 0.0),
                rotation: 0.0,
            }],
            generation: 0,
        }
    }

    /// Inflate (substitute) the tiling.
    ///
    /// Each fat rhombus → 2 fat + 1 thin
    /// Each thin rhombus → 1 fat + 1 thin
    pub fn inflate(&self) -> Self {
        let mut new_tiles = Vec::new();
        for t in &self.tiles {
            match t.tile {
                PenroseTile::FatRhombus => {
                    // Replace with 2 fat + 1 thin (simplified)
                    let scale = PHI;
                    new_tiles.push(TilePlacement {
                        tile: PenroseTile::FatRhombus,
                        center: (t.center.0 + 0.5 / scale, t.center.1 + 0.3 / scale),
                        rotation: t.rotation + 36.0,
                    });
                    new_tiles.push(TilePlacement {
                        tile: PenroseTile::FatRhombus,
                        center: (t.center.0 - 0.5 / scale, t.center.1 - 0.3 / scale),
                        rotation: t.rotation - 36.0,
                    });
                    new_tiles.push(TilePlacement {
                        tile: PenroseTile::ThinRhombus,
                        center: (t.center.0, t.center.1 + 0.5 / scale),
                        rotation: t.rotation,
                    });
                }
                PenroseTile::ThinRhombus => {
                    // Replace with 1 fat + 1 thin
                    new_tiles.push(TilePlacement {
                        tile: PenroseTile::FatRhombus,
                        center: (t.center.0, t.center.1),
                        rotation: t.rotation + 72.0,
                    });
                    new_tiles.push(TilePlacement {
                        tile: PenroseTile::ThinRhombus,
                        center: (t.center.0 + 0.3, t.center.1),
                        rotation: t.rotation - 72.0,
                    });
                }
            }
        }
        PenrosePatch {
            tiles: new_tiles,
            generation: self.generation + 1,
        }
    }

    /// Count tiles by type.
    pub fn counts(&self) -> (usize, usize) {
        let fat = self
            .tiles
            .iter()
            .filter(|t| t.tile == PenroseTile::FatRhombus)
            .count();
        let thin = self
            .tiles
            .iter()
            .filter(|t| t.tile == PenroseTile::ThinRhombus)
            .count();
        (fat, thin)
    }

    /// The ratio fat/thin → φ as generation → ∞.
    pub fn golden_ratio_estimate(&self) -> f64 {
        let (fat, thin) = self.counts();
        if thin == 0 {
            return f64::INFINITY;
        }
        fat as f64 / thin as f64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_inflate_grows() {
        let seed = PenrosePatch::seed();
        let gen1 = seed.inflate();
        assert!(gen1.tiles.len() > seed.tiles.len());
    }

    #[test]
    fn test_golden_ratio_convergence() {
        let mut patch = PenrosePatch::seed();
        for _ in 0..5 {
            patch = patch.inflate();
        }
        let ratio = patch.golden_ratio_estimate();
        // Should be approaching φ ≈ 1.618
        assert!((ratio - PHI).abs() < 0.5);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l281__penrose_tiling.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__penrose_tiling.rs bytes=3695 sha256=0469ce9a2c7abd1f53d04e30dd08e0404960adfcb728d9057d2a08e90b53f30f

use serde::{Deserialize, Serialize};

pub const PHI: f64 = 1.618033988749895;

#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub enum PenroseTile {
    ThinRhombus, // 36°/144°
    FatRhombus,  // 72°/108°
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TilePlacement {
    pub tile: PenroseTile,
    pub center: (f64, f64),
    pub rotation: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PenrosePatch {
    pub tiles: Vec<TilePlacement>,
    pub generation: usize,
}

impl PenrosePatch {
    pub fn seed() -> Self {
        Self {
            tiles: vec![TilePlacement {
                tile: PenroseTile::FatRhombus,
                center: (0.0, 0.0),
                rotation: 0.0,
            }],
            generation: 0,
        }
    }

    pub fn inflate(&self) -> Self {
        let mut new_tiles = Vec::new();
        for t in &self.tiles {
            match t.tile {
                PenroseTile::FatRhombus => {
                    let scale = PHI;
                    new_tiles.push(TilePlacement {
                        tile: PenroseTile::FatRhombus,
                        center: (t.center.0 + 0.5 / scale, t.center.1 + 0.3 / scale),
                        rotation: t.rotation + 36.0,
                    });
                    new_tiles.push(TilePlacement {
                        tile: PenroseTile::FatRhombus,
                        center: (t.center.0 - 0.5 / scale, t.center.1 - 0.3 / scale),
                        rotation: t.rotation - 36.0,
                    });
                    new_tiles.push(TilePlacement {
                        tile: PenroseTile::ThinRhombus,
                        center: (t.center.0, t.center.1 + 0.5 / scale),
                        rotation: t.rotation,
                    });
                }
                PenroseTile::ThinRhombus => {
                    new_tiles.push(TilePlacement {
                        tile: PenroseTile::FatRhombus,
                        center: (t.center.0, t.center.1),
                        rotation: t.rotation + 72.0,
                    });
                    new_tiles.push(TilePlacement {
                        tile: PenroseTile::ThinRhombus,
                        center: (t.center.0 + 0.3, t.center.1),
                        rotation: t.rotation - 72.0,
                    });
                }
            }
        }
        PenrosePatch {
            tiles: new_tiles,
            generation: self.generation + 1,
        }
    }

    pub fn counts(&self) -> (usize, usize) {
        let fat = self
            .tiles
            .iter()
            .filter(|t| t.tile == PenroseTile::FatRhombus)
            .count();
        let thin = self
            .tiles
            .iter()
            .filter(|t| t.tile == PenroseTile::ThinRhombus)
            .count();
        (fat, thin)
    }

    pub fn golden_ratio_estimate(&self) -> f64 {
        let (fat, thin) = self.counts();
        if thin == 0 {
            return f64::INFINITY;
        }
        fat as f64 / thin as f64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_inflate_grows() {
        let seed = PenrosePatch::seed();
        let gen1 = seed.inflate();
        assert!(gen1.tiles.len() > seed.tiles.len());
    }

    #[test]
    fn test_golden_ratio_convergence() {
        let mut patch = PenrosePatch::seed();
        for _ in 0..5 {
            patch = patch.inflate();
        }
        let ratio = patch.golden_ratio_estimate();
        assert!((ratio - PHI).abs() < 0.5);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__penrose_tiling.rs
