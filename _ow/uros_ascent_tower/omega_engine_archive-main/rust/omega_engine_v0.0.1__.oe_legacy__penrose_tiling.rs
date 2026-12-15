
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
