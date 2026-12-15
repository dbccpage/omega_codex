
use std::collections::HashSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct UnmarkedState;

impl UnmarkedState {
    pub const fn information_bits(&self) -> u8 {
        0
    }

    pub const fn has_distinction(&self) -> bool {
        false
    }
}

pub const V: UnmarkedState = UnmarkedState;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Region {
    Unmarked,
    Marked,
    Boundary,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Distinction {
    _private: (), // Ensure can only be created via `cut()`
}

impl Distinction {
    pub const fn information_bits(&self) -> u8 {
        1
    }

    pub fn regions(&self) -> HashSet<Region> {
        [Region::Unmarked, Region::Marked, Region::Boundary]
            .into_iter()
            .collect()
    }
}

pub fn cut(_v: UnmarkedState) -> Distinction {
    Distinction { _private: () }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Morphism {
    pub source: Region,
    pub target: Region,
}

#[derive(Debug, Clone)]
pub struct PrimordialPoset {
    distinction: Distinction,
}

impl PrimordialPoset {
    pub fn new(distinction: Distinction) -> Self {
        Self { distinction }
    }

    pub fn objects(&self) -> HashSet<Region> {
        self.distinction.regions()
    }

    pub fn morphisms(&self) -> HashSet<Morphism> {
        [
            Morphism {
                source: Region::Unmarked,
                target: Region::Unmarked,
            },
            Morphism {
                source: Region::Marked,
                target: Region::Marked,
            },
            Morphism {
                source: Region::Boundary,
                target: Region::Boundary,
            },
            Morphism {
                source: Region::Unmarked,
                target: Region::Boundary,
            },
            Morphism {
                source: Region::Marked,
                target: Region::Boundary,
            },
        ]
        .into_iter()
        .collect()
    }

    pub fn covers(&self, obj: Region) -> HashSet<Region> {
        match obj {
            Region::Boundary => {
                [Region::Unmarked, Region::Marked].into_iter().collect()
            }
            _ => [obj].into_iter().collect(),
        }
    }

    pub fn has_non_trivial_covering(&self) -> bool {
        self.covers(Region::Boundary).len() > 1
    }

    pub fn hom(&self, source: Region, target: Region) -> usize {
        let m = Morphism { source, target };
        if self.morphisms().contains(&m) {
            1
        } else {
            0
        }
    }
}

#[derive(Debug, Clone)]
pub struct H1Witness {
    pub poset: PrimordialPoset,
    pub generator: Cocycle1,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cocycle1 {
    pub crossing_parity: u8, // 0 or 1 (Z_2)
}

impl H1Witness {
    pub fn canonical(poset: PrimordialPoset) -> Self {
        Self {
            poset,
            generator: Cocycle1 { crossing_parity: 1 },
        }
    }

    pub fn verify(&self) -> bool {
        self.generator.crossing_parity != 0 && self.poset.has_non_trivial_covering()
    }
}

pub fn first_cut_pipeline() -> H1Witness {
    let void = V;

    let distinction = cut(void);

    let poset = PrimordialPoset::new(distinction);

    H1Witness::canonical(poset)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_unmarked_state() {
        assert_eq!(V.information_bits(), 0);
        assert!(!V.has_distinction());
    }

    #[test]
    fn test_cut() {
        let c = cut(V);
        assert_eq!(c.information_bits(), 1);
        let regions = c.regions();
        assert_eq!(regions.len(), 3);
        assert!(regions.contains(&Region::Unmarked));
        assert!(regions.contains(&Region::Marked));
        assert!(regions.contains(&Region::Boundary));
    }

    #[test]
    fn test_primordial_poset() {
        let poset = PrimordialPoset::new(cut(V));
        assert_eq!(poset.objects().len(), 3);
        assert_eq!(poset.morphisms().len(), 5);

        assert_eq!(poset.hom(Region::Unmarked, Region::Boundary), 1);
        assert_eq!(poset.hom(Region::Marked, Region::Boundary), 1);
        assert_eq!(poset.hom(Region::Unmarked, Region::Marked), 0);

        assert!(poset.has_non_trivial_covering());
    }

    #[test]
    fn test_h1_witness() {
        let witness = first_cut_pipeline();
        assert!(witness.verify());
    }
}
