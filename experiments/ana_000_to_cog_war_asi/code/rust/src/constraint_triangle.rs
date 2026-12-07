#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TriangleCheck {
    /// Whether each pair of consecutive edges can be satisfied together.
    pub pairs_satisfiable: [bool; 3],
    /// Whether each endpoint of an edge can take both Boolean values.
    pub singleton_projections_full: [[bool; 2]; 3],
    pub global_satisfiable: bool,
}

/// Check a Boolean triangle with edges ab, bc, ca.
/// A true edge flag requires inequality. A false flag requires equality.
pub fn check_triangle(unequal: [bool; 3]) -> TriangleCheck {
    let mut pairs_satisfiable = [false; 3];
    let mut seen = [[[false; 2]; 2]; 3];
    let mut global_satisfiable = false;
    for value in 0..8 {
        let bits = [value & 1, (value >> 1) & 1, (value >> 2) & 1];
        let holds: [bool; 3] =
            std::array::from_fn(|edge| (bits[edge] != bits[(edge + 1) % 3]) == unequal[edge]);
        for edge in 0..3 {
            let next = (edge + 1) % 3;
            pairs_satisfiable[edge] |= holds[edge] && holds[next];
            if holds[edge] {
                seen[edge][0][bits[edge]] = true;
                seen[edge][1][bits[next]] = true;
            }
        }
        global_satisfiable |= holds.iter().all(|&holds| holds);
    }
    TriangleCheck {
        pairs_satisfiable,
        singleton_projections_full: seen.map(|endpoints| endpoints.map(|[zero, one]| zero && one)),
        global_satisfiable,
    }
}
