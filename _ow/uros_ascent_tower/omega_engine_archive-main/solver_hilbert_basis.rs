/// Two-dimensional integer vector used for Hilbert basis witnesses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IntVec2 {
    pub x: i64,
    pub y: i64,
}

impl IntVec2 {
    pub fn primitive(self) -> Self {
        let g = gcd(self.x.abs(), self.y.abs());
        if g == 0 {
            self
        } else {
            Self {
                x: self.x / g,
                y: self.y / g,
            }
        }
    }
}

/// Computes the Hilbert basis of a pointed two-dimensional rational cone.
///
/// The input rays must span a cone of angle less than `pi` and be given as
/// non-zero integer vectors. This function is exact for the two-dimensional
/// cone case. Higher-dimensional Hilbert bases require a separate algorithm.
pub fn hilbert_basis_2d_cone(rays: &[IntVec2]) -> Result<Vec<IntVec2>, String> {
    if rays.len() < 2 {
        return Err("at least two rays are required".to_string());
    }

    let mut rays: Vec<IntVec2> = rays
        .iter()
        .copied()
        .filter(|v| v.x != 0 || v.y != 0)
        .map(IntVec2::primitive)
        .collect();
    if rays.len() < 2 {
        return Err("at least two non-zero rays are required".to_string());
    }

    rays.sort_by(|a, b| angle_key(*a).total_cmp(&angle_key(*b)));
    rays.dedup();

    let first = rays[0];
    let last = *rays.last().unwrap();
    if det(first, last) <= 0 {
        return Err("rays must define a positively oriented pointed cone".to_string());
    }

    let mut basis = vec![first, last];
    loop {
        let mut changed = false;
        let mut next = Vec::with_capacity(basis.len() * 2);
        for pair in basis.windows(2) {
            let left = pair[0];
            let right = pair[1];
            next.push(left);
            if det(left, right).abs() > 1 {
                next.push(
                    IntVec2 {
                        x: left.x + right.x,
                        y: left.y + right.y,
                    }
                    .primitive(),
                );
                changed = true;
            }
        }
        next.push(*basis.last().unwrap());
        next.sort_by(|a, b| angle_key(*a).total_cmp(&angle_key(*b)));
        next.dedup();
        basis = next;
        if !changed {
            break;
        }
    }

    Ok(basis)
}

fn det(a: IntVec2, b: IntVec2) -> i64 {
    a.x * b.y - a.y * b.x
}

fn angle_key(v: IntVec2) -> f64 {
    (v.y as f64).atan2(v.x as f64)
}

fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.abs()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unimodular_cone_has_two_generators() {
        let basis =
            hilbert_basis_2d_cone(&[IntVec2 { x: 1, y: 0 }, IntVec2 { x: 0, y: 1 }]).unwrap();

        assert_eq!(basis, vec![IntVec2 { x: 1, y: 0 }, IntVec2 { x: 0, y: 1 }]);
    }

    #[test]
    fn non_unimodular_cone_inserts_generator() {
        let basis =
            hilbert_basis_2d_cone(&[IntVec2 { x: 1, y: 0 }, IntVec2 { x: 1, y: 2 }]).unwrap();

        assert!(basis.contains(&IntVec2 { x: 1, y: 1 }));
    }
}
