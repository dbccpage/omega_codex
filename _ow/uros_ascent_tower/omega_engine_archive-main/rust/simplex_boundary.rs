use crate::obstruction_engine::types::PresheafSimplex;

pub fn boundary<F: Clone>(simplex: &PresheafSimplex<F>) -> Vec<PresheafSimplex<F>> {
    match simplex {
        PresheafSimplex::Zero(_) => vec![],
        PresheafSimplex::One(a, b, _) => vec![
            PresheafSimplex::Zero(b.clone()),
            PresheafSimplex::Zero(a.clone()),
        ],
        PresheafSimplex::Two(a, b, c, _) => vec![
            PresheafSimplex::One(b.clone(), c.clone(), 0.0),
            PresheafSimplex::One(a.clone(), c.clone(), 0.0),
            PresheafSimplex::One(a.clone(), b.clone(), 0.0),
        ],
        PresheafSimplex::Three(a, b, c, d, _) => vec![
            PresheafSimplex::Two(b.clone(), c.clone(), d.clone(), 0.0),
            PresheafSimplex::Two(a.clone(), c.clone(), d.clone(), 0.0),
            PresheafSimplex::Two(a.clone(), b.clone(), d.clone(), 0.0),
            PresheafSimplex::Two(a.clone(), b.clone(), c.clone(), 0.0),
        ],
    }
}
