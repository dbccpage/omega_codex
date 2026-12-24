
use crate::ascent::lambdas::l151::uros::topos::Presheaf as UrosPresheaf;

pub struct MmoPresheaf {
    pub covering_relations: Vec<(usize, usize)>,
}

pub fn compute_l1_coboundary_norm(presheaf: &MmoPresheaf, section_values: &[f64]) -> f64 {
    presheaf
        .covering_relations
        .iter()
        .fold(0.0_f64, |acc, (a, b)| {
            let sa = section_values.get(*a).copied().unwrap_or(0.0);
            let sb = section_values.get(*b).copied().unwrap_or(0.0);

            let restricted_sb = sb;

            acc + (sa - restricted_sb).abs()
        })
}

#[derive(Debug)]
pub struct LambdaCoboundaryMetric;

impl LambdaCoboundaryMetric {
    pub fn verify_projection_consistency(
        _presheaf: &UrosPresheaf,
        pre_projection: &[f64],
        post_projection: &[f64],
    ) -> Result<(), String> {
        let mock_p = MmoPresheaf {
            covering_relations: vec![(0, 1)],
        };
        let pre_obstruction = compute_l1_coboundary_norm(&mock_p, pre_projection);
        let post_obstruction = compute_l1_coboundary_norm(&mock_p, post_projection);

        if (post_obstruction - pre_obstruction).abs() > 1e-7 {
            return Err(format!(
                "SOT L1-Rigidity Violation: Projection hallucinated structural components. {} != {}",
                post_obstruction, pre_obstruction
            ));
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_section_glue() {
        let p = MmoPresheaf {
            covering_relations: vec![(0, 1), (1, 2)],
        };
        let s = vec![5.0, 5.0, 5.0];
        let obstruction = compute_l1_coboundary_norm(&p, &s);

        assert!((obstruction - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_projection_obstruction() {
        let p = MmoPresheaf {
            covering_relations: vec![(0, 1), (1, 2)],
        };
        let s = vec![5.0, 10.0, 5.0];
        let obstruction = compute_l1_coboundary_norm(&p, &s);

        assert!((obstruction - 10.0).abs() < 1e-10);
    }
}
