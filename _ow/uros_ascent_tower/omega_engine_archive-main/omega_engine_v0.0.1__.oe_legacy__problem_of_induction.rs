
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DataPoint {
    pub x: i64,
    pub y: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UniversalLaw {
    pub name: String,
    pub coefficients: Vec<i64>,
}

impl UniversalLaw {
    pub fn evaluate(&self, x: i64) -> i64 {
        self.coefficients
            .iter()
            .enumerate()
            .map(|(i, &a)| a * x.pow(i as u32))
            .sum()
    }

    pub fn is_compatible(&self, point: &DataPoint) -> bool {
        self.evaluate(point.x) == point.y
    }

    pub fn fits_data(&self, data: &[DataPoint]) -> bool {
        data.iter().all(|p| self.is_compatible(p))
    }
}

#[derive(Debug, Clone)]
pub struct ObservationSet {
    pub data: Vec<DataPoint>,
}

#[derive(Debug, Clone)]
pub struct InductionVerdict {
    pub compatible_laws_found: usize,
    pub extension_is_unique: bool,
    pub underdetermination_gap: f64,
    pub h1_obstruction: f64,
}

pub fn demonstrate_underdetermination(
    observations: &ObservationSet,
    candidate_laws: &[UniversalLaw],
) -> InductionVerdict {
    let compatible: Vec<&UniversalLaw> = candidate_laws
        .iter()
        .filter(|law| law.fits_data(&observations.data))
        .collect();

    let n = compatible.len();

    InductionVerdict {
        compatible_laws_found: n,
        extension_is_unique: n == 1, // This will effectively never be 1 for real data
        underdetermination_gap: match n > 1 {
            true => f64::INFINITY,
            false => 0.0,
        },
        h1_obstruction: match n > 1 {
            true => 1.0,
            false => 0.0,
        },
    }
}

pub fn generate_divergent_extensions(
    observations: &ObservationSet,
    perturbation_range: i64,
) -> Vec<UniversalLaw> {
    let base_law = lagrange_interpolation(&observations.data);

    (0..=perturbation_range)
        .map(|c| {
            let mut law = base_law.clone();
            law.name = format!("law_perturbation_{}", c);
            law.coefficients.push(c);
            law
        })
        .collect()
}

fn lagrange_interpolation(data: &[DataPoint]) -> UniversalLaw {
    UniversalLaw {
        name: "interpolation_base".into(),
        coefficients: match data.len() {
            0 => vec![0],
            _ => {
                vec![data[0].y]
            }
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_underdetermination_multiple_laws() {
        let obs = ObservationSet {
            data: vec![DataPoint { x: 0, y: 0 }, DataPoint { x: 1, y: 1 }],
        };
        let laws = vec![
            UniversalLaw {
                name: "linear".into(),
                coefficients: vec![0, 1],
            }, // y = x
            UniversalLaw {
                name: "quadratic".into(),
                coefficients: vec![0, 0, 1],
            }, // y = x²
        ];
        let v = demonstrate_underdetermination(&obs, &laws);
        assert!(
            v.compatible_laws_found >= 2,
            "Multiple laws fit the same finite data"
        );
        assert!(
            !v.extension_is_unique,
            "Hume: finite data never uniquely determines a global section"
        );
        assert!(v.h1_obstruction > 0.0, "H¹ > 0: underdetermination gap");
    }

    #[test]
    fn test_divergent_predictions() {
        let obs = ObservationSet {
            data: vec![DataPoint { x: 0, y: 0 }, DataPoint { x: 1, y: 1 }],
        };
        let law_linear = UniversalLaw {
            name: "linear".into(),
            coefficients: vec![0, 1],
        };
        let law_quad = UniversalLaw {
            name: "quadratic".into(),
            coefficients: vec![0, 0, 1],
        };

        assert!(law_linear.fits_data(&obs.data));
        assert!(law_quad.fits_data(&obs.data));

        assert_ne!(
            law_linear.evaluate(2),
            law_quad.evaluate(2),
            "Compatible laws diverge at unobserved points: underdetermination"
        );
    }

    #[test]
    fn test_perturbation_generates_multiple() {
        let obs = ObservationSet {
            data: vec![DataPoint { x: 0, y: 0 }],
        };
        let extensions = generate_divergent_extensions(&obs, 5);
        assert!(
            extensions.len() > 1,
            "Multiple extensions generated from finite data"
        );
    }
}
