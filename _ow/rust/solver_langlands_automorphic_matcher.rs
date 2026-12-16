use nalgebra::{DMatrix, DVector};
use num_complex::Complex64;
use serde::{Deserialize, Serialize};

/// Finite syntactic orbit represented by permutations of a feature vector.
///
/// Despite the name and mathematical inspiration, this is not related to the Langlands program
/// beyond metaphorical use of "automorphic", "Hecke-like", and "spectral". This is a finite,
/// discrete system for syntactic pattern matching using group action orbits and linear operators.
/// It performs no thresholding and selects no winning template.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SyntacticOrbit {
    /// If no permutations are provided, the orbit average is the feature vector itself.
    pub permutations: Vec<Vec<usize>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HeckeLikeOperator {
    pub name: String,
    pub matrix: DMatrix<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SpectralTemplate {
    pub name: String,
    pub spectrum: DVector<Complex64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AutomorphicMatchingWitness {
    pub orbit_average: DVector<f64>,
    pub operator_spectra: Vec<(String, DVector<Complex64>)>,
    pub template_residuals: Vec<(String, f64)>,
}

pub fn langlands_automorphic_matcher(
    features: &DVector<f64>,
    orbit: &SyntacticOrbit,
    operators: &[HeckeLikeOperator],
    templates: &[SpectralTemplate],
) -> Result<AutomorphicMatchingWitness, String> {
    let orbit_average = syntactic_orbit_average(features, orbit)?;

    let mut operator_spectra = Vec::with_capacity(operators.len());
    for operator in operators {
        if operator.matrix.nrows() != features.len() || operator.matrix.ncols() != features.len() {
            return Err(format!(
                "operator '{}' has incompatible dimensions",
                operator.name
            ));
        }
        let image = &operator.matrix * &orbit_average;
        operator_spectra.push((operator.name.clone(), embed_real_vector(&image)));
    }

    let concatenated = concatenate_spectra(&operator_spectra);
    let template_residuals = templates
        .iter()
        .map(|template| {
            if template.spectrum.len() != concatenated.len() {
                return Err(format!(
                    "template '{}' has incompatible dimension",
                    template.name
                ));
            }
            Ok((
                template.name.clone(),
                complex_l2_distance(&concatenated, &template.spectrum),
            ))
        })
        .collect::<Result<Vec<_>, String>>()?;

    Ok(AutomorphicMatchingWitness {
        orbit_average,
        operator_spectra,
        template_residuals,
    })
}

pub fn syntactic_orbit_average(
    features: &DVector<f64>,
    orbit: &SyntacticOrbit,
) -> Result<DVector<f64>, String> {
    if orbit.permutations.is_empty() {
        return Ok(features.clone());
    }

    let dim = features.len();
    let mut sum = DVector::zeros(dim);

    for permutation in &orbit.permutations {
        if permutation.len() != dim {
            return Err("permutation length must match feature dimension".to_string());
        }

        let mut seen = vec![false; dim];
        let mut permuted = DVector::zeros(dim);

        for (target, &source) in permutation.iter().enumerate() {
            if source >= dim {
                return Err(format!("permutation index {} out of bounds", source));
            }
            if seen[source] {
                return Err(format!("permutation has duplicate index {}", source));
            }
            seen[source] = true;
            permuted[target] = features[source];
        }

        // Ensure surjective: all indices were used
        if seen.iter().any(|&v| !v) {
            return Err("permutation must be a bijection (missing indices)".to_string());
        }

        sum += permuted;
    }

    Ok(sum / orbit.permutations.len() as f64)
}

fn embed_real_vector(values: &DVector<f64>) -> DVector<Complex64> {
    DVector::from_iterator(values.len(), values.iter().map(|x| Complex64::new(*x, 0.0)))
}

fn concatenate_spectra(spectra: &[(String, DVector<Complex64>)]) -> DVector<Complex64> {
    let total_len = spectra.iter().map(|(_, v)| v.len()).sum();
    let mut data = Vec::with_capacity(total_len);
    for (_, v) in spectra {
        data.extend_from_slice(v.as_slice());
    }
    DVector::from_vec(data)
}

fn complex_l2_distance(left: &DVector<Complex64>, right: &DVector<Complex64>) -> f64 {
    left.iter()
        .zip(right.iter())
        .map(|(a, b)| (*a - *b).norm_sqr())
        .sum::<f64>()
        .sqrt()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn computes_residuals_without_selecting_template() {
        let features = DVector::from_vec(vec![1.0, 3.0]);
        let orbit = SyntacticOrbit {
            permutations: vec![vec![0, 1], vec![1, 0]],
        };
        let operators = vec![HeckeLikeOperator {
            name: "id".into(),
            matrix: DMatrix::identity(2, 2),
        }];
        let templates = vec![SpectralTemplate {
            name: "avg".into(),
            spectrum: DVector::from_vec(vec![Complex64::new(2.0, 0.0), Complex64::new(2.0, 0.0)]),
        }];

        let witness =
            langlands_automorphic_matcher(&features, &orbit, &operators, &templates).unwrap();

        assert_eq!(witness.template_residuals[0].1, 0.0);
    }

    #[test]
    fn rejects_invalid_permutations() {
        let features = DVector::from_vec(vec![1.0, 2.0]);
        let orbit = SyntacticOrbit {
            permutations: vec![vec![0, 0]], // duplicate
        };
        assert!(syntactic_orbit_average(&features, &orbit).is_err());
    }

    #[test]
    fn handles_empty_orbit() {
        let features = DVector::from_vec(vec![42.0, 43.0]);
        let orbit = SyntacticOrbit {
            permutations: vec![],
        };
        let avg = syntactic_orbit_average(&features, &orbit).unwrap();
        assert_eq!(avg, features);
    }
}

#[cfg(test)]
mod serialization_tests {
    use super::*;
    use serde_test::{assert_tokens, Token};

    #[test]
    fn test_syntactic_orbit_serialization() {
        let orbit = SyntacticOrbit {
            permutations: vec![vec![0, 1], vec![1, 0]],
        };

        assert_tokens(
            &orbit,
            &[
                Token::Struct {
                    name: "SyntacticOrbit",
                    len: 1,
                },
                Token::Str("permutations"),
                Token::Seq { len: Some(2) },
                Token::Seq { len: Some(2) },
                Token::U64(0),
                Token::U64(1),
                Token::SeqEnd,
                Token::Seq { len: Some(2) },
                Token::U64(1),
                Token::U64(0),
                Token::SeqEnd,
                Token::SeqEnd,
                Token::StructEnd,
            ],
        );
    }

    #[test]
    fn roundtrip_json() {
        let features = DVector::from_vec(vec![1.0, 3.0]);
        let orbit = SyntacticOrbit {
            permutations: vec![vec![0, 1], vec![1, 0]],
        };
        let operators = vec![HeckeLikeOperator {
            name: "id".into(),
            matrix: DMatrix::identity(2, 2),
        }];
        let templates = vec![SpectralTemplate {
            name: "avg".into(),
            spectrum: DVector::from_vec(vec![Complex64::new(2.0, 0.0), Complex64::new(2.0, 0.0)]),
        }];

        let witness =
            langlands_automorphic_matcher(&features, &orbit, &operators, &templates).unwrap();

        // Serialize to JSON
        let json = serde_json::to_string(&witness).unwrap();

        // Deserialize back
        let witness2: AutomorphicMatchingWitness = serde_json::from_str(&json).unwrap();

        // Compare
        assert_eq!(witness.orbit_average, witness2.orbit_average);
        assert_eq!(
            witness.operator_spectra.len(),
            witness2.operator_spectra.len()
        );
        assert_eq!(witness.template_residuals, witness2.template_residuals);
    }

    #[test]
    fn roundtrip_bincode() {
        let orbit = SyntacticOrbit {
            permutations: vec![vec![0, 1], vec![1, 0]],
        };

        let encoded = bincode::serialize(&orbit).unwrap();
        let decoded: SyntacticOrbit = bincode::deserialize(&encoded).unwrap();
        assert_eq!(decoded.permutations, orbit.permutations);
    }
}
