use crate::obstruction_engine::types::operator_signature::OperatorSignature;

pub fn operator_distance(left: &OperatorSignature, right: &OperatorSignature) -> f64 {
    let profile_dim = left.phi_profile().len().max(right.phi_profile().len());
    let phi_dist: f64 = (0..profile_dim)
        .map(|index| {
            let left_value = left.phi_profile().get(index).copied().unwrap_or(0.0);
            let right_value = right.phi_profile().get(index).copied().unwrap_or(0.0);
            (left_value - right_value).abs()
        })
        .sum();

    let feature_dist = (left.feature_flags() ^ right.feature_flags()).count_ones() as f64;
    let phi_norm = if profile_dim == 0 {
        0.0
    } else {
        phi_dist / profile_dim as f64
    };
    let feature_norm = feature_dist / 5.0;

    0.7 * phi_norm + 0.3 * feature_norm
}
