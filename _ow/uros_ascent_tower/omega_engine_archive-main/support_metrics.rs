use super::action_metrics::ProjectionMetricError;

pub fn compute_churn(
    prev_support: &[bool],
    curr_support: &[bool],
) -> Result<f64, ProjectionMetricError> {
    if prev_support.len() != curr_support.len() {
        return Err(ProjectionMetricError::SupportLengthMismatch {
            prev_len: prev_support.len(),
            curr_len: curr_support.len(),
        });
    }
    if prev_support.is_empty() {
        return Ok(0.0);
    }

    let mut diff = 0usize;
    let mut union = 0usize;
    for idx in 0..prev_support.len() {
        let prev = prev_support[idx];
        let curr = curr_support[idx];
        if prev || curr {
            union += 1;
            if prev != curr {
                diff += 1;
            }
        }
    }

    if union == 0 {
        Ok(0.0)
    } else {
        Ok(diff as f64 / union as f64)
    }
}
