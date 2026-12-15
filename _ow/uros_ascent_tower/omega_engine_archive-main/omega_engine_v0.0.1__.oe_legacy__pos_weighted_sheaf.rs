

#[derive(Debug, Clone, PartialEq)]
pub struct Validator {
    pub id: usize,
    pub stake: u64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Attestation {
    pub validator_id: usize,
    pub stake: u64,
    pub block_hash: u64,
}

#[derive(Debug, Clone)]
pub struct PosVerdict {
    pub is_finalized: bool,
    pub stake_fraction: f64,
    pub total_stake: u64,
    pub attesting_stake: u64,
    pub h1_obstruction: f64,
}

pub fn check_finality(
    attestations: &[Attestation],
    target_block: u64,
    validators: &[Validator],
) -> PosVerdict {
    let total_stake: u64 = validators.iter().map(|v| v.stake).sum();

    let attesting_stake: u64 = attestations
        .iter()
        .filter(|a| a.block_hash == target_block)
        .map(|a| a.stake)
        .sum();

    let fraction = match total_stake {
        0 => 0.0,
        ts => attesting_stake as f64 / ts as f64,
    };

    let threshold = 2.0 / 3.0;
    let is_finalized = fraction >= threshold;

    PosVerdict {
        is_finalized,
        stake_fraction: fraction,
        total_stake,
        attesting_stake,
        h1_obstruction: match is_finalized {
            true => 0.0,
            false => threshold - fraction,
        },
    }
}

pub fn detect_double_attestation(attestations: &[Attestation], validator_id: usize) -> bool {
    let validator_attestations: Vec<&Attestation> = attestations
        .iter()
        .filter(|a| a.validator_id == validator_id)
        .collect();

    validator_attestations
        .iter()
        .flat_map(|a| {
            validator_attestations
                .iter()
                .filter(move |b| a.block_hash != b.block_hash)
        })
        .count()
        > 0
}

#[cfg(test)]
mod tests {
    use super::*;

    fn validators() -> Vec<Validator> {
        vec![
            Validator { id: 0, stake: 100 },
            Validator { id: 1, stake: 100 },
            Validator { id: 2, stake: 100 },
        ]
    }

    #[test]
    fn test_finality_with_supermajority() {
        let attestations = vec![
            Attestation {
                validator_id: 0,
                stake: 100,
                block_hash: 42,
            },
            Attestation {
                validator_id: 1,
                stake: 100,
                block_hash: 42,
            },
        ];
        let verdict = check_finality(&attestations, 42, &validators());
        assert!(verdict.is_finalized, "⅔ stake (200/300) → finalized");
        assert_eq!(verdict.h1_obstruction, 0.0);
    }

    #[test]
    fn test_no_finality_below_threshold() {
        let attestations = vec![Attestation {
            validator_id: 0,
            stake: 100,
            block_hash: 42,
        }];
        let verdict = check_finality(&attestations, 42, &validators());
        assert!(
            !verdict.is_finalized,
            "⅓ stake (100/300) < ⅔ → not finalized"
        );
        assert!(verdict.h1_obstruction > 0.0, "H¹ > 0: insufficient stake");
    }

    #[test]
    fn test_double_attestation_detected() {
        let attestations = vec![
            Attestation {
                validator_id: 0,
                stake: 100,
                block_hash: 42,
            },
            Attestation {
                validator_id: 0,
                stake: 100,
                block_hash: 99,
            },
        ];
        assert!(
            detect_double_attestation(&attestations, 0),
            "Double attestation: validator 0 attests to conflicting blocks → slashable"
        );
    }
}
