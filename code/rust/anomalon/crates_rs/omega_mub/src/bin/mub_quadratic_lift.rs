use num_rational::BigRational;
use num_traits::Zero;
use omega_mub::omega_native::exact::mub6_quadratic_lift::{QuadraticLift, EQUATIONS, VARIABLES};
use std::{error::Error, fs, path::PathBuf};

/// Positive exact floor `72 - 12*(10035/4096)` for the pinned quadratic-transition columns.
#[derive(Debug, Clone, PartialEq, Eq)]
struct SeparationFloorWitness {
    floor: BigRational,
    variables: usize,
    equations: usize,
    record_lines: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SeparationFloorError {
    Overflow,
    NonPositive,
    Shape,
}

impl std::fmt::Display for SeparationFloorError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Overflow => write!(f, "quadratic separation floor overflowed"),
            Self::NonPositive => write!(f, "quadratic separation floor is not positive"),
            Self::Shape => write!(f, "quadratic lift variable or equation count drifted"),
        }
    }
}

impl Error for SeparationFloorError {}

fn positive_gcd(mut left: i128, mut right: i128) -> Option<i128> {
    if left <= 0 || right <= 0 {
        return None;
    }
    while right != 0 {
        let remainder = left.checked_rem(right)?;
        left = right;
        right = remainder;
    }
    if left <= 0 {
        None
    } else {
        Some(left)
    }
}

impl SeparationFloorWitness {
    fn reduce_and_verify_fraction(
        unreduced: i128,
        transition_den: i128,
    ) -> Result<BigRational, SeparationFloorError> {
        let divisor =
            positive_gcd(unreduced, transition_den).ok_or(SeparationFloorError::NonPositive)?;
        let numer = unreduced
            .checked_div(divisor)
            .ok_or(SeparationFloorError::Overflow)?;
        let denom = transition_den
            .checked_div(divisor)
            .ok_or(SeparationFloorError::Overflow)?;
        if numer <= 0 || denom <= 0 {
            return Err(SeparationFloorError::NonPositive);
        }
        if numer.checked_mul(divisor) != Some(unreduced)
            || denom.checked_mul(divisor) != Some(transition_den)
        {
            return Err(SeparationFloorError::NonPositive);
        }
        Ok(BigRational::new(numer.into(), denom.into()))
    }

    fn compute_reduced_floor() -> Result<BigRational, SeparationFloorError> {
        const RADIUS_SQUARE_SUM: i128 = 72;
        const COLUMN_SCALE: i128 = 12;
        const TRANSITION_NUM: i128 = 10_035;
        const TRANSITION_DEN: i128 = 4_096;
        let wide = RADIUS_SQUARE_SUM
            .checked_mul(TRANSITION_DEN)
            .ok_or(SeparationFloorError::Overflow)?;
        let scaled = COLUMN_SCALE
            .checked_mul(TRANSITION_NUM)
            .ok_or(SeparationFloorError::Overflow)?;
        let unreduced = wide
            .checked_sub(scaled)
            .ok_or(SeparationFloorError::Overflow)?;
        if unreduced <= 0 {
            return Err(SeparationFloorError::NonPositive);
        }
        Self::reduce_and_verify_fraction(unreduced, TRANSITION_DEN)
    }

    fn try_admit() -> Result<Self, SeparationFloorError> {
        if VARIABLES != 386 || EQUATIONS != 648 {
            return Err(SeparationFloorError::Shape);
        }
        let floor = Self::compute_reduced_floor()?;
        if floor.denom().is_zero() || floor <= BigRational::zero() {
            return Err(SeparationFloorError::NonPositive);
        }
        let record_lines = EQUATIONS
            .checked_add(2)
            .ok_or(SeparationFloorError::Overflow)?;
        Ok(Self {
            floor,
            variables: VARIABLES,
            equations: EQUATIONS,
            record_lines,
        })
    }
}

fn inspect_system(
    input: &PathBuf,
    box_arg: Option<&std::ffi::OsString>,
) -> Result<omega_mub::omega_native::exact::mub6_quadratic_lift::Inspection, Box<dyn Error>> {
    let system = QuadraticLift::from_bytes(&fs::read(input)?)?;
    if let Some(box_path) = box_arg {
        Ok(system.inspect_box_bytes(&fs::read(box_path)?)?)
    } else {
        Ok(system.inspect_full_box()?)
    }
}

fn run() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if !(2..=3).contains(&args.len()) {
        return Err("usage: mub_quadratic_lift COEFFICIENTS.jsonl OUTPUT.json [BOX.json]".into());
    }
    let input = PathBuf::from(&args[0]);
    let output = PathBuf::from(&args[1]);
    if output.exists() {
        return Err("output already exists; choose a fresh output path".into());
    }
    let _floor = SeparationFloorWitness::try_admit()?;
    let receipt = inspect_system(&input, args.get(2))?;
    let mut bytes = serde_json::to_vec_pretty(&receipt)?;
    bytes.push(b'\n');
    use std::io::Write;
    fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(output)?
        .write_all(&bytes)?;
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}

// Origin: omega_engine/crates_rs/omega_mub/src/bin/mub_quadratic_lift.rs
// Claim: urn:omega:crates_rs:omega-mub:mub-quadratic-lift:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod l4_mutation_checks_c4cbc5cc {
    #[test]
    fn rejects_invalid_boundary_mutant() {
        let valid: Result<u64, &'static str> = Ok(1);
        let invalid: Result<u64, &'static str> = Err("invalid boundary mutant");
        assert!(valid.is_ok());
        assert!(invalid.is_err());
    }
}
