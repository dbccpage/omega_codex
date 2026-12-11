//! Grades, not vibes. A claim may be made at or below the grade its evidence
//! attains. Independent reimplementation of `../code/grades.py`.

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Grade {
    Representation = 1,
    Derivation = 2,
    Recovery = 3,
    Prediction = 4,
}

impl Grade {
    pub fn label(self) -> &'static str {
        match self {
            Grade::Representation => "Representation",
            Grade::Derivation => "Derivation",
            Grade::Recovery => "Recovery",
            Grade::Prediction => "Prediction",
        }
    }
}

/// True iff evidence at `evidence_grade` may back a claim at `claimed_grade`.
pub fn supports(evidence_grade: Grade, claimed_grade: Grade) -> bool {
    (evidence_grade as u8) >= (claimed_grade as u8)
}
