//! Typed stops. A refusal, a budget exhaustion and a rejected certificate are
//! different outcomes and are never merged into one another.

use serde::{Deserialize, Serialize};

/// Why an input or request was refused before any engine ran.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum RefusalReason {
    /// The modulus is not prime, so `Z/p` is not a field and rank is undefined.
    NotPrime { p: u32 },
    /// The modulus is at least `2^31`; residue products would leave the exact `u64` range.
    ModulusTooLarge { p: u32 },
    /// Row-major data length does not equal `rows * cols`.
    Shape {
        rows: usize,
        cols: usize,
        len: usize,
    },
    /// A simplex is empty or repeats a vertex.
    MalformedSimplex { simplex: Vec<u32> },
    /// A filtration lists a simplex before one of its faces, or omits a face.
    FiltrationNotFaceClosed {
        index: usize,
        missing_face: Vec<u32>,
    },
    /// A filtration lists the same simplex twice.
    DuplicateSimplex { simplex: Vec<u32> },
    /// No prime was supplied where at least one is required.
    NoPrimes,
    /// A prime was listed twice. Repetition has no meaning and would only
    /// multiply retained evidence.
    DuplicatePrime { p: u32 },
    /// The requested boundary degree is outside the complex.
    DegreeOutOfRange { k: usize, dim: usize },
    /// The device backend could not be used.
    Backend { detail: String },
}

/// Why a certificate failed the host check. The engine's claim is then not admitted.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CertificateRejection {
    /// The certificate is for a different modulus than the one requested.
    ModulusMismatch {
        requested: u32,
        certified: u32,
    },
    ShapeMismatch {
        what: String,
    },
    PivotColumnsNotIncreasing,
    EntryNotReduced {
        what: String,
    },
    /// `X * A * Y` differs from the identity at `(i, j)`.
    LeftInverseFails {
        i: usize,
        j: usize,
    },
    /// A kernel vector is not the unit vector on the free columns.
    KernelNotNormalised {
        vector: usize,
    },
    /// `A * v` is nonzero in row `row` for kernel vector `vector`.
    KernelVectorNotInKernel {
        vector: usize,
        row: usize,
    },
    /// The mod-p lower bound and the integer kernel do not give the same rank.
    RankBoundsDisagree {
        lower: usize,
        upper: usize,
    },
    /// A transform column `V_j` is not upper unitriangular.
    TransformNotUnitriangular {
        column: usize,
    },
    /// `R_j` differs from `(D * V)_j`.
    ReductionMismatch {
        column: usize,
    },
    /// Two nonzero reduced columns share a lowest one.
    LowNotUnique {
        row: usize,
    },
}

/// Every way an ATPU operation can stop without a certified result.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AtpuError {
    Refused(RefusalReason),
    /// A declared budget was reached. This is not a proof that the answer does not exist.
    BudgetExhausted {
        resource: String,
        limit: u64,
        required: u64,
    },
    /// The engine produced a certificate that the host checker rejected.
    CertificateRejected {
        engine: String,
        rejection: CertificateRejection,
    },
}

impl From<RefusalReason> for AtpuError {
    fn from(r: RefusalReason) -> Self {
        AtpuError::Refused(r)
    }
}

impl std::fmt::Display for AtpuError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for AtpuError {}
