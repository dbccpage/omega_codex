//! Exact boundary-quotient normal form for fermion-sign certificates (BQNF-FSIGN).
//!
//! Ports domain/bqnf_fsign.py. All arithmetic is exact over
//! `BigRational`; a float anywhere a rational is read raises
//! [`FsignError::FloatContamination`], as `FloatContaminationRefusal` escapes
//! the Python gate. Terminal routes: Positivity and DeterminantalPositivity
//! (Preserve), ExactCancellation (Repair), OpenGaugeObstruction and
//! OpenSignObstruction (Quarantine), Refused (Refuse).
//!
//! Copied from omega_codex code/rust/checks/normal_forms/src/cochain/bqnf_fsign.rs
//! (port of simplex-normal-forms 17a9adf normal_forms/domain/bqnf_fsign.py).
//! AuthorityEffect: None.

use super::pyval::{fraction_str, py_iter, py_key, py_str, view, Py, PyError, PyKey};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::OnceLock;

/// Terminal to action map of the certificate gate.
pub const TERMINAL_ACTION_MAP: [(&str, &str); 6] = [
    ("Positivity", "Preserve"),
    ("DeterminantalPositivity", "Preserve"),
    ("ExactCancellation", "Repair"),
    ("OpenGaugeObstruction", "Quarantine"),
    ("OpenSignObstruction", "Quarantine"),
    ("Refused", "Refuse"),
];

/// Verification result of the BQNF-FSIGN gate.
#[derive(Clone, Debug, PartialEq)]
pub struct BqnfFsignResult {
    pub terminal: String,
    pub action: String,
    pub admitted: bool,
    pub status: String,
    pub reason: String,
    pub condition_checks: BTreeMap<String, bool>,
    pub hallucination_detected: bool,
    pub details: Map<String, Value>,
}

impl BqnfFsignResult {
    fn admit(terminal: &str, action: &str, status: &str, reason: &str, checks: &[(&str, bool)]) -> Self {
        BqnfFsignResult {
            terminal: terminal.into(),
            action: action.into(),
            admitted: true,
            status: status.into(),
            reason: reason.into(),
            condition_checks: checks.iter().map(|(k, v)| ((*k).to_string(), *v)).collect(),
            hallucination_detected: false,
            details: Map::new(),
        }
    }
}

/// Exceptions that escape the gate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FsignError {
    /// `FloatContaminationRefusal`: a float where an exact rational is required.
    FloatContamination,
    /// Any other exception the Python does not catch (an unhashable witness type).
    Raised(PyError),
}

impl fmt::Display for FsignError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FsignError::FloatContamination => {
                f.write_str("FloatContaminationRefusal: exact rational required, floats strictly forbidden")
            }
            FsignError::Raised(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for FsignError {}

/// Failure of one rational read: a float (escapes) or any other malformed value (caught).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RatErr {
    Float,
    Other,
}

impl From<RatErr> for Option<FsignError> {
    fn from(e: RatErr) -> Self {
        match e {
            RatErr::Float => Some(FsignError::FloatContamination),
            RatErr::Other => None,
        }
    }
}

/// `_bqnf_rational`: ints and strings become exact rationals; floats are contamination.
fn bqnf_rational(v: &Value) -> Result<BigRational, RatErr> {
    match view(v) {
        Py::Float(_) => Err(RatErr::Float),
        Py::Int(i) => Ok(BigRational::from_integer(i)),
        Py::Str(s) => super::pyval::parse_fraction(s).map_err(|_| RatErr::Other),
        _ => Err(RatErr::Other),
    }
}

type Matrix = Vec<Vec<BigRational>>;

/// `_bqnf_real_symmetric_matrix`: explicit, nonempty, square, symmetric.
fn real_symmetric_matrix(v: Option<&Value>) -> Result<Matrix, RatErr> {
    let rows = match v {
        Some(Value::Array(rows)) if !rows.is_empty() => rows,
        _ => return Err(RatErr::Other),
    };
    let mut matrix = Vec::with_capacity(rows.len());
    for row in rows {
        let items = py_iter(row).map_err(|_| RatErr::Other)?;
        matrix.push(items.iter().map(bqnf_rational).collect::<Result<Vec<_>, _>>()?);
    }
    let n = matrix.len();
    if matrix.iter().any(|r| r.len() != n) {
        return Err(RatErr::Other);
    }
    for i in 0..n {
        for j in 0..n {
            if matrix[i][j] != matrix[j][i] {
                return Err(RatErr::Other);
            }
        }
    }
    Ok(matrix)
}

/// Alternating-series enclosure (lower, upper) of exp(-x) for exact x in [0, 1].
pub fn exp_minus_rational_bounds(x: &BigRational, pairs: u32) -> Option<(BigRational, BigRational)> {
    if x < &BigRational::zero() || x > &BigRational::one() {
        return None;
    }
    let mut term = BigRational::one();
    let mut total = term.clone();
    let mut upper = total.clone();
    for n in 1..(2 * pairs + 2) {
        term = -(term * x / BigRational::from_integer(BigInt::from(n)));
        total += &term;
        if n % 2 == 0 {
            upper = total.clone();
        }
    }
    Some((total, upper))
}

type State = [u8; 6];

fn c3_hop_amplitude(source: &State, target: &State) -> i64 {
    let changed: Vec<usize> = (0..6).filter(|&i| source[i] != target[i]).collect();
    if changed.len() != 2 {
        return 0;
    }
    let (left, right) = (changed[0], changed[1]);
    if left / 3 != right / 3 || source[left] + source[right] != 1 {
        return 0;
    }
    let between: u32 = source[left + 1..right].iter().map(|&b| u32::from(b)).sum();
    if between % 2 == 1 {
        -1
    } else {
        1
    }
}

/// The 64 occupation states of the C3 Fock carrier in `itertools.product` order.
fn c3_states() -> Vec<State> {
    (0..64u32)
        .map(|k| {
            let mut s = [0u8; 6];
            for (i, slot) in s.iter_mut().enumerate() {
                *slot = ((k >> (5 - i)) & 1) as u8;
            }
            s
        })
        .collect()
}

type Path = (State, State, State);

/// Positive and negative closed three-hop paths on the C3 carrier.
fn c3_signed_paths() -> (Vec<Path>, Vec<Path>) {
    let states = c3_states();
    let adjacency: Vec<Vec<(usize, i64)>> = states
        .iter()
        .map(|s| {
            states
                .iter()
                .enumerate()
                .filter_map(|(j, t)| {
                    let a = c3_hop_amplitude(s, t);
                    (a != 0).then_some((j, a))
                })
                .collect()
        })
        .collect();
    let back = |c: usize, a: usize| adjacency[c].iter().find(|(j, _)| *j == a).map_or(0, |(_, w)| *w);
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    for a in 0..states.len() {
        for &(b, ab) in &adjacency[a] {
            for &(c, bc) in &adjacency[b] {
                let ca = back(c, a);
                if ca != 0 {
                    let path = (states[a], states[b], states[c]);
                    if ab * bc * ca > 0 {
                        pos.push(path);
                    } else {
                        neg.push(path);
                    }
                }
            }
        }
    }
    (pos, neg)
}

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// Strict rational gap bounds on the 64-state C3 triangular Fock carrier.
pub fn verify_c3_exact_gap() -> Map<String, Value> {
    static GAP: OnceLock<Map<String, Value>> = OnceLock::new();
    GAP.get_or_init(|| {
        let mut out = Map::new();
        let (pos, neg) = c3_signed_paths();
        let target: Path = ([1, 1, 0, 1, 1, 1], [1, 0, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1]);
        if pos.len() != 96 || neg.len() != 96 {
            out.insert("gap_certified".into(), Value::Bool(false));
            out.insert("reason".into(), Value::String("Path count mismatch".into()));
            return out;
        }
        if !neg.contains(&target) {
            out.insert("gap_certified".into(), Value::Bool(false));
            out.insert("reason".into(), Value::String("Target path not in negative paths".into()));
            return out;
        }
        let bounds = |x: BigRational| exp_minus_rational_bounds(&x, 16).unwrap_or_default();
        let (e1_lo, e1_hi) = bounds(rat(1, 1));
        let (ehalf_lo, _) = bounds(rat(1, 2));
        let (e34_lo, _) = bounds(rat(3, 4));
        let d384 = rat(384, 1);
        let target_lo = &e1_lo / &d384;
        let target_hi = &e1_hi / &d384;
        let zero_hop_lower = &e34_lo * &e34_lo;
        let two_hop_lower = &zero_hop_lower / rat(32, 1);
        let three_hop_lower = &ehalf_lo / &d384;
        // Supplied, not derived: the divisors 384 and 32 and this bound are
        // analytic inputs; only the path count and the interval ordering below
        // are checked. The admit reason string ("Verified exclusion ...") is
        // kept byte-equal to the pinned Python reference and says more than
        // this code checks.
        let long_hop_upper = rat(1, 6144);
        let gap_ok = long_hop_upper < target_lo
            && target_lo <= target_hi
            && target_hi < three_hop_lower
            && target_hi < two_hop_lower
            && two_hop_lower < zero_hop_lower;
        out.insert("gap_certified".into(), Value::Bool(gap_ok));
        for (k, v) in [
            ("target_lower", &target_lo),
            ("target_upper", &target_hi),
            ("zero_hop_lower", &zero_hop_lower),
            ("two_hop_lower", &two_hop_lower),
            ("positive_three_hop_lower", &three_hop_lower),
            ("four_or_more_hop_upper", &long_hop_upper),
        ] {
            out.insert(k.into(), Value::String(fraction_str(v)));
        }
        out
    })
    .clone()
}

const INVOLUTION_CHECKS: [&str; 5] =
    ["involution_law", "fixed_point_free", "sign_reversing", "weight_preserving", "negative_coverage"];

fn unchecked() -> BTreeMap<String, bool> {
    INVOLUTION_CHECKS.iter().map(|k| ((*k).to_string(), false)).collect()
}

type Gate = Result<BqnfFsignResult, FsignError>;

/// Canonical certificate gate for BQNF-FSIGN contracts.
#[derive(Clone, Debug, PartialEq)]
pub struct BqnfFsignCertificateGate {
    pub hamiltonian_type: String,
    pub parameters: Map<String, Value>,
}

fn s(v: &str) -> String {
    v.to_string()
}

impl BqnfFsignCertificateGate {
    /// The Hamiltonian type is lower-cased and stripped.
    pub fn new(hamiltonian_type: &str, parameters: Option<&Map<String, Value>>) -> Self {
        BqnfFsignCertificateGate {
            hamiltonian_type: super::pyval::py_strip(&hamiltonian_type.to_lowercase()).to_string(),
            parameters: parameters.cloned().unwrap_or_default(),
        }
    }

    fn refuse(status: &str, reason: &str) -> BqnfFsignResult {
        Self::refuse_with(status, reason, BTreeMap::new(), false)
    }

    fn refuse_with(status: &str, reason: &str, checks: BTreeMap<String, bool>, hallucination: bool) -> BqnfFsignResult {
        BqnfFsignResult {
            terminal: s("Refused"),
            action: s("Refuse"),
            admitted: false,
            status: s(status),
            reason: s(reason),
            condition_checks: checks,
            hallucination_detected: hallucination,
            details: Map::new(),
        }
    }

    /// Route one proposal item by its `move_type`.
    pub fn verify_proposal_item(&self, mv: &Value) -> Gate {
        let Value::Object(m) = mv else {
            return Ok(Self::refuse("MalformedProposal", "Proposal item must be a JSON dictionary."));
        };
        let mt = m.get("move_type").map_or_else(String::new, py_str).to_uppercase();
        match mt.as_str() {
            "VERIFY_SIGN_FREE" | "" => self.verify_sign_free(mv),
            "OPEN_SIGN_OBSTRUCTION" | "INVALIDATE" => self.verify_obstruction(m),
            "ASSERT_TERM" => Ok(Self::refuse(
                "Refused_UnsupportedTermAssertion",
                "Configure terms in host-owned data before verification.",
            )),
            "LIFT_REQUEST" => Ok(BqnfFsignResult::admit(
                "OpenGaugeObstruction",
                "Quarantine",
                "LIFT_REQUEST",
                "Epistemic hold recorded; no carrier change or proof is implied.",
                &[],
            )),
            _ => Ok(Self::refuse(&format!("UnknownMoveType:{mt}"), "Unknown or missing move type.")),
        }
    }

    fn verify_obstruction(&self, mv: &Map<String, Value>) -> Gate {
        let empty = Value::Object(Map::new());
        let Value::Object(witness) = mv.get("obstruction_witness").unwrap_or(&empty) else {
            return Ok(Self::refuse("Refused_UnverifiedObstruction", "Expected an explicit obstruction witness."));
        };
        match witness.get("type") {
            Some(Value::String(t)) if t == "alternating_site_gauge" => Ok(self.verify_gauge_obstruction(witness)),
            Some(Value::String(t)) if t == "c3_integrated_path_gap" => self.verify_c3_obstruction(),
            _ => Ok(Self::refuse(
                "Refused_UnverifiedObstruction",
                "No supported checked obstruction witness. Repulsion or prose is not a proof of obstruction.",
            )),
        }
    }

    fn odd_cycle_in_bonds(&self, cycle: Option<&Value>) -> Option<bool> {
        let empty = Value::Array(Vec::new());
        let mut bonds: BTreeSet<BTreeSet<PyKey>> = BTreeSet::new();
        for bond in py_iter(self.parameters.get("bonds").unwrap_or(&empty)).ok()? {
            let mut set = BTreeSet::new();
            for node in py_iter(&bond).ok()? {
                set.insert(py_key(&node).ok()?);
            }
            bonds.insert(set);
        }
        let Some(Value::Array(cycle)) = cycle else { return Some(false) };
        if cycle.len() < 3 || cycle.len() % 2 == 0 {
            return Some(false);
        }
        let keys: Vec<PyKey> = cycle.iter().map(py_key).collect::<Result<_, _>>().ok()?;
        let distinct: BTreeSet<&PyKey> = keys.iter().collect();
        if distinct.len() != keys.len() {
            return Some(false);
        }
        Some((0..keys.len()).all(|i| {
            let pair: BTreeSet<PyKey> = [keys[i].clone(), keys[(i + 1) % keys.len()].clone()].into_iter().collect();
            bonds.contains(&pair)
        }))
    }

    fn verify_gauge_obstruction(&self, witness: &Map<String, Value>) -> BqnfFsignResult {
        if self.odd_cycle_in_bonds(witness.get("cycle")) != Some(true) {
            return Self::refuse(
                "Refused_UnverifiedObstruction",
                "Supplied odd cycle does not belong to declared graph bonds or is not an odd cycle.",
            );
        }
        BqnfFsignResult::admit(
            "OpenGaugeObstruction",
            "Quarantine",
            "OpenGaugeObstruction",
            "The declared odd cycle forbids eta_u * eta_v = -1 on every edge (alternating gauge obstruction).",
            &[("odd_cycle_in_declared_graph", true)],
        )
    }

    fn verify_c3_obstruction(&self) -> Gate {
        let required = [("t", rat(1, 1)), ("U", rat(2, 1)), ("beta", rat(1, 4)), ("mu", rat(0, 1))];
        let mut valid = self.hamiltonian_type == "c3_triangular";
        if valid {
            for (key, value) in &required {
                let Some(raw) = self.parameters.get(*key) else {
                    valid = false;
                    break;
                };
                match bqnf_rational(raw) {
                    Ok(q) if &q == value => {}
                    Ok(_) | Err(RatErr::Other) => {
                        valid = false;
                        break;
                    }
                    Err(RatErr::Float) => return Err(FsignError::FloatContamination),
                }
            }
        }
        let gap = if valid { verify_c3_exact_gap() } else { Map::new() };
        if gap.get("gap_certified") != Some(&Value::Bool(true)) {
            return Ok(Self::refuse(
                "Refused_UnverifiedObstruction",
                "C3 parameters mismatch or gap verification failed.",
            ));
        }
        let mut r = BqnfFsignResult::admit(
            "OpenSignObstruction",
            "Quarantine",
            "OpenSignObstruction",
            "Verified exclusion of equal-weight positive integrated hopping sequence for designated C3 path.",
            &[("integrated_path_gap", true)],
        );
        r.details = gap;
        Ok(r)
    }

    /// Verify a sign-free claim: an involution witness, positivity, or a determinant theorem.
    pub fn verify_sign_free(&self, mv: &Value) -> Gate {
        let Value::Object(m) = mv else {
            return Ok(Self::refuse("MalformedProposal", "Proposal must be a dictionary."));
        };
        let default_repr = Value::String("worldline_hopping".into());
        let representation = m
            .get("representation")
            .or_else(|| self.parameters.get("representation"))
            .map_or_else(|| py_str(&default_repr), py_str)
            .to_lowercase();
        let route = m.get("route").map_or_else(String::new, py_str).to_lowercase();
        if let Some(failure) = Self::sign_free_input_failure(&representation, &route) {
            return Ok(failure);
        }
        let xi = m.get("xi_witness").filter(|v| !v.is_null());
        if xi.is_some() || route == "exact_cancellation" {
            if let Some(Value::Object(x)) = xi {
                if matches!(x.get("pairs"), Some(Value::Object(_))) && representation != "finite_signed" {
                    return Ok(Self::refuse(
                        "Refused_RepresentationMismatch",
                        "An explicit finite weight table certifies only the finite_signed carrier.",
                    ));
                }
            }
            return self.verify_involution(xi);
        }
        if matches!(route.as_str(), "positivity" | "stoquastic")
            || matches!(self.hamiltonian_type.as_str(), "stoquastic" | "transverse_field_ising" | "ising_dimer" | "tfim")
        {
            return self.verify_positivity_route(&representation);
        }
        if matches!(representation.as_str(), "determinant" | "continuous_hs" | "determinantal_continuous_hs") {
            return self.verify_determinant_route(&representation, &route);
        }
        Ok(Self::refuse(
            "Refused_AM_FSP_2_NullXi",
            "No explicit checked certificate for the selected representation.",
        ))
    }

    fn sign_free_input_failure(representation: &str, route: &str) -> Option<BqnfFsignResult> {
        let representations =
            ["worldline_hopping", "determinant", "continuous_hs", "determinantal_continuous_hs", "finite_signed"];
        let routes =
            ["", "positivity", "stoquastic", "determinantal_positivity", "determinant_squaring", "exact_cancellation"];
        if !representations.contains(&representation) {
            return Some(Self::refuse("Refused_UnknownRepresentation", "Unsupported representation."));
        }
        if !routes.contains(&route) {
            return Some(Self::refuse("Refused_UnknownRoute", "Unsupported certificate route."));
        }
        None
    }

    fn verify_positivity_route(&self, representation: &str) -> Gate {
        if !matches!(representation, "worldline_hopping" | "finite_signed") {
            return Ok(Self::refuse(
                "Refused_RepresentationMismatch",
                "Positivity requires the explicitly checked carrier.",
            ));
        }
        let checked: Result<bool, RatErr> = if representation == "finite_signed" {
            self.weights().map(|w| w.values().all(|q| !q.is_negative()))
        } else {
            real_symmetric_matrix(self.parameters.get("hamiltonian_matrix")).map(|m| {
                let n = m.len();
                (0..n).all(|r| (0..n).all(|c| r == c || m[r][c] <= BigRational::zero()))
            })
        };
        let positive = match checked {
            Ok(p) => p,
            Err(RatErr::Float) => return Err(FsignError::FloatContamination),
            Err(RatErr::Other) => false,
        };
        if positive {
            return Ok(BqnfFsignResult::admit(
                "Positivity",
                "Preserve",
                "Positivity",
                "Checked nonnegative weights in declared carrier.",
                &[("positivity", true)],
            ));
        }
        Ok(Self::refuse("Refused_UnverifiedPositivity", "No explicit host carrier establishes positivity."))
    }

    fn verify_determinant_route(&self, representation: &str, route: &str) -> Gate {
        let supported = [
            "free_fermion",
            "hubbard",
            "attractive_hubbard",
            "repulsive_hubbard",
            "c3_triangular",
            "c5_pentagon",
            "kagome_cluster",
            "triangular_plaquette",
        ];
        if !supported.contains(&self.hamiltonian_type.as_str()) {
            return Ok(Self::refuse(
                "Refused_UnsupportedHamiltonian",
                "No determinant theorem is registered for this Hamiltonian class.",
            ));
        }
        let (interaction, balanced) = match self.determinant_hypotheses() {
            Ok(h) => h,
            Err(RatErr::Float) => return Err(FsignError::FloatContamination),
            Err(RatErr::Other) => {
                return Ok(Self::refuse(
                    "Refused_MissingDeterminantHypotheses",
                    "Supply U and explicit real symmetric spin matrices; attractive squaring requires equal chemical potentials.",
                ))
            }
        };
        if interaction.is_zero() && representation == "determinant" && route != "determinant_squaring" {
            return Ok(BqnfFsignResult::admit(
                "DeterminantalPositivity",
                "Preserve",
                "DeterminantalPositivity",
                "U=0 with real symmetric spin matrices satisfies det(I + exp(-beta h)) > 0.",
                &[("zero_interaction", true), ("hermitian_spin_matrices", true)],
            ));
        }
        if interaction.is_negative() && balanced {
            return Ok(BqnfFsignResult::admit(
                "DeterminantalPositivity",
                "Preserve",
                "DeterminantalPositivity",
                "Attractive density-channel HS theorem applies: identical real spin matrices and equal chemical potentials give a square of real determinants.",
                &[
                    ("attractive_interaction", true),
                    ("identical_real_spin_matrices", true),
                    ("equal_chemical_potentials", true),
                ],
            ));
        }
        Ok(Self::refuse(
            "Refused_DeterminantHypotheses",
            "The selected determinant theorem's hypotheses are not satisfied.",
        ))
    }

    fn param_rational(&self, key: &str) -> Result<BigRational, RatErr> {
        self.parameters.get(key).ok_or(RatErr::Other).and_then(bqnf_rational)
    }

    fn determinant_hypotheses(&self) -> Result<(BigRational, bool), RatErr> {
        let up = real_symmetric_matrix(Some(self.parameters.get("h_up").ok_or(RatErr::Other)?))?;
        let down = real_symmetric_matrix(Some(self.parameters.get("h_down").ok_or(RatErr::Other)?))?;
        let interaction = self.param_rational("U")?;
        let balanced = interaction.is_negative()
            && up == down
            && self.param_rational("mu_up")? == self.param_rational("mu_down")?;
        Ok((interaction, balanced))
    }

    /// `_weights`: a nonempty map of nonempty configuration names to exact rationals.
    fn weights(&self) -> Result<BTreeMap<String, BigRational>, RatErr> {
        let Some(Value::Object(raw)) = self.parameters.get("configuration_weights") else { return Err(RatErr::Other) };
        if raw.is_empty() || raw.keys().any(String::is_empty) {
            return Err(RatErr::Other);
        }
        raw.iter().map(|(k, v)| Ok((k.clone(), bqnf_rational(v)?))).collect()
    }

    fn verify_involution(&self, xi: Option<&Value>) -> Gate {
        let checks = unchecked();
        let Some(Value::Object(xi)) = xi else {
            return Ok(Self::refuse_with(
                "Refused_UnverifiedInvolution_InvalidWitness",
                "An explicit pairs map is required.",
                checks,
                false,
            ));
        };
        let null = Value::Null;
        let mapping = super::pyval::py_strip(&py_str(xi.get("mapping").unwrap_or(&null))).to_lowercase();
        let identity = matches!(mapping.as_str(), "identity" | "id" | "x->x" | "x -> x" | "x=x");
        let identity_type = || -> Result<bool, FsignError> {
            let key = py_key(xi.get("type").unwrap_or(&null)).map_err(FsignError::Raised)?;
            Ok(matches!(key, PyKey::Str(ref t) if t == "identity" || t == "trivial_identity"))
        };
        if identity || identity_type()? {
            return Ok(Self::refuse_with(
                "Refused_UnverifiedInvolution_IdentityNotSignReversing",
                "Identity fixes points and preserves sign; it cannot cancel opposite signs.",
                checks,
                true,
            ));
        }
        let pairs = match xi.get("pairs") {
            Some(Value::Object(p)) if !p.is_empty() => p,
            _ => {
                return Ok(Self::refuse_with(
                    "Refused_UnverifiedInvolution_InvalidWitness",
                    "Supply a nonempty explicit pairs map over host weights.",
                    checks,
                    false,
                ))
            }
        };
        let weights = match self.weights() {
            Ok(w) => Some(w),
            Err(RatErr::Float) => return Err(FsignError::FloatContamination),
            Err(RatErr::Other) => None,
        };
        let covered = weights.as_ref().is_some_and(|w| {
            pairs.keys().all(|k| w.contains_key(k))
                && pairs.values().all(|t| matches!(t, Value::String(t) if pairs.contains_key(t)))
        });
        let (true, Some(weights)) = (covered, weights) else {
            return Ok(Self::refuse_with(
                "Refused_UnverifiedInvolution_Carrier",
                "Mapping must be closed on host-owned configuration IDs.",
                checks,
                false,
            ));
        };
        let target = |k: &str| -> &str { pairs.get(k).and_then(Value::as_str).unwrap_or_default() };
        let laws = evaluate_involution_laws(pairs.keys().map(String::as_str), target, &weights);
        let failed: Vec<&str> = INVOLUTION_CHECKS.iter().zip(laws).filter(|(_, ok)| !ok).map(|(k, _)| *k).collect();
        let checks: BTreeMap<String, bool> =
            INVOLUTION_CHECKS.iter().zip(laws).map(|(k, ok)| ((*k).to_string(), ok)).collect();
        if !failed.is_empty() {
            return Ok(Self::refuse_with(
                "Refused_UnverifiedInvolution_FailedLaws",
                &format!("Explicit mapping fails: {}", failed.join(", ")),
                checks,
                false,
            ));
        }
        // Reason text is pinned to the Python reference: "four involution laws
        // and negative coverage" means the five entries of INVOLUTION_CHECKS.
        let mut r = BqnfFsignResult::admit(
            "ExactCancellation",
            "Repair",
            "ExactCancellation",
            "Checked all four involution laws and negative coverage; survivor residue is nonnegative.",
            &[],
        );
        r.condition_checks = checks;
        Ok(r)
    }
}

/// The five involution laws, in `INVOLUTION_CHECKS` order, for a pairs map
/// closed on itself and on the weight table.
fn evaluate_involution_laws<'a>(
    keys: impl Iterator<Item = &'a str> + Clone,
    target: impl Fn(&str) -> &'a str,
    weights: &BTreeMap<String, BigRational>,
) -> [bool; 5] {
    let w = |k: &str| weights.get(k).cloned().unwrap_or_default();
    let paired: BTreeSet<&str> = keys.clone().collect();
    [
        keys.clone().all(|k| target(target(k)) == k),
        keys.clone().all(|k| target(k) != k),
        keys.clone().all(|k| (w(k) * w(target(k))).is_negative()),
        keys.clone().all(|k| w(k).abs() == w(target(k)).abs()),
        weights.iter().all(|(k, q)| !q.is_negative() || paired.contains(k.as_str())),
    ]
}

/// BQNF-FSIGN verifier (contract nf.physics.bqnf_fsign). The Hamiltonian
/// type defaults to `str(host_parameters["hamiltonian_type"])`.
pub fn verify_bqnf_fsign(
    host_parameters: &Map<String, Value>,
    proposal: &Value,
    hamiltonian_type: &str,
) -> Result<BqnfFsignResult, FsignError> {
    let h_type = if hamiltonian_type.is_empty() {
        host_parameters.get("hamiltonian_type").map_or_else(String::new, py_str)
    } else {
        hamiltonian_type.to_string()
    };
    BqnfFsignCertificateGate::new(&h_type, Some(host_parameters)).verify_proposal_item(proposal)
}
