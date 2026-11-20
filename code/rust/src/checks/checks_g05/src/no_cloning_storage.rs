//! Exact check of the no-cloning obstruction values and of the 3/4 bound for classical
//! storage of a qubit. Every figure is FINITE_COMPUTATION over Q(i). Port of the former
//! `scripts/check_no_cloning_storage.py`.
//!
//! Sources (read-only references, reconstructed from the stated claims; nothing is copied
//! and no legacy data file is loaded):
//! - PFP 8050c66900899771766f33e8f5fdd200b7dd9120,
//!   code/rust/core_quantum_physics/src/no_cloning.rs (`exact_obstruction` t(1 - t),
//!   `cloning_witness`, `broadcasting_witness` and the symmetric cloning fidelity formula)
//!   and its test (1/4, 0, 0, a noncommuting pair, 5/6).
//! - PFP 8050c66..., code/rust/core_quantum_physics/src/classical_storage.rs
//!   (measure-and-prepare channel, survival on Z+, Z-, X+, X-, slacks
//!   d_l = w_l - f_X s_X - f_Z s_Z, the identity 3/4 - S = sum_l d_l / 8) and its tests.
//! - TFQM 127b1519ded2786543d727ecb666dcdf079c1795,
//!   dag/derivations/30_constructor_theory/tfq_2009_ct_qubit_no_cloning_finite_target.md
//!   (six Pauli eigenstates: clone-sum defect -1/2, the census of 64 subsets; the record's
//!   note says 13 subsets, the count here is 10) and
//!   dag/derivations/13_finite_qm_information/tfq_2612_qi_no_cloning_pair.md (the cleared
//!   pair (5, 0), (3, 4)).
//!
//! No-cloning values. For rays u, v the transition t = |<u, v>|^2 / (<u, u> <v, v>) and the
//! obstruction t (1 - t), zero exactly when t is 0 or 1. A finite family is reported
//! clonable by the Gram test exactly when every pair has t in {0, 1}; the first obstructing
//! pair is returned otherwise. This is the Gram obstruction of
//! `WitnessedDifference.NoCloningStorage.no_cloning_pair`; no cloner is constructed for an
//! orthogonal family. Broadcasting: a pair of density matrices that does not commute is
//! reported; the theorem that this forbids broadcasting (Barnum et al.) is cited, not
//! checked. The optimal symmetric N to M cloning fidelity
//! N/M + (M - N)(N + 1)/(M (N + d)) is a cited formula evaluated exactly; it is not derived.
//!
//! Classical storage. A measure-and-prepare channel is a list of effects F_l and
//! preparations s_l over Q(i). It is accepted only when every F_l is Hermitian and positive
//! semidefinite, sum_l F_l = I, and every s_l is Hermitian, positive semidefinite and of
//! trace 1 (2 x 2 positivity is read as nonnegative diagonal and nonnegative determinant).
//! The survival of a probe P is tr(P Phi(P)) with Phi(rho) = sum_l tr(F_l rho) s_l; S is
//! the average over Z+, Z-, X+, X-. Each case checks S <= 3/4, d_l >= 0 and the identity
//! 3/4 - S = sum_l d_l / 8, all from the matrices: the statement of `storage_gap_identity`,
//! `slack_nonneg` and `storage_bound` in the Lean module, replayed on explicit channels
//! only, not for all channels.
//!
//! Dropped from the Python script: `refuse_float_entry` and `refuse_fidelity_float` (such
//! values cannot be written with these types).
//!
//! Usage: `check_no_cloning_storage [--json]`. Exit status 0 exactly when every valid
//! control is accepted and every adversarial control is refused.

use crate::cycle_balance_phi1::{combinations, parse_json_flag, Q};
use crate::drop_one_imports::gauss::*;
use crate::jsonw::{self, J};
use num_traits::{One, Signed, Zero};

pub type GVec = Vec<G>;

/// A vector from integer (re, im) pairs.
pub fn vecg(v: &[(i64, i64)]) -> GVec {
    v.iter().map(|&(a, b)| g(a, b)).collect()
}

pub fn three_quarters() -> Q {
    qr(3, 4)
}
pub fn half() -> Q {
    qr(1, 2)
}

// ---------------------------------------------------------------- vectors and rays
fn check_vector(v: &[G], name: &str) -> Result<(), Fail> {
    if v.is_empty() {
        return refuse(format!("{name}: not a nonempty vector"));
    }
    Ok(())
}

/// <u, v>, conjugate-linear in u.
pub fn inner(u: &[G], v: &[G]) -> Result<G, Fail> {
    if u.len() != v.len() {
        return refuse("vectors of different lengths");
    }
    Ok(u.iter().zip(v).fold(G::zero(), |acc, (a, b)| acc.add(&a.conj().mul(b))))
}

/// t = |<u, v>|^2 / (<u, u> <v, v>).
pub fn transition(u: &[G], v: &[G]) -> Result<Q, Fail> {
    check_vector(u, "u")?;
    check_vector(v, "v")?;
    let (nu, nv) = (inner(u, u)?.re, inner(v, v)?.re);
    if nu.is_zero() || nv.is_zero() {
        return refuse("zero vector has no ray");
    }
    Ok(inner(u, v)?.norm() / (nu * nv))
}

/// t (1 - t).
pub fn obstruction(u: &[G], v: &[G]) -> Result<Q, Fail> {
    let t = transition(u, v)?;
    Ok(&t * (Q::one() - &t))
}

/// The first pair (j, i), j < i, whose transition is neither 0 nor 1, with that value.
pub fn cloning_witness(family: &[GVec]) -> Result<Option<(usize, usize, Q)>, Fail> {
    if family.is_empty() {
        return refuse("empty family");
    }
    for i in 0..family.len() {
        for j in 0..i {
            let t = transition(&family[i], &family[j])?;
            if !t.is_zero() && !t.is_one() {
                return Ok(Some((j, i, t)));
            }
        }
    }
    Ok(None)
}

/// |v><v| / <v, v>.
pub fn density(v: &[G]) -> Result<GMat, Fail> {
    check_vector(v, "vector")?;
    let n = inner(v, v)?.re;
    if n.is_zero() {
        return refuse("zero vector has no density matrix");
    }
    Ok(v.iter().map(|a| v.iter().map(|b| gqq(&a.re / &n, &a.im / &n).mul(&b.conj())).collect()).collect())
}

/// The first pair (j, i), j < i, of matrices that do not commute.
pub fn broadcasting_witness(states: &[GMat]) -> Result<Option<(usize, usize)>, Fail> {
    if states.is_empty() {
        return refuse("empty family");
    }
    for i in 0..states.len() {
        for j in 0..i {
            if comm(&states[i], &states[j]) != zeros(states[i].len()) {
                return Ok(Some((j, i)));
            }
        }
    }
    Ok(None)
}

/// The cited formula n/m + (m - n)(n + 1)/(m (n + d)), evaluated exactly.
pub fn cloning_fidelity(d: i64, n: i64, m: i64) -> Result<Q, Fail> {
    if d < 2 || n < 1 || m < n {
        return refuse("need d >= 2, n >= 1, m >= n");
    }
    Ok(qr(n, m) + qr((m - n) * (n + 1), m * (n + d)))
}

// ---------------------------------------------------------------- six Pauli states
pub const SIX_NAMES: [&str; 6] = ["z+", "z-", "x+", "x-", "y+", "y-"];

pub fn six(name: &str) -> GVec {
    match name {
        "z+" => vecg(&[(1, 0), (0, 0)]),
        "z-" => vecg(&[(0, 0), (1, 0)]),
        "x+" => vecg(&[(1, 0), (1, 0)]),
        "x-" => vecg(&[(1, 0), (-1, 0)]),
        "y+" => vecg(&[(1, 0), (0, 1)]),
        _ => vecg(&[(1, 0), (0, -1)]),
    }
}

/// The subsets of the six states that pass the Gram test (the empty set included).
pub fn six_state_census() -> Result<Vec<Vec<&'static str>>, Fail> {
    let mut ok = Vec::new();
    for k in 0..=SIX_NAMES.len() {
        for sub in combinations(SIX_NAMES.len(), k) {
            let names: Vec<&'static str> = sub.iter().map(|&i| SIX_NAMES[i]).collect();
            let family: Vec<GVec> = names.iter().map(|s| six(s)).collect();
            if names.is_empty() || cloning_witness(&family)?.is_none() {
                ok.push(names);
            }
        }
    }
    Ok(ok)
}

/// (|0><0|^2 + |1><1|^2) - (|+><+|^2 + |-><-|^2) over Q(i), and whether the two bases have
/// the same sum of projectors.
pub fn clone_sum_defect() -> Result<(bool, GMat), Fail> {
    let r = |s: &str| density(&six(s));
    let (zp, zm, xp, xm) = (r("z+")?, r("z-")?, r("x+")?, r("x-")?);
    let left = madd(&kron(&zp, &zp), &kron(&zm, &zm));
    let right = madd(&kron(&xp, &xp), &kron(&xm, &xm));
    let completeness = madd(&zp, &zm) == madd(&xp, &xm);
    Ok((completeness, msub(&left, &right)))
}

// ---------------------------------------------------------------- classical storage
/// 2 x 2 Hermitian positivity: nonnegative diagonal and nonnegative determinant.
pub fn psd2(m: &GMat) -> bool {
    let (a, d, b) = (&m[0][0].re, &m[1][1].re, &m[0][1]);
    !a.is_negative() && !d.is_negative() && !(a * d - b.norm()).is_negative()
}

/// tr(a b), refused unless real.
pub fn real_pair(a: &GMat, b: &GMat) -> Result<Q, Fail> {
    let v = trace(&mmul(a, b));
    if !v.im.is_zero() {
        return refuse("trace pairing is not real");
    }
    Ok(v.re)
}

pub fn check_storage(effects: &[GMat], preparations: &[GMat]) -> Result<(), Fail> {
    if effects.is_empty() || effects.len() != preparations.len() {
        return refuse("each effect needs exactly one preparation");
    }
    for f in effects {
        check_square(f, "effect")?;
    }
    for s in preparations {
        check_square(s, "preparation")?;
    }
    for f in effects.iter().chain(preparations) {
        if f.len() != 2 {
            return refuse("the X/Z score needs qubit input and output");
        }
        if !is_hermitian(f) {
            return refuse("a matrix is not Hermitian");
        }
    }
    if effects.iter().any(|f| !psd2(f)) {
        return refuse("an effect is not positive semidefinite");
    }
    if effects.iter().fold(zeros(2), |t, f| madd(&t, f)) != ident(2) {
        return refuse("effects do not sum to the identity");
    }
    for s in preparations {
        if !psd2(s) {
            return refuse("a preparation is not positive semidefinite");
        }
        if trace(s) != G::one() {
            return refuse("a preparation does not have trace 1");
        }
    }
    Ok(())
}

/// The projectors on Z+, Z-, X+, X-.
pub fn probes() -> Vec<GMat> {
    let (i2, h) = (ident(2), gq(half()));
    vec![
        mscale(&h, &madd(&i2, &pauli_z())),
        mscale(&h, &msub(&i2, &pauli_z())),
        mscale(&h, &madd(&i2, &pauli_x())),
        mscale(&h, &msub(&i2, &pauli_x())),
    ]
}

/// Phi(rho) = sum_l tr(F_l rho) s_l.
pub fn apply_channel(effects: &[GMat], preparations: &[GMat], rho: &GMat) -> Result<GMat, Fail> {
    let mut out = zeros(2);
    for (f, s) in effects.iter().zip(preparations) {
        out = madd(&out, &mscale(&gq(real_pair(f, rho)?), s));
    }
    Ok(out)
}

/// S computed with no admission check, for negative controls only.
pub fn raw_average(effects: &[GMat], preparations: &[GMat]) -> Result<Q, Fail> {
    let mut total = Q::zero();
    for p in probes() {
        total += real_pair(&p, &apply_channel(effects, preparations, &p)?)?;
    }
    Ok(total / qi(4))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StorageCertificate {
    pub survival: Vec<Q>,
    pub average: Q,
    pub gap: Q,
    pub slacks: Vec<Q>,
}

/// Admission, then S <= 3/4, d_l >= 0 and 3/4 - S = sum_l d_l / 8, all from the matrices.
pub fn storage_certificate(effects: &[GMat], preparations: &[GMat]) -> Result<StorageCertificate, Fail> {
    check_storage(effects, preparations)?;
    let mut survival = Vec::new();
    for p in probes() {
        survival.push(real_pair(&p, &apply_channel(effects, preparations, &p)?)?);
    }
    let average = survival.iter().fold(Q::zero(), |t, x| t + x) / qi(4);
    let mut slacks = Vec::new();
    for (f, s) in effects.iter().zip(preparations) {
        let w = real_pair(f, &ident(2))?;
        let (fx, fz) = (real_pair(f, &pauli_x())?, real_pair(f, &pauli_z())?);
        let (sx, sz) = (real_pair(s, &pauli_x())?, real_pair(s, &pauli_z())?);
        if &fx * &fx + &fz * &fz > &w * &w || &sx * &sx + &sz * &sz > Q::one() {
            return refuse("Bloch bound failed on an accepted letter");
        }
        slacks.push(w - fx * sx - fz * sz);
    }
    let gap = three_quarters() - &average;
    let slack_sum = slacks.iter().fold(Q::zero(), |t, x| t + x);
    if slacks.iter().any(|d| d.is_negative()) || gap.is_negative() || gap != slack_sum / qi(8) {
        return refuse("storage-margin identity failed");
    }
    Ok(StorageCertificate { survival, average, gap, slacks })
}

/// [[a, b], [conj b, d]] with rational a, d and Gaussian b.
pub fn herm(a: Q, d: Q, b: G) -> GMat {
    vec![vec![gq(a), b.clone()], vec![b.conj(), gq(d)]]
}

/// (I +- (cx X + cz Z)) / 2 for a rational unit axis.
pub fn axis_projectors(cx: &Q, cz: &Q) -> Result<Vec<GMat>, Fail> {
    if !(cx * cx + cz * cz).is_one() {
        return refuse("axis is not a unit vector");
    }
    let i2 = ident(2);
    let ax = madd(&mscale(&gq(cx.clone()), &pauli_x()), &mscale(&gq(cz.clone()), &pauli_z()));
    let h = gq(half());
    Ok(vec![mscale(&h, &madd(&i2, &ax)), mscale(&h, &msub(&i2, &ax))])
}

pub fn axes() -> Vec<(Q, Q)> {
    vec![(qr(3, 5), qr(4, 5)), (qr(5, 13), qr(12, 13)), (qr(8, 17), qr(-15, 17)), (qi(0), qi(1)), (qi(1), qi(0)), (qr(-7, 25), qr(24, 25))]
}

/// Projective or noisy measurement along one rational axis, preparations along another:
/// every pair of the six axes, with effect noise 0, 1/3, 1/2. Returns the largest S seen.
pub fn sweep() -> Result<Q, Fail> {
    let mut best = Q::zero();
    for m_axis in axes() {
        for p_axis in axes() {
            for noise in [qi(0), qr(1, 3), qr(1, 2)] {
                let e: Vec<GMat> = axis_projectors(&m_axis.0, &m_axis.1)?
                    .iter()
                    .map(|f| madd(&mscale(&gq(Q::one() - &noise), f), &mscale(&gq(&noise / qi(2)), &ident(2))))
                    .collect();
                let c = storage_certificate(&e, &axis_projectors(&p_axis.0, &p_axis.1)?)?;
                if c.average > best {
                    best = c.average;
                }
            }
        }
    }
    Ok(best)
}

// ---------------------------------------------------------------- cases
type ValidCase = (&'static str, fn() -> Result<bool, Fail>);
type RefusalCase = (&'static str, fn() -> Result<(), Fail>);

fn ket0() -> GVec {
    six("z+")
}
fn ket1() -> GVec {
    six("z-")
}
fn plus() -> GVec {
    six("x+")
}

fn valid_cases() -> Vec<ValidCase> {
    fn cleared_pair() -> Result<bool, Fail> {
        let (psi, phi) = (vecg(&[(5, 0), (0, 0)]), vecg(&[(3, 0), (4, 0)]));
        let (z, npsi, nphi) = (inner(&psi, &phi)?, inner(&psi, &psi)?, inner(&phi, &phi)?);
        // a Gram-preserving cloner with blank psi would need z * z = z * <psi, psi>
        Ok(z == g(15, 0)
            && npsi == g(25, 0)
            && nphi == g(25, 0)
            && z.mul(&z) != z.mul(&npsi)
            && z.norm() != &npsi.re * &nphi.re
            && transition(&psi, &phi)? == qr(9, 25)
            && obstruction(&psi, &phi)? == qr(144, 625))
    }
    fn census() -> Result<bool, Fail> {
        let ok = six_state_census()?;
        let mut pairs: Vec<Vec<&str>> = ok.iter().filter(|s| s.len() == 2).cloned().collect();
        pairs.sort();
        Ok(ok.len() == 10
            && ok.iter().map(|s| s.len()).max() == Some(2)
            && pairs == vec![vec!["x+", "x-"], vec!["y+", "y-"], vec!["z+", "z-"]])
    }
    fn defect() -> Result<bool, Fail> {
        let (completeness, d) = clone_sum_defect()?;
        Ok(completeness && d[0][3] == gq(qr(-1, 2)) && d[3][0] == gq(qr(-1, 2)))
    }
    fn z_storage() -> Result<bool, Fail> {
        let z = [density(&ket0())?, density(&ket1())?];
        let c = storage_certificate(&z, &z)?;
        Ok(c.survival == [qi(1), qi(1), half(), half()] && c.average == three_quarters() && c.slacks == [qi(0), qi(0)])
    }
    fn rotated() -> Result<bool, Fail> {
        let e = axis_projectors(&qr(3, 5), &qr(4, 5))?;
        let c = storage_certificate(&e, &e)?;
        Ok(c.survival == [qr(41, 50), qr(41, 50), qr(17, 25), qr(17, 25)]
            && c.average == three_quarters()
            && c.slacks == [qi(0), qi(0)])
    }
    fn refined() -> Result<bool, Fail> {
        let states = vec![density(&ket0())?, density(&ket1())?, density(&plus())?, density(&six("x-"))?];
        let mut e: Vec<GMat> = states.iter().map(|s| mscale(&gq(half()), s)).collect();
        e.push(zeros(2));
        let mut preps = states.clone();
        preps.push(states[2].clone());
        let c = storage_certificate(&e, &preps)?;
        Ok(c.survival == vec![three_quarters(); 4] && c.slacks == vec![qi(0); 5])
    }
    fn y_storage() -> Result<bool, Fail> {
        let y = [density(&six("y+"))?, density(&six("y-"))?];
        let c = storage_certificate(&y, &y)?;
        Ok(c.average == half() && c.gap == qr(1, 4) && c.slacks == [qi(1), qi(1)])
    }
    fn trivial() -> Result<bool, Fail> {
        let c = storage_certificate(&[ident(2)], &[density(&ket0())?])?;
        Ok(c.average == half() && c.slacks == [qi(2)])
    }
    fn identity_channel() -> Result<bool, Fail> {
        let mut total = Q::zero();
        for p in probes() {
            total += real_pair(&p, &p)?;
        }
        Ok((total / qi(4)).is_one())
    }
    fn unchecked_nonpositive() -> Result<bool, Fail> {
        // the effects of refuse_nonpositive_effect, scored without the positivity check
        let e = [herm(qi(1), qi(0), g(1, 0)), herm(qi(0), qi(1), g(-1, 0))];
        Ok(raw_average(&e, &[density(&plus())?, density(&six("x-"))?])?.is_one() && !psd2(&e[0]))
    }
    vec![
        ("obstruction_zero_plus", || Ok(obstruction(&ket0(), &plus())? == qr(1, 4))),
        ("obstruction_phase_pair", || Ok(obstruction(&plus(), &vecg(&[(0, 1), (0, 1)]))?.is_zero())),
        ("obstruction_orthogonal", || Ok(obstruction(&ket0(), &ket1())?.is_zero())),
        ("cleared_pair_50_34", cleared_pair),
        ("gram_witness_basis_clonable", || Ok(cloning_witness(&[ket0(), ket1()])?.is_none())),
        ("gram_witness_six_states", || {
            let family: Vec<GVec> = SIX_NAMES.iter().map(|s| six(s)).collect();
            Ok(cloning_witness(&family)? == Some((0, 2, qr(1, 2))))
        }),
        ("broadcasting_zero_plus_noncommuting", || {
            Ok(broadcasting_witness(&[density(&ket0())?, density(&plus())?])? == Some((0, 1)))
        }),
        ("broadcasting_commuting_pair", || Ok(broadcasting_witness(&[density(&ket0())?, density(&ket1())?])?.is_none())),
        ("cloning_fidelity_five_sixths", || Ok(cloning_fidelity(2, 1, 2)? == qr(5, 6))),
        ("cloning_fidelity_no_copy", || Ok(cloning_fidelity(2, 1, 1)?.is_one())),
        ("six_state_census_ten", census),
        ("clone_sum_defect_half", defect),
        ("z_storage_attains", z_storage),
        ("rotated_storage_attains", rotated),
        ("refined_letters_attain", refined),
        ("y_storage_margin", y_storage),
        ("ignore_input_storage", trivial),
        ("identity_channel_scores_one", identity_channel),
        ("sweep_never_exceeds", || Ok(sweep()? == three_quarters())),
        ("nonpositive_effect_would_score_one", unchecked_nonpositive),
    ]
}

fn refusal_cases() -> Vec<RefusalCase> {
    fn zp() -> GMat {
        herm(qi(1), qi(0), G::zero())
    }
    fn zm() -> GMat {
        herm(qi(0), qi(1), G::zero())
    }
    vec![
        // a nonpositive effect pair summing to I with |+>, |-> preparations would score S = 1
        ("refuse_nonpositive_effect", || {
            storage_certificate(
                &[herm(qi(1), qi(0), g(1, 0)), herm(qi(0), qi(1), g(-1, 0))],
                &[herm(half(), half(), gq(half())), herm(half(), half(), gq(-half()))],
            )
            .map(|_| ())
        }),
        ("refuse_effects_not_identity", || storage_certificate(&[ident(2), ident(2)], &[zp(), zm()]).map(|_| ())),
        ("refuse_preparation_trace_two", || {
            storage_certificate(&[zp(), zm()], &[herm(qi(2), qi(0), G::zero()), herm(qi(0), qi(2), G::zero())]).map(|_| ())
        }),
        ("refuse_nonpositive_preparation", || {
            storage_certificate(&[zp(), zm()], &[herm(qi(2), qi(-1), G::zero()), herm(qi(-1), qi(2), G::zero())]).map(|_| ())
        }),
        // definite X = Z = +1 letter: trace 1 but not positive
        ("refuse_fake_xz_letter", || {
            storage_certificate(&[zp(), zm()], &[herm(qi(1), qi(0), gq(half())), zm()]).map(|_| ())
        }),
        ("refuse_outcome_count", || storage_certificate(&[zp(), zm()], &[zp()]).map(|_| ())),
        ("refuse_non_hermitian", || {
            storage_certificate(&[vec![vec![g(1, 0), g(1, 0)], vec![g(0, 0), g(0, 0)]], zm()], &[zp(), zm()]).map(|_| ())
        }),
        ("refuse_zero_ray", || transition(&vecg(&[(0, 0), (0, 0)]), &vecg(&[(1, 0), (0, 0)])).map(|_| ())),
        ("refuse_empty_family", || cloning_witness(&[]).map(|_| ())),
        ("refuse_fidelity_parameters", || cloning_fidelity(1, 1, 2).map(|_| ())),
        ("refuse_irrational_axis", || axis_projectors(&half(), &half()).map(|_| ())),
    ]
}

#[derive(Clone, Debug)]
pub struct CaseRow {
    pub case: &'static str,
    /// "valid" or "refusal".
    pub kind: &'static str,
    pub ok: bool,
    pub detail: String,
}

pub fn run_cases() -> Vec<CaseRow> {
    let mut results = Vec::new();
    for (name, f) in valid_cases() {
        let (ok, detail) = match f() {
            Ok(true) => (true, "accepted".to_string()),
            Ok(false) => (false, "valid control returned the wrong value".to_string()),
            Err(Fail::Refusal(m)) => (false, format!("valid control refused: {m}")),
            Err(e) => (false, format!("valid control crashed: {}", e.describe())),
        };
        results.push(CaseRow { case: name, kind: "valid", ok, detail });
    }
    for (name, f) in refusal_cases() {
        let (ok, detail) = match f() {
            Ok(()) => (false, "adversarial control was accepted".to_string()),
            Err(Fail::Refusal(m)) => (true, format!("refused: {m}")),
            Err(e) => (false, format!("crashed instead of refusing: {}", e.describe())),
        };
        results.push(CaseRow { case: name, kind: "refusal", ok, detail });
    }
    results
}

pub fn main(args: &[String]) -> i32 {
    let json = match parse_json_flag("check_no_cloning_storage", args) {
        Ok(j) => j,
        Err(code) => return code,
    };
    let results = run_cases();
    if json {
        let rows = results.iter().map(|r| {
            J::obj([("case", J::s(r.case)), ("kind", J::s(r.kind)), ("ok", J::Bool(r.ok)), ("detail", J::s(r.detail.clone()))])
        });
        println!("{}", jsonw::dumps_indent(&J::arr(rows), 2));
    } else {
        for r in &results {
            println!("{} {:8} {}: {}", if r.ok { "OK  " } else { "FAIL" }, r.kind, r.case, r.detail);
        }
    }
    if results.iter().all(|r| r.ok) {
        0
    } else {
        1
    }
}
