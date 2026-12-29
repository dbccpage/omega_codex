//! Supplement republication review rules C01-C17 (PO-000 remediation). AuthorityEffect: None.
//!
//! Text checks over the Python files of a package's `code/` tree (archive
//! directories skipped). Each names one defect class a reviewer found by hand.

use super::text::{splitlines, strip};
use super::*;

const MODEL: &str = "MATHEMATICAL_MODEL";
const CODE: &str = "PYTHON_CODE";
const HYGIENE: &str = "CLAIM_HYGIENE";
const PACKAGING: &str = "PACKAGING";
const MAX_FINDINGS: usize = 50;

macro_rules! rule {
    ($id:literal, $name:literal, $cat:expr, $sev:ident, $desc:literal, $eval:ident) => {
        Rule {
            meta: Meta {
                id: $id,
                name: $name,
                category: $cat,
                severity: Severity::$sev,
                description: $desc,
            },
            evaluate: $eval,
        }
    };
}

pub static RULES: [Rule; 17] = [
    rule!("R_BOUND_PREMISE_SINGLE_SOURCE", "Bound Premise Single Source Discipline", MODEL, Blocker,
        "Open-system defect lower bound helpers must route through proved global curvature bounds (e.g. 6*Lambda_*^2 = 24*(g_v+G_v)^2) and must not expose freely weakenable curvature terms like 2*(g_v+G_v)^2.",
        c01),
    rule!("R_CORE_WITNESS_REPLAY", "Core Certificate Witness Replay Discipline", MODEL, Blocker,
        "Certificate verifiers must mathematically validate witness contents: they must reject empty witnesses, check non-negativity of norm fields, and verify that witness bounds satisfy claimed relations.",
        c02),
    rule!("R_CERTIFICATE_SUBCHECK_CONJUNCTION", "Certificate Subcheck Conjunction Discipline", CODE, Blocker,
        "Parent certificates must compute acceptance status as a strict boolean conjunction of all required subchecks (interval verification, root isolation, and numerical attainment).",
        c03),
    rule!("R_MODEL_BOUND_BENCHMARK", "Model-Bound Comparative Benchmark Discipline", MODEL, Blocker,
        "Comparative benchmarks must not emit hardcoded commutator cancellation flags ('exact_commutator_cancels = True') or apply higher-order remainder constants B_(k,m) as onset bounds without checking model geometry.",
        c04),
    rule!("R_STRICT_ZIP_DYNAMICS", "Strict Zip In Physical Dynamics Discipline", CODE, Blocker,
        "Pairing jump operators and dissipation rates in Lindblad generators or simulators must use strict=True or explicit length assertions to prevent silent truncation.",
        c05),
    rule!("R_LOWER_BOUND_NOT_ENCLOSURE", "Lower Bound Enclosure Promotion Discipline", HYGIENE, Major,
        "Propagating parameter uncertainties on a one-sided lower bound must not collapse to [bound, bound] with zero uncertainty, which falsely implies an exact enclosure.",
        c06),
    rule!("R_QUANTUM_CARRIER_ADMISSION", "Quantum Carrier and Report Admission Discipline", MODEL, Major,
        "Quantum carrier and distance validators must check finiteness (no NaNs), require non-empty matching coordinate sets, and enforce physical trace-norm caps (<= 2) on difference states.",
        c07),
    rule!("R_CALIBRATION_FIELD_COMPLETENESS", "Calibration Field Completeness Discipline", MODEL, Major,
        "Calibration certificate checkers must recompute mean circulation from raw cochains and enforce fixed authority metadata (authority_effect == 'None').",
        c08),
    rule!("R_EXACT_MATRIX_BOUNDS", "Exact Matrix Coordinate Validation Discipline", CODE, Major,
        "Exact matrix classes implementing item assignment or submatrix extraction must validate coordinate bounds against matrix dimensions, preventing silent entry aliasing.",
        c09),
    rule!("R_LOWEST_SUPPORTED_DEPENDENCY", "Lowest Supported Dependency Discipline", PACKAGING, Major,
        "APIs used in code must be compatible with the minimum versions declared in pyproject.toml. For example, calling np.trapezoid when numpy minimum is < 2.0.0 without fallback is prohibited.",
        c10),
    rule!("R_EXACT_SCALAR_WHITELIST", "Exact Scalar Whitelist Discipline", CODE, Major,
        "Exact arithmetic, quotient, and calibration modules must explicitly reject binary floats (float, np.floating) rather than silently stringifying them into Fractions.",
        c11),
    rule!("R_OBSERVER_WITNESS_INTEGRITY", "Observer Witness Integrity Discipline", MODEL, Blocker,
        "Observer certificates and tallies must recheck primitive models, domain coverage, and passivity inequalities (observed_J <= watched_raw <= raw_I), and reject negative tallies or ranks rather than relying on unverified boolean flags.",
        c12),
    rule!("R_FINITE_FAMILY_CONTRACT", "Finite Family Contract Discipline", MODEL, Blocker,
        "Finite-family certificates and member classes must validate positive integer cardinalities (rejecting fractional counts and booleans), require non-empty member bounds on acceptance, and verify bound arithmetic against declared premises.",
        c13),
    rule!("R_CAPABILITY_INVARIANT_PRESERVATION", "Capability Invariant Preservation Discipline", CODE, Blocker,
        "Admitted complex capabilities must enforce exact differential nilpotency (d1 * d0 == 0), ensure differential immutability, and validate capability instance types at consumers.",
        c14),
    rule!("R_DERIVATIVE_NORM_ADMISSION", "Derivative Norm Admission Discipline", MODEL, Blocker,
        "Numerical derivative and defect certificates must validate generator strengths, measured norms, and tolerances as finite nonnegative reals, rejecting NaNs and negative values.",
        c15),
    rule!("R_ARTIFACT_OUTPUT_SEPARATION", "Artifact Output Separation Discipline", PACKAGING, Blocker,
        "Artifact bundle writers must reject path collisions between certificate and manifest outputs, and prevent overwriting read-only input sources or publication archives.",
        c16),
    rule!("R_DUAL_CASE_FACTORIZATION", "Dual Case Factorization Discipline", MODEL, Major,
        "Authorization boundary and report-level deciders must distinguish obstruction from factorization, reporting factors=True when the fiber does not split valid (e.g. identity reports).",
        c17),
];

type R = Result<Outcome, RuleRefusal>;

/// Python files under `code/`, skipping archive directories.
fn code_files(ctx: &Package) -> Vec<&String> {
    ctx.list_paths()
        .iter()
        .filter(|p| p.starts_with("code/") && p.ends_with(".py"))
        .filter(|p| {
            !text::parts(p).iter().any(|part| {
                matches!(
                    part.to_lowercase().as_str(),
                    "archive" | "archives" | "_archive"
                )
            })
        })
        .collect()
}

fn done(mut findings: Vec<Finding>) -> R {
    findings.truncate(MAX_FINDINGS);
    Ok(verdict(findings, no_details()))
}

/// Non-comment stripped lines with their 1-based numbers.
fn code_lines(content: &str) -> Vec<(usize, &str)> {
    splitlines(content)
        .into_iter()
        .enumerate()
        .map(|(i, l)| (i + 1, strip(l)))
        .filter(|(_, l)| !l.starts_with('#'))
        .collect()
}

text::re!(
    weakened,
    r"2\s*\*\s*\(\s*(?:g_v|gv|g)\s*\+\s*(?:G_v|Gv|G)\s*\)\s*\*\*\s*2\s*\*\s*t\s*\*\*\s*2"
);

fn c01(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        let content = ctx.read_text(path);
        for (n, line) in code_lines(&content) {
            if weakened().is_match(line) && !line.contains("6 *") && !line.contains("24 *") {
                out.push(
                    Finding::new(m, format!("Unproved weakened curvature term '2*(g_v+G_v)^2*t^2' found on line {n} in '{path}'. Proved bound requires 6*Lambda_*^2 = 24*(g_v+G_v)^2."))
                        .at(path.as_str())
                        .line(n)
                        .fix("Route lower-bound calculation to proved global bound 24*(g_v+G_v)^2*t^2."),
                );
            }
        }
    }
    done(out)
}

fn c02(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        if !path.contains("verify_certificate") && !path.contains("verify_finite") {
            continue;
        }
        let c = ctx.read_text(path);
        if (c.contains("isinstance(witness, dict)") || c.contains("isinstance(w, dict)"))
            && !c.contains("not witness")
            && !c.contains("len(witness) == 0")
            && !c.contains("not w")
        {
            out.push(
                Finding::new(m, format!("Certificate verifier '{path}' does not check for empty witness dictionaries."))
                    .at(path.as_str())
                    .fix("Require witness to be non-empty and validate required identity fields."),
            );
        }
        if c.contains("raw_I")
            && ![
                "raw_I < 0",
                "raw_val < 0",
                "val_str) < 0",
                "float(val_str) < 0.0",
                "raw_I must be non-negative",
            ]
            .iter()
            .any(|p| c.contains(p))
        {
            out.push(
                Finding::new(m, format!("Certificate verifier '{path}' processes 'raw_I' without non-negativity guard."))
                    .at(path.as_str())
                    .fix("Add explicit check: if raw_I < 0: errors.append('negative norm')."),
            );
        }
    }
    done(out)
}

text::re!(
    unconditional_proved,
    r#"["']universal_lower_bound_proved["']\s*:\s*True\b"#
);

fn c03(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        let content = ctx.read_text(path);
        let lines = splitlines(&content);
        for (n, line) in code_lines(&content) {
            if unconditional_proved().is_match(line) {
                let joined = lines[n.saturating_sub(6)..(n + 6).min(lines.len())].join("\n");
                if !joined.contains("is_interval_verified")
                    && !joined.contains("proof.get")
                    && !joined.contains("proof[")
                {
                    out.push(
                        Finding::new(m, format!("Unconditional 'universal_lower_bound_proved: True' on line {n} in '{path}' without checking interval and sub-root status."))
                            .at(path.as_str())
                            .line(n)
                            .fix("Make universal_lower_bound_proved conditional on proof status and interval check."),
                    );
                }
            }
        }
    }
    done(out)
}

text::re!(
    commutator_cancels,
    r#"["']exact_commutator_cancels["']\s*:\s*True\b"#
);

fn c04(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        let content = ctx.read_text(path);
        for (n, line) in code_lines(&content) {
            if commutator_cancels().is_match(line) {
                out.push(
                    Finding::new(m, format!("Hardcoded 'exact_commutator_cancels = True' found on line {n} in '{path}'. Commutator cancellation must be computed from the Hamiltonian."))
                        .at(path.as_str())
                        .line(n)
                        .fix("Dynamically compute commutator cancellation based on model couplings and state."),
                );
            }
        }
    }
    done(out)
}

text::re!(
    loose_zip,
    r"zip\s*\(\s*(?:jumps|jump_ops|L_list|operators)\s*,\s*(?:rates|gamma|gammas)\b"
);

fn c05(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        let content = ctx.read_text(path);
        for (n, line) in code_lines(&content) {
            if loose_zip().is_match(line) && !line.contains("strict=True") {
                out.push(
                    Finding::new(m, format!("Non-strict zip across jump operators and rates on line {n} in '{path}'. Mismatched lists silently drop dissipative channels."))
                        .at(path.as_str())
                        .line(n)
                        .fix("Add strict=True to zip(jumps, rates) or explicitly assert len(jumps) == len(rates)."),
                );
            }
        }
    }
    done(out)
}

text::re!(upper_from_base, r"upper\s*=\s*base_bound\s*\+");

fn c06(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        let content = ctx.read_text(path);
        if !content.contains("propagate_parameter_uncertainties") {
            continue;
        }
        for (n, line) in code_lines(&content) {
            if upper_from_base().is_match(line) && !content.contains("max_val") {
                out.push(
                    Finding::new(m, format!("Uncertainty propagation on line {n} in '{path}' centers upper bound on base_bound, allowing zero uncertainty to collapse lower bound into an enclosure."))
                        .at(path.as_str())
                        .line(n)
                        .fix("Set upper bound to physical cap (e.g. 2.0) unless two-sided interval is supplied."),
                );
            }
        }
    }
    done(out)
}

fn c07(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        let c = ctx.read_text(path);
        if c.contains("def verify_state_validity") && !c.contains("np.isfinite") {
            out.push(
                Finding::new(m, format!("verify_state_validity in '{path}' does not check np.isfinite on state matrix."))
                    .at(path.as_str())
                    .fix("Add np.all(np.isfinite(state)) to state validation."),
            );
        }
        if c.contains("evaluate_difference_set_conditioning")
            && !c.contains("2.0")
            && c.contains("trace_norm")
        {
            out.push(
                Finding::new(m, format!("evaluate_difference_set_conditioning in '{path}' does not enforce trace-norm cap <= 2."))
                    .at(path.as_str())
                    .fix("Enforce trace_norm <= 2.0 on difference state validity."),
            );
        }
    }
    done(out)
}

text::re!(
    authority_check,
    r#"authority_effect\s*(?:==|!=)\s*["']None["']"#
);

fn c08(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        let c = ctx.read_text(path);
        if !(c.contains("CalibrationQuotientCertificate") && c.contains("def verify")) {
            continue;
        }
        if c.contains("mean_circulation") && !c.contains("expected_mean") {
            out.push(
                Finding::new(m, format!("Calibration checker in '{path}' accepts certificate without recomputing mean_circulation."))
                    .at(path.as_str())
                    .fix("Recompute expected mean from cochain and assert self.mean_circulation == expected_mean."),
            );
        }
        if c.contains("authority_effect") && !authority_check().is_match(&c) {
            out.push(
                Finding::new(m, format!("Calibration checker in '{path}' does not enforce authority_effect == 'None'."))
                    .at(path.as_str())
                    .fix("Add check that authority_effect == 'None'."),
            );
        }
    }
    done(out)
}

fn c09(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        let content = ctx.read_text(path);
        if !(content.contains("class Matrix") && content.contains("def __setitem__")) {
            continue;
        }
        let lines = splitlines(&content);
        for (n, line) in code_lines(&content) {
            if line.contains("self.elements[r * self.cols + c]") {
                let window = lines[n.saturating_sub(8)..n].join("\n");
                if !window.contains("IndexError") && !window.contains("< 0") {
                    out.push(
                        Finding::new(m, format!("Matrix.__setitem__ in '{path}' flattens coordinates on line {n} without checking row/column bounds, allowing coordinate aliasing."))
                            .at(path.as_str())
                            .line(n)
                            .fix("Raise IndexError when r < 0 or r >= self.rows or c < 0 or c >= self.cols."),
                    );
                }
            }
        }
    }
    done(out)
}

text::re!(numpy_min_1x, r"numpy\s*>=\s*1\.");
text::re!(
    trapezoid_call,
    r"\bnp\.trapezoid\s*\(|\bnumpy\.trapezoid\s*\("
);

fn c10(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let pyproject = if ctx.has_file("pyproject.toml") {
        ctx.read_text("pyproject.toml")
    } else {
        String::new()
    };
    let mut out = Vec::new();
    if numpy_min_1x().is_match(&pyproject) {
        for path in code_files(ctx) {
            let content = ctx.read_text(path);
            for (n, line) in code_lines(&content) {
                if trapezoid_call().is_match(line)
                    && !line.contains("getattr")
                    && !content.contains("trapz")
                {
                    out.push(
                        Finding::new(m, format!("Direct call to 'np.trapezoid' on line {n} in '{path}' requires NumPy 2.0+, but pyproject.toml advertises NumPy 1.x support."))
                            .at(path.as_str())
                            .line(n)
                            .fix("Use compatibility fallback: getattr(np, 'trapezoid', getattr(np, 'trapz', None))"),
                    );
                }
            }
        }
    }
    done(out)
}

fn c11(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        let c = ctx.read_text(path);
        if c.contains("Fraction(str(")
            && !c.contains("np.floating")
            && !c.contains("numpy.floating")
        {
            out.push(
                Finding::new(m, format!("Stringified Fraction coercion in '{path}' does not explicitly reject NumPy floating types (np.floating), allowing silent stringification of binary floats."))
                    .at(path.as_str())
                    .fix("Add check: if isinstance(val, (float, np.floating)): raise TypeError(...)."),
            );
        }
    }
    done(out)
}

fn c12(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        if !path.contains("observer") {
            continue;
        }
        let c = ctx.read_text(path);
        if c.contains("class PassivityCertificate")
            && (!c.contains("row.observed_J <= row.watched_raw_tally")
                || !c.contains("row.watched_raw_tally <= row.raw_I"))
        {
            out.push(
                Finding::new(m, format!("PassivityCertificate in '{path}' does not mathematically verify observed_J <= watched_raw_tally <= raw_I inequalities."))
                    .at(path.as_str())
                    .fix("Add explicit arithmetic inequality checks between observed_J, watched_raw_tally, and raw_I."),
            );
        }
        if c.contains("class ObserverTallies")
            && (!c.contains("self.I < 0") || !c.contains("self.Lambda < 0"))
        {
            out.push(
                Finding::new(m, format!("ObserverTallies in '{path}' does not check non-negativity of defect tallies (I >= 0, Lambda >= 0)."))
                    .at(path.as_str())
                    .fix("Check self.I >= 0, self.Lambda >= 0, and all J values >= 0 in ObserverTallies.verify()."),
            );
        }
        if c.contains("class JointInjectivityCertificate")
            && !c.contains("r < 0")
            && !c.contains("rank < 0")
            && !c.contains("v < 0")
        {
            out.push(
                Finding::new(m, format!("JointInjectivityCertificate in '{path}' does not reject negative combined ranks."))
                    .at(path.as_str())
                    .fix("Ensure edgewise_combined_rank values are non-negative integers."),
            );
        }
    }
    done(out)
}

fn c13(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        if !path.contains("family_bound") {
            continue;
        }
        let c = ctx.read_text(path);
        if c.contains("class FiniteFamilyMember")
            && !c.contains("isinstance(site_count, int)")
            && !c.contains("isinstance(self.site_count, int)")
        {
            out.push(
                Finding::new(m, format!("FiniteFamilyMember in '{path}' does not enforce integer type for site_count."))
                    .at(path.as_str())
                    .fix("Validate isinstance(site_count, int) and site_count > 0."),
            );
        }
        if c.contains("class UniformFamilyBoundCertificate")
            && !c.contains("not self.member_bounds")
        {
            out.push(
                Finding::new(m, format!("UniformFamilyBoundCertificate in '{path}' does not verify that accepted certificates have non-empty member_bounds."))
                    .at(path.as_str())
                    .fix("In verify(), require bool(self.member_bounds) when self.accepted is True."),
            );
        }
    }
    done(out)
}

fn c14(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        if !path.contains("cochain_presentation") {
            continue;
        }
        let c = ctx.read_text(path);
        if (c.contains("class AdmittedComplex") || c.contains("class AdmittedComplexV1"))
            && !c.contains("d1 * d0")
            && !c.contains("d1 @ d0")
            && !c.contains("d1._data")
        {
            out.push(
                Finding::new(m, format!("AdmittedComplex in '{path}' does not enforce differential nilpotency d1 * d0 == 0."))
                    .at(path.as_str())
                    .fix("Validate that d1 * d0 is exactly zero during admission and consumer usage."),
            );
        }
        if c.contains("def induce(")
            && !c.contains("isinstance(capability, AdmittedComplexV1)")
            && !c.contains("isinstance(capability, AdmittedComplex")
        {
            out.push(
                Finding::new(m, format!("induce() in '{path}' accepts arbitrary capability objects without type validation."))
                    .at(path.as_str())
                    .fix("Validate isinstance(capability, AdmittedComplexV1) in induce()."),
            );
        }
    }
    done(out)
}

fn c15(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        if !path.contains("short_time_defect_numerical_certificate") {
            continue;
        }
        let c = ctx.read_text(path);
        if c.contains("class SecondDerivativeBoundCertificate")
            && !c.contains("math.isnan")
            && !c.contains("np.isnan")
            && !c.contains("isfinite")
        {
            out.push(
                Finding::new(m, format!("SecondDerivativeBoundCertificate in '{path}' does not check for NaNs or non-finite norms."))
                    .at(path.as_str())
                    .fix("Validate that g, atol, and all measured norms are finite nonnegative reals."),
            );
        }
    }
    done(out)
}

fn c16(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        if !path.contains("artifact_bundle") {
            continue;
        }
        let c = ctx.read_text(path);
        if c.contains("def write_artifact_bundle")
            && !c.contains("cert_path == manifest_path")
            && !c.contains("certificate_path == manifest_path")
            && !c.contains(".resolve()")
        {
            out.push(
                Finding::new(m, format!("write_artifact_bundle in '{path}' does not check for certificate and manifest path aliasing."))
                    .at(path.as_str())
                    .fix("Resolve paths and check that certificate_path != manifest_path before writing."),
            );
        }
    }
    done(out)
}

fn c17(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut out = Vec::new();
    for path in code_files(ctx) {
        if !path.contains("authorization_boundary") {
            continue;
        }
        let c = ctx.read_text(path);
        if c.contains("def no_report_decision")
            && !c.contains("factors=True")
            && !c.contains("BoundaryResult(True")
        {
            out.push(
                Finding::new(m, format!("no_report_decision in '{path}' does not return factors=True when fiber does not split valid."))
                    .at(path.as_str())
                    .fix("Return BoundaryResult(True, ...) when fiber_splits_valid is False."),
            );
        }
    }
    done(out)
}
