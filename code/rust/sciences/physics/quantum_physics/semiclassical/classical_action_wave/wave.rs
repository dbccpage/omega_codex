//! The three doubled residuals of the classical-action wave construction, computed exactly
//! over [`Poly`], and the validation of a presentation before any verdict.
//!
//! Source: Lohmiller and Slotine, "On computing quantum waves exactly from classical action",
//! Proc. R. Soc. A 482: 20250413 (2026), doi:10.1098/rspa.2025.0413, Lemma 3.1 and Theorem 3.2
//! (version read: the published article as recorded in dag/derivations/evidence/classical_action_wave), in the
//! doubled conventions of fm/lean/Math/Analysis/ClassicalActionWave.lean and of the residuals() helper in
//! dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py:
//!
//! * `S = 2 i hbar psi_t + hbar^2/m Lap psi - 2 V psi` with `psi = a exp(i phi/hbar)`,
//!   twice the Schroedinger residual;
//! * `H = 2 phi_t + |grad phi|^2/m + 2 V`, twice the Hamilton-Jacobi residual;
//! * `C = (a^2)_t + div(a^2 grad phi)/m`, the continuity residual of `rho = a^2`.
//!
//! The factor `E = exp(i phi/hbar)` is divided out analytically (`D E = (i/hbar) D phi E`),
//! so the engine returns `S/E`, which is a Laurent polynomial in the generators and in `i`.
//!
//! A [`Presentation`] is a mutable draft. [`Presentation::build`] validates it and returns a
//! [`ValidatedPresentation`] with private fields and fixed limits; `residuals` and the zero test
//! are available only on the validated type. Every intermediate polynomial is bounded by the
//! term limit fixed at build.

pub use crate::laurent::{EvalError, PresentationError};
use crate::laurent::{is_identifier, Derivations, Poly, Rewrites, Verdict};
use num_rational::BigRational;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// A rational assignment of generators and variables.
pub type Assignment = BTreeMap<String, BigRational>;

/// A presentation draft: coordinate names, a derivation table and rewrite relations.
/// The time variable is always named `t`.
///
/// Admission E-PRES: the presentation (generators, derivations, relations) stands for a
/// real function; that it is realized by the intended function is supplied, not proved here.
#[derive(Clone, Debug)]
pub struct Presentation {
    coords: Vec<String>,
    derivs: Derivations,
    rewrites: Rewrites,
}

impl Presentation {
    /// A draft with the given coordinates declared (D_v v = 1, zero in the other variables)
    /// and the relation `i^2 -> -1`. Errors: DuplicateCoordinate, ReservedName (`i` and `t`),
    /// InvalidName (not an ASCII identifier `[A-Za-z][A-Za-z0-9_]*`). Because every name is an
    /// identifier, no name needs escaping in the output rows.
    pub fn new(coords: &[&str]) -> Result<Presentation, PresentationError> {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        for c in coords {
            check_name(c)?;
            if matches!(*c, "i" | "t") {
                return Err(PresentationError::ReservedName { name: (*c).to_string() });
            }
            if !seen.insert(c) {
                return Err(PresentationError::DuplicateCoordinate { name: (*c).to_string() });
            }
        }
        let mut rewrites = Rewrites::new();
        rewrites.rule(&[("i", 2)], Poly::int(-1))?;
        let mut pres = Presentation {
            coords: coords.iter().map(|s| s.to_string()).collect(),
            derivs: Derivations::new(),
            rewrites,
        };
        for c in coords {
            pres.declare_unchecked(c, &[(c, Poly::one())]);
        }
        Ok(pres)
    }

    /// The coordinate names.
    pub fn coords(&self) -> &[String] {
        &self.coords
    }

    /// The derivation table (read only).
    pub fn derivs(&self) -> &Derivations {
        &self.derivs
    }

    /// The rewrite system (read only).
    pub fn rewrites(&self) -> &Rewrites {
        &self.rewrites
    }

    /// Set the term limit of both the derivation table and the rewrite system.
    pub fn set_term_limit(&mut self, limit: usize) {
        self.derivs.set_term_limit(limit);
        self.rewrites.set_term_limit(limit);
    }

    /// Set only the term limit of the derivation table.
    pub fn set_derivative_term_limit(&mut self, limit: usize) {
        self.derivs.set_term_limit(limit);
    }

    /// Set only the term limit of the rewrite system.
    pub fn set_rewrite_term_limit(&mut self, limit: usize) {
        self.rewrites.set_term_limit(limit);
    }

    /// Set the step limit of the rewrite system.
    pub fn set_step_limit(&mut self, limit: usize) {
        self.rewrites.set_step_limit(limit);
    }

    /// Declare `t` as a generator with D_t t = 1 (and zero in the coordinates).
    pub fn with_time_generator(mut self) -> Presentation {
        self.declare_unchecked("t", &[("t", Poly::one())]);
        self
    }

    /// Declare a generator: the listed derivatives are stored and every other variable gets an
    /// explicit zero entry, so a forgotten generator is detected by [`Presentation::build`].
    /// Errors: InvalidName (not an ASCII identifier), ReservedName (`i`, and `t`, which is
    /// declared only by [`Presentation::with_time_generator`], and built-in coordinates).
    /// Unknown or repeated derivative variables reject the entire declaration.
    pub fn declare(&mut self, generator: &str, entries: &[(&str, Poly)]) -> Result<(), PresentationError> {
        check_name(generator)?;
        if matches!(generator, "i" | "t") || self.coords.iter().any(|c| c == generator) {
            return Err(PresentationError::ReservedName { name: generator.to_string() });
        }
        let variables = self.variables();
        let mut seen = BTreeSet::new();
        for &(var, _) in entries {
            if !variables.iter().any(|v| v == var) {
                return Err(PresentationError::NoSuchDerivative { generator: generator.into(), var: var.into() });
            }
            if !seen.insert(var) {
                return Err(PresentationError::DuplicateDerivative { generator: generator.into(), var: var.into() });
            }
        }
        self.declare_unchecked(generator, entries);
        Ok(())
    }

    fn declare_unchecked(&mut self, generator: &str, entries: &[(&str, Poly)]) {
        for v in self.variables() {
            let value = entries
                .iter()
                .find(|(var, _)| *var == v)
                .map(|(_, p)| p.clone())
                .unwrap_or_else(Poly::zero);
            self.derivs.set(generator, &v, value);
        }
    }

    /// Declare constants (generators with zero derivative in every variable).
    /// Errors as for [`Presentation::declare`]; the names before the first bad one stay declared.
    pub fn constants(&mut self, names: &[&str]) -> Result<(), PresentationError> {
        for n in names {
            self.declare(n, &[])?;
        }
        Ok(())
    }

    /// Add the rewrite rule `lhs -> rhs`.
    pub fn add_rule(&mut self, lhs: &[(&str, i64)], rhs: Poly) -> Result<(), PresentationError> {
        self.rewrites.rule(lhs, rhs)
    }

    /// Remove rule `index`.
    pub fn remove_rule(&mut self, index: usize) -> Result<(), PresentationError> {
        self.rewrites.remove_rule(index).map(|_| ())
    }

    /// Replace the right side of rule `index`.
    pub fn replace_rule_rhs(&mut self, index: usize, rhs: Poly) -> Result<(), PresentationError> {
        self.rewrites.replace_rhs(index, rhs)
    }

    /// The stored derivative entry, if any.
    pub fn derivative(&self, generator: &str, var: &str) -> Option<&Poly> {
        self.derivs.get(generator, var)
    }

    /// Overwrite one derivative entry (a draft edit; checked again at build).
    pub fn set_derivative(&mut self, generator: &str, var: &str, value: Poly) {
        self.derivs.set(generator, var, value);
    }

    /// The variables of differentiation: the coordinates and `t`.
    pub fn variables(&self) -> Vec<String> {
        let mut v = self.coords.clone();
        v.push("t".to_string());
        v
    }

    /// Rule `i` has an edge to rule `j` when a monomial of the right side of `i` matches the
    /// left side of `j`. The rule set must have no cycle, self-edges included.
    ///
    /// This only rejects obvious loops. It is not a termination proof: the single rule
    /// `x y -> x^2 + y^2` passes it, and rewriting `x^2 y^2` never ends. The step limit and the
    /// work budget of the rewrite system are what stop such a rewrite (with a typed outcome).
    pub fn check_rule_order(&self) -> Result<(), PresentationError> {
        let rules = self.rewrites.rules();
        let mut edges: Vec<(usize, usize)> = Vec::new();
        for (i, ri) in rules.iter().enumerate() {
            for (j, rj) in rules.iter().enumerate() {
                if ri.rhs().monomials().any(|m| Rewrites::matches(rj, m)) {
                    edges.push((i, j));
                }
            }
        }
        if let Some(&(i, j)) = edges.iter().find(|(i, j)| i == j) {
            return Err(PresentationError::RuleCycle { from: i, to: j });
        }
        // Kahn's algorithm: repeatedly remove rules with no incoming edge from a remaining rule.
        let mut alive: BTreeSet<usize> = (0..rules.len()).collect();
        loop {
            let removable: Vec<usize> = alive
                .iter()
                .copied()
                .filter(|j| !edges.iter().any(|(i, k)| k == j && alive.contains(i)))
                .collect();
            if removable.is_empty() {
                break;
            }
            for j in removable {
                alive.remove(&j);
            }
        }
        match edges.iter().find(|(i, j)| alive.contains(i) && alive.contains(j)) {
            Some(&(from, to)) => Err(PresentationError::RuleCycle { from, to }),
            None => Ok(()),
        }
    }

    /// Validate the draft and return the validated presentation. It requires: every generator
    /// used by the functions `polys`, the rules or the table values is declared; no polynomial is
    /// poisoned or above the term limit; every declared generator has an explicit derivative
    /// for every variable; the point assigns every used generator, `m`, `hbar` and every
    /// variable; the point satisfies every rule; the rules have no obvious loop (checked first,
    /// because the next check rewrites); and the derivative of every rule's difference reduces
    /// to zero for every variable (a limit hit there is reported as ResourceLimit or Overflow,
    /// not as an incompatibility). The generators of `a`, `phi` and `V` must be declared. The generator
    /// `i` is the built-in imaginary unit and is exempt. Names are checked first: every coordinate
    /// and every declared generator is an ASCII identifier, no coordinate repeats or is `i` or
    /// `t`, and no generator is `i` (edits through `set_derivative` are covered).
    pub fn build(
        self,
        polys: &[(&str, &Poly)],
        point: &Assignment,
    ) -> Result<ValidatedPresentation, PresentationError> {
        check_names(&self)?;
        let used = collect_used(&self, polys)?;
        check_table_complete(&self)?;
        check_coordinate_derivatives(&self)?;
        check_point_complete(&self, &used, point)?;
        check_rules_at_point(&self, point)?;
        // The loop check runs before the compatibility check: the compatibility check rewrites
        // with the rules, and a rule set with a loop can make that rewriting run to its limits.
        self.check_rule_order()?;
        check_rule_compatibility(&self)?;
        Ok(ValidatedPresentation { pres: self })
    }
}

fn check_name(name: &str) -> Result<(), PresentationError> {
    if is_identifier(name) {
        Ok(())
    } else {
        Err(PresentationError::InvalidName { name: name.to_string() })
    }
}

fn check_names(pres: &Presentation) -> Result<(), PresentationError> {
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    for c in &pres.coords {
        check_name(c)?;
        if c == "i" || c == "t" {
            return Err(PresentationError::ReservedName { name: c.clone() });
        }
        if !seen.insert(c) {
            return Err(PresentationError::DuplicateCoordinate { name: c.clone() });
        }
    }
    for g in pres.derivs.declared_generators() {
        check_name(&g)?;
        if g == "i" {
            return Err(PresentationError::ReservedName { name: g });
        }
    }
    Ok(())
}

fn check_poly(
    pres: &Presentation,
    declared: &BTreeSet<String>,
    p: &Poly,
    place: String,
    used: &mut BTreeSet<String>,
) -> Result<(), PresentationError> {
    if let Some(e) = p.poison_error() {
        return Err(e);
    }
    if p.len() > pres.derivs.term_limit() {
        return Err(PresentationError::ResourceLimit);
    }
    for g in p.generators() {
        if !declared.contains(&g) {
            return Err(PresentationError::UnknownGenerator { generator: g, place });
        }
        used.insert(g);
    }
    Ok(())
}

fn collect_used(pres: &Presentation, polys: &[(&str, &Poly)]) -> Result<BTreeSet<String>, PresentationError> {
    let declared = pres.derivs.declared_generators();
    let mut used: BTreeSet<String> = ["m".to_string(), "hbar".to_string()].into_iter().collect();
    for (name, p) in polys {
        check_poly(pres, &declared, p, format!("function_{}", name), &mut used)?;
    }
    for (idx, r) in pres.rewrites.rules().iter().enumerate() {
        let lhs = Poly::term(r.lhs().clone(), BigRational::one());
        check_poly(pres, &declared, &lhs, format!("rule_{}_lhs", idx), &mut used)?;
        check_poly(pres, &declared, r.rhs(), format!("rule_{}_rhs", idx), &mut used)?;
    }
    for (g, v, value) in pres.derivs.entries() {
        check_poly(pres, &declared, value, format!("derivative_{}_{}", g, v), &mut used)?;
    }
    Ok(used)
}

fn check_table_complete(pres: &Presentation) -> Result<(), PresentationError> {
    let variables = pres.variables();
    for g in &pres.derivs.declared_generators() {
        if let Some(v) = variables.iter().find(|v| pres.derivs.get(g, v).is_none()) {
            return Err(PresentationError::MissingDerivative { generator: g.clone(), var: v.clone() });
        }
    }
    Ok(())
}

fn check_coordinate_derivatives(pres: &Presentation) -> Result<(), PresentationError> {
    let variables = pres.variables();
    for (generator, var, value) in pres.derivs.entries() {
        if !variables.contains(var) {
            return Err(PresentationError::NoSuchDerivative { generator: generator.clone(), var: var.clone() });
        }
        if variables.contains(generator) {
            let expected = if generator == var { Poly::one() } else { Poly::zero() };
            if *value != expected {
                return Err(PresentationError::CoordinateDerivative { generator: generator.clone(), var: var.clone() });
            }
        }
    }
    Ok(())
}

fn check_point_complete(
    pres: &Presentation,
    used: &BTreeSet<String>,
    point: &Assignment,
) -> Result<(), PresentationError> {
    let variables = pres.variables();
    match used.iter().chain(variables.iter()).find(|n| !point.contains_key(*n)) {
        Some(name) => Err(PresentationError::IncompletePoint { name: name.clone() }),
        None => Ok(()),
    }
}

fn check_rules_at_point(pres: &Presentation, point: &Assignment) -> Result<(), PresentationError> {
    for (idx, r) in pres.rewrites.rules().iter().enumerate() {
        match r.defect().eval_complex(point) {
            Ok((re, im)) if re.is_zero() && im.is_zero() => {}
            Ok(_) => return Err(PresentationError::PointViolatesRule { rule: idx }),
            Err(EvalError::Unassigned(name)) => return Err(PresentationError::IncompletePoint { name }),
            Err(_) => return Err(PresentationError::PointNotEvaluable { rule: idx }),
        }
    }
    Ok(())
}

fn check_rule_compatibility(pres: &Presentation) -> Result<(), PresentationError> {
    for (idx, r) in pres.rewrites.rules().iter().enumerate() {
        let defect = r.defect();
        for var in pres.variables() {
            let d = pres.derivs.d(&defect, &var)?;
            match pres.rewrites.decide(&d) {
                Verdict::Zero => {}
                Verdict::NotReducedToZero(_) => return Err(PresentationError::RuleIncompatible { rule: idx, var }),
                Verdict::Undecided | Verdict::ResourceLimit => return Err(PresentationError::ResourceLimit),
                Verdict::Overflow => return Err(PresentationError::Overflow),
            }
        }
    }
    Ok(())
}

/// A presentation that passed [`Presentation::build`]: complete derivation table, rules that
/// hold at the point and are compatible with the derivations, limits fixed. Its fields are
/// private; it can be read and used but not edited (use [`ValidatedPresentation::to_draft`]
/// to edit a copy and build again).
#[derive(Clone, Debug)]
pub struct ValidatedPresentation {
    pres: Presentation,
}

impl ValidatedPresentation {
    /// The coordinate names.
    pub fn coords(&self) -> &[String] {
        self.pres.coords()
    }

    /// The variables of differentiation.
    pub fn variables(&self) -> Vec<String> {
        self.pres.variables()
    }

    /// The derivation table (read only).
    pub fn derivs(&self) -> &Derivations {
        &self.pres.derivs
    }

    /// The rewrite system (read only).
    pub fn rewrites(&self) -> &Rewrites {
        &self.pres.rewrites
    }

    /// A copy of the draft, for editing and building again.
    pub fn to_draft(&self) -> Presentation {
        self.pres.clone()
    }

    /// Typed zero test of a polynomial under the rewrite relations.
    pub fn decide(&self, p: &Poly) -> Verdict {
        self.pres.rewrites.decide(p)
    }

    /// Derivative with respect to a variable.
    pub fn d(&self, p: &Poly, var: &str) -> Result<Poly, PresentationError> {
        self.pres.derivs.d(p, var)
    }

    fn limit(&self) -> usize {
        self.pres.derivs.term_limit()
    }

    fn sum_within(&self, items: Vec<Poly>) -> Result<Poly, PresentationError> {
        let mut out = Poly::zero();
        for p in items {
            out = out.add_within(&p, self.limit())?;
        }
        Ok(out)
    }

    fn mul(&self, a: &Poly, b: &Poly) -> Result<Poly, PresentationError> {
        a.mul_within(b, self.limit())
    }

    /// Laplacian over the coordinates.
    pub fn laplacian(&self, f: &Poly) -> Result<Poly, PresentationError> {
        let mut parts = Vec::new();
        for c in self.coords() {
            parts.push(self.d(&self.d(f, c)?, c)?);
        }
        self.sum_within(parts)
    }

    /// Inner product of gradients over the coordinates.
    pub fn grad_dot(&self, f: &Poly, g: &Poly) -> Result<Poly, PresentationError> {
        let mut parts = Vec::new();
        for c in self.coords() {
            parts.push(self.mul(&self.d(f, c)?, &self.d(g, c)?)?);
        }
        self.sum_within(parts)
    }

    /// Squared gradient norm over the coordinates.
    pub fn grad_sq(&self, f: &Poly) -> Result<Poly, PresentationError> {
        self.grad_dot(f, f)
    }

    /// Divergence of `f * grad g`.
    pub fn div_f_grad(&self, f: &Poly, g: &Poly) -> Result<Poly, PresentationError> {
        let mut parts = Vec::new();
        for c in self.coords() {
            let flux = self.mul(f, &self.d(g, c)?)?;
            parts.push(self.d(&flux, c)?);
        }
        self.sum_within(parts)
    }

    /// `H = 2 phi_t + |grad phi|^2/m + 2 V`.
    fn hj_residual(&self, phi: &Poly, v: &Poly) -> Result<Poly, PresentationError> {
        self.sum_within(vec![
            self.d(phi, "t")?.frac(2, 1),
            self.mul(&self.grad_sq(phi)?, &m_inv())?,
            v.frac(2, 1),
        ])
    }

    /// `C = (a^2)_t + div(a^2 grad phi)/m`.
    fn continuity_residual(&self, a: &Poly, phi: &Poly) -> Result<Poly, PresentationError> {
        let rho = self.mul(a, a)?;
        self.sum_within(vec![self.d(&rho, "t")?, self.mul(&self.div_f_grad(&rho, phi)?, &m_inv())?])
    }

    /// The time-derivative part of `S/E`: `2 i hbar a_t - 2 a phi_t`.
    fn schrodinger_time_part(&self, a: &Poly, phi: &Poly) -> Result<Poly, PresentationError> {
        let two_ih = imag().mul(&hbar()).frac(2, 1);
        let first = self.mul(&two_ih, &self.d(a, "t")?)?;
        let second = self.mul(a, &self.d(phi, "t")?)?.frac(-2, 1);
        self.sum_within(vec![first, second])
    }

    /// The position-derivative part of `S/E` (Laplacian, cross and phase terms).
    fn schrodinger_gradient_part(&self, a: &Poly, phi: &Poly) -> Result<Poly, PresentationError> {
        let h2_over_m = hbar().mul(&hbar()).mul(&m_inv());
        let two_ih_over_m = imag().mul(&hbar()).frac(2, 1).mul(&m_inv());
        let ih_over_m = imag().mul(&hbar()).mul(&m_inv());
        let lap_a = self.mul(&h2_over_m, &self.laplacian(a)?)?;
        let cross = self.mul(&two_ih_over_m, &self.grad_dot(a, phi)?)?;
        let lap_phi = self.mul(&self.mul(&ih_over_m, a)?, &self.laplacian(phi)?)?;
        let square = self.mul(&self.mul(a, &m_inv())?, &self.grad_sq(phi)?)?.neg();
        self.sum_within(vec![lap_a, cross, lap_phi, square])
    }

    /// `S / E` with `E = exp(i phi/hbar)`.
    fn schrodinger_residual(&self, a: &Poly, phi: &Poly, v: &Poly) -> Result<Poly, PresentationError> {
        self.sum_within(vec![
            self.schrodinger_time_part(a, phi)?,
            self.schrodinger_gradient_part(a, phi)?,
            self.mul(v, a)?.frac(-2, 1),
        ])
    }
}

/// The doubled residuals for given `a`, `phi`, `V`.
#[derive(Clone, Debug)]
pub struct Residuals {
    /// `H = 2 phi_t + |grad phi|^2/m + 2 V`.
    pub hj: Poly,
    /// `C = (a^2)_t + div(a^2 grad phi)/m`.
    pub continuity: Poly,
    /// `S / E` with `E = exp(i phi/hbar)`:
    /// `2 i hbar a_t - 2 a phi_t + hbar^2/m Lap a + (2 i hbar/m) grad a . grad phi
    ///  + (i hbar/m) a Lap phi - (a/m) |grad phi|^2 - 2 V a`.
    pub schrodinger_over_e: Poly,
}

fn m_inv() -> Poly {
    Poly::gen("m", -1)
}

fn hbar() -> Poly {
    Poly::gen("hbar", 1)
}

fn imag() -> Poly {
    Poly::gen("i", 1)
}

/// Compute the three doubled residuals (unreduced; reduce with `pres.decide`). Errors: a
/// generator without a derivative entry, an exponent overflow, or a term-limit hit.
pub fn residuals(
    pres: &ValidatedPresentation,
    a: &Poly,
    phi: &Poly,
    v: &Poly,
) -> Result<Residuals, PresentationError> {
    Ok(Residuals {
        hj: pres.hj_residual(phi, v)?,
        continuity: pres.continuity_residual(a, phi)?,
        schrodinger_over_e: pres.schrodinger_residual(a, phi, v)?,
    })
}

/// The identity of the Lean module for arbitrary functions, as a polynomial that must vanish:
/// `a * (S/E) - (i hbar C - a^2 H + hbar^2/m a Lap a)`.
pub fn identity_defect(
    pres: &ValidatedPresentation,
    a: &Poly,
    phi: &Poly,
    v: &Poly,
) -> Result<Poly, PresentationError> {
    let l = pres.limit();
    let r = residuals(pres, a, phi, v)?;
    let lhs = pres.mul(a, &r.schrodinger_over_e)?;
    let h2_over_m = hbar().mul(&hbar()).mul(&m_inv());
    let rhs = pres.sum_within(vec![
        pres.mul(&imag().mul(&hbar()), &r.continuity)?,
        pres.mul(&pres.mul(a, a)?, &r.hj)?.neg(),
        pres.mul(&pres.mul(&h2_over_m, a)?, &pres.laplacian(a)?)?,
    ])?;
    lhs.add_within(&rhs.neg(), l)
}
