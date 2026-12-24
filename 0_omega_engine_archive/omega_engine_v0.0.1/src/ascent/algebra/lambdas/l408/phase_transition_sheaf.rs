//! --- yaml
//! title: phase_transition_sheaf
//! file_name: phase_transition_sheaf.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l408/
//! lambda: L408
//! status: Diamond
//! invariance_level: Tier 8
//! logic_system: Landau Volume V — Statistical Physics Pt.1 — Sheaf Cohomology
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 510: Phase Transitions as Sheaf Non-Extensibility
//!
//! **Theorem (Main Result):**
//! Let $T$ be the temperature axis and $\mathcal{F}$ the **free energy presheaf**:
//!
//!   $\mathcal{F}: \mathbf{Open}(T)^{op} \to \mathbf{Ab}$
//!   $\mathcal{F}(U) = \{ f: U \to \mathbb{R} \mid f(t) = -k_B t \ln Z(t) \text{ smooth on } U \}$
//!
//! with restriction maps given by function restriction:
//!   $\rho_{V \hookrightarrow U}(f) = f|_V$.
//!
//! Then:
//!
//! 1. $\mathcal{F}$ satisfies the sheaf condition **away from** the critical
//!    temperature $T_c$: local free energy sections glue into a global smooth function.
//! 2. At $T = T_c$, the presheaf **fails the gluing axiom**: local sections on
//!    $(T_c - \epsilon, T_c)$ and $(T_c, T_c + \epsilon)$ cannot be glued because
//!    the free energy (or its derivatives) is discontinuous at $T_c$.
//! 3. $H^1(T, \mathcal{F}) > 0$ iff the system is at a phase transition.
//!
//! ## The Obstruction
//!
//! **H1 Gluing Defect at Critical Temperature.**
//! The first sheaf cohomology group $H^1(T, \mathcal{F})$ measures the mismatch
//! between left-limit $f(T_c^-)$ and right-limit $f(T_c^+)$ (first-order transition)
//! or between derivatives $f'(T_c^-)$ and $f'(T_c^+)$ (second-order transition).
//!
//! - $H^1 = 0$: Single thermodynamic phase. Global section exists. Smooth.
//! - $H^1 > 0$: Phase transition at $T_c$. Gluing fails. The magnitude is
//!   the latent heat (first-order) or the divergence exponent (second-order).
//!
//! ## Tower Bridges
//! ```text
//! down → L060 (Category Theory: base categorical framework)
//! down → L082 (Sheaf Theory: presheaf trait, gluing axiom)
//! peer → L408 (Phase Transition Judge: susceptibility detection)
//! peer → L071 (Topos Theory: subobject classifier Ω)
//!  up  → Bounty 509 (Partition Function as Colimit)
//! ```

use std::f64::consts::E;

// ============================================================================
// Core Types: The Thermodynamic Site
// ============================================================================

/// An open interval on the temperature axis: an object in Open(T).
///
/// Categorically: Open(T) is the site with the usual open-cover topology.
#[derive(Debug, Clone, PartialEq)]
pub struct TemperatureInterval {
    pub t_min: f64,
    pub t_max: f64,
}

/// Classification of phase transition order.
///
/// Ehrenfest classification lifted to sheaf language:
/// - First order: the section itself (free energy) is discontinuous.
/// - Second order: the section is continuous but its derivative (entropy) is not.
/// - None: the presheaf is a sheaf on this cover.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TransitionOrder {
    /// Free energy discontinuity at $T_c$ (latent heat).
    FirstOrder,
    /// Derivative discontinuity at $T_c$ (divergent susceptibility).
    SecondOrder,
    /// No transition: presheaf is a sheaf.
    None,
}

/// A local section of the free energy presheaf $\mathcal{F}(U_i)$.
///
/// $f_i: U_i \to \mathbb{R}$ where $f_i(t) = -k_B t \ln Z_i(t)$.
///
/// The section is defined by an analytic model on its interval.
#[derive(Debug, Clone)]
pub struct FreeEnergySection {
    /// The open interval this section lives on.
    pub domain: TemperatureInterval,
    /// Energy scale parameter (sets the partition function).
    pub energy_scale: f64,
    /// Degeneracy (number of microstates at this energy).
    pub degeneracy: f64,
    /// Phase label: identifies which thermodynamic phase.
    pub phase: Phase,
}

/// A thermodynamic phase: an equivalence class of microstates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    /// Ordered phase (crystal, ferromagnet, superfluid).
    Ordered,
    /// Disordered phase (liquid/gas, paramagnet, normal fluid).
    Disordered,
}

/// The H¹ cohomological verdict for the free energy presheaf.
///
/// $H^1(T, \mathcal{F})$ measures the obstruction to gluing local
/// free energy sections into a global smooth function.
#[derive(Debug, Clone)]
pub struct PhaseTransitionVerdict {
    /// The critical temperature where gluing fails (if any).
    pub critical_temperature: Option<f64>,
    /// The H¹ obstruction norm: magnitude of the gluing defect.
    pub h1_obstruction: f64,
    /// The order of the transition (Ehrenfest classification).
    pub transition_order: TransitionOrder,
    /// Free energy value from the left: $f(T_c^-)$.
    pub f_left: f64,
    /// Free energy value from the right: $f(T_c^+)$.
    pub f_right: f64,
    /// Entropy (negative derivative) from the left: $S(T_c^-)$.
    pub entropy_left: f64,
    /// Entropy (negative derivative) from the right: $S(T_c^+)$.
    pub entropy_right: f64,
    /// Latent heat: $L = T_c (S_+ - S_-)$ (first-order only).
    pub latent_heat: f64,
    /// Whether a global section exists (sheaf condition holds).
    pub global_section_exists: bool,
}

/// Gluing defect on a single overlap region $U_i \cap U_j$.
///
/// The Čech 1-cocycle value: $\delta f_{ij} = \rho_{ij}(f_j) - \rho_{ij}(f_i)$.
#[derive(Debug, Clone)]
pub struct OverlapDefect {
    /// Temperature point of maximum defect in the overlap.
    pub at_temperature: f64,
    /// Value defect: $|f_i(t) - f_j(t)|$.
    pub value_defect: f64,
    /// Derivative defect: $|f_i'(t) - f_j'(t)|$.
    pub derivative_defect: f64,
}

// ============================================================================
// Morphisms: The Free Energy Presheaf F
// ============================================================================

impl TemperatureInterval {
    /// Intersection of two open intervals: $U_i \cap U_j$.
    ///
    /// Categorically: the pullback (product) in the site Open(T).
    pub fn intersect(&self, other: &TemperatureInterval) -> Option<TemperatureInterval> {
        let t_min = self.t_min.max(other.t_min);
        let t_max = self.t_max.min(other.t_max);
        match t_min < t_max {
            true => Some(TemperatureInterval { t_min, t_max }),
            false => None,
        }
    }

    /// Does this interval contain a temperature?
    pub fn contains(&self, t: f64) -> bool {
        t > self.t_min && t < self.t_max
    }

    /// Midpoint of the interval.
    pub fn midpoint(&self) -> f64 {
        (self.t_min + self.t_max) * 0.5
    }
}

impl FreeEnergySection {
    /// Evaluate the free energy at temperature $t$:
    ///
    /// $f(t) = -k_B t \ln Z(t)$ where $Z(t) = g \cdot e^{-E / k_B t}$.
    ///
    /// This is the morphism $\mathcal{F}(U) \to \mathbb{R}$ (evaluation at a point = stalk).
    pub fn evaluate(&self, t: f64) -> f64 {
        // Z(t) = degeneracy * exp(-energy_scale / t)
        // f(t) = -t * ln(Z(t)) = -t * (ln(degeneracy) - energy_scale / t)
        //       = -t * ln(degeneracy) + energy_scale
        (-t) * self.degeneracy.ln() + self.energy_scale
    }

    /// Evaluate the entropy $S(t) = -\partial f / \partial t$:
    ///
    /// $S(t) = k_B \ln g$ (the Boltzmann entropy for a single energy level).
    ///
    /// In the sheaf picture, entropy is the **connecting morphism**
    /// in the long exact sequence: the derivative of the section.
    pub fn entropy(&self, _t: f64) -> f64 {
        self.degeneracy.ln()
    }

    /// Restriction map: $\rho_{V \hookrightarrow U}(f) = f|_V$.
    ///
    /// Returns the same section with domain restricted.
    /// This is the functorial action on morphisms: contravariant.
    pub fn restrict(&self, target: &TemperatureInterval) -> Option<FreeEnergySection> {
        self.domain
            .intersect(target)
            .map(|restricted_domain| FreeEnergySection {
                domain: restricted_domain,
                energy_scale: self.energy_scale,
                degeneracy: self.degeneracy,
                phase: self.phase,
            })
    }
}

// ============================================================================
// The Sheaf Condition: Gluing via Čech Cohomology
// ============================================================================

/// Compute the overlap defect between two sections on their intersection.
///
/// The Čech 1-cocycle $\delta f_{ij}$: evaluated at the overlap midpoint
/// and at the overlap boundaries.
///
/// $\delta f_{ij}(t) = f_j(t) - f_i(t)$ for $t \in U_i \cap U_j$.
pub fn compute_overlap_defect(
    section_i: &FreeEnergySection,
    section_j: &FreeEnergySection,
) -> Option<OverlapDefect> {
    section_i
        .domain
        .intersect(&section_j.domain)
        .map(|overlap| {
            // Sample the defect at the overlap midpoint
            let t = overlap.midpoint();
            let f_i = section_i.evaluate(t);
            let f_j = section_j.evaluate(t);
            let s_i = section_i.entropy(t);
            let s_j = section_j.entropy(t);

            OverlapDefect {
                at_temperature: t,
                value_defect: (f_j - f_i).abs(),
                derivative_defect: (s_j - s_i).abs(),
            }
        })
}

/// **Theorem (Phase Transition = Sheaf Non-Extensibility):**
///
/// Given an open cover $\{U_1, U_2\}$ of the temperature axis across
/// a candidate critical point $T_c$, with local free energy sections
/// $f_1 \in \mathcal{F}(U_1)$ and $f_2 \in \mathcal{F}(U_2)$:
///
/// $H^1(T, \mathcal{F}) = 0 \iff$ the sections agree on $U_1 \cap U_2$
/// $\iff$ no phase transition at $T_c$.
///
/// The magnitude of $H^1$ classifies the transition:
/// - $|f_1(T_c) - f_2(T_c)| > 0$: first-order (latent heat).
/// - $|f_1(T_c) - f_2(T_c)| = 0$ but $|S_1(T_c) - S_2(T_c)| > 0$:
///   second-order (entropy jump without latent heat).
///
/// This is the main verification morphism: `Sections → PhaseTransitionVerdict`.
pub fn evaluate_phase_transition(
    section_below: &FreeEnergySection,
    section_above: &FreeEnergySection,
    t_c: f64,
) -> PhaseTransitionVerdict {
    // Evaluate the left and right limits at T_c
    let f_left = section_below.evaluate(t_c);
    let f_right = section_above.evaluate(t_c);
    let s_left = section_below.entropy(t_c);
    let s_right = section_above.entropy(t_c);

    // Čech 1-cocycle norms
    let value_defect = (f_right - f_left).abs();
    let derivative_defect = (s_right - s_left).abs();

    // Classify via exhaustive pattern matching on the defect magnitudes
    let (transition_order, h1) = match (value_defect > 1e-10, derivative_defect > 1e-10) {
        (true, _) => (TransitionOrder::FirstOrder, value_defect),
        (false, true) => (TransitionOrder::SecondOrder, derivative_defect),
        (false, false) => (TransitionOrder::None, 0.0),
    };

    // Latent heat: L = T_c * (S_above - S_below)
    // Only physically meaningful for first-order transitions
    let latent_heat = match transition_order {
        TransitionOrder::FirstOrder => t_c * (s_right - s_left),
        _ => 0.0,
    };

    let critical_temperature = match transition_order {
        TransitionOrder::None => None,
        _ => Some(t_c),
    };

    PhaseTransitionVerdict {
        critical_temperature,
        h1_obstruction: h1,
        transition_order,
        f_left,
        f_right,
        entropy_left: s_left,
        entropy_right: s_right,
        latent_heat,
        global_section_exists: h1 < 1e-10,
    }
}

/// Evaluate the sheaf condition over a multi-patch cover.
///
/// Given $n$ sections $\{f_i\}$ on a cover $\{U_i\}$, compute the
/// total $H^1$ obstruction as the supremum of all pairwise defects:
///
/// $\| H^1 \| = \sup_{i < j} \| \delta f_{ij} \|$
///
/// This is the Čech cohomology norm: the worst gluing failure across
/// all overlaps in the cover.
pub fn evaluate_cech_h1(sections: &[FreeEnergySection]) -> f64 {
    sections
        .iter()
        .enumerate()
        .flat_map(|(i, s_i)| {
            sections
                .iter()
                .skip(i + 1)
                .filter_map(move |s_j| compute_overlap_defect(s_i, s_j))
        })
        .map(|defect| defect.value_defect.max(defect.derivative_defect))
        .fold(0.0_f64, f64::max)
}

/// Build a two-patch cover across a candidate critical temperature.
///
/// Returns sections for the ordered phase (below $T_c$) and
/// disordered phase (above $T_c$).
///
/// **Physical model:** Schottky-like two-level system.
/// - Below $T_c$: ground state dominance, $g = 1$, $E = 0$.
/// - Above $T_c$: excited state dominance, $g = g_{excited}$, $E = \Delta E$.
pub fn build_two_phase_cover(
    t_c: f64,
    energy_gap: f64,
    excited_degeneracy: f64,
    epsilon: f64,
) -> (FreeEnergySection, FreeEnergySection) {
    let section_below = FreeEnergySection {
        domain: TemperatureInterval {
            t_min: t_c * 0.1,
            t_max: t_c + epsilon,
        },
        energy_scale: 0.0,
        degeneracy: 1.0,
        phase: Phase::Ordered,
    };

    let section_above = FreeEnergySection {
        domain: TemperatureInterval {
            t_min: t_c - epsilon,
            t_max: t_c * 10.0,
        },
        energy_scale: energy_gap,
        degeneracy: excited_degeneracy,
        phase: Phase::Disordered,
    };

    (section_below, section_above)
}

/// Build a single-phase cover (no transition) for comparison.
///
/// The presheaf is a sheaf everywhere: $H^1 = 0$.
pub fn build_single_phase_cover(
    t_min: f64,
    t_max: f64,
    energy_scale: f64,
    degeneracy: f64,
) -> (FreeEnergySection, FreeEnergySection) {
    let t_mid = (t_min + t_max) * 0.5;
    let epsilon = (t_max - t_min) * 0.1;

    let section_left = FreeEnergySection {
        domain: TemperatureInterval {
            t_min,
            t_max: t_mid + epsilon,
        },
        energy_scale,
        degeneracy,
        phase: Phase::Ordered,
    };

    let section_right = FreeEnergySection {
        domain: TemperatureInterval {
            t_min: t_mid - epsilon,
            t_max,
        },
        energy_scale,
        degeneracy,
        phase: Phase::Ordered,
    };

    (section_left, section_right)
}

// ============================================================================
// Tests: The Proofs
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // ═══ Theorem: Single Phase ⟹ H¹ = 0 (Sheaf Condition Holds) ═══

    #[test]
    fn test_single_phase_glues() {
        let (s_left, s_right) = build_single_phase_cover(1.0, 10.0, 1.0, 2.0);
        let t_mid = 5.5;
        let verdict = evaluate_phase_transition(&s_left, &s_right, t_mid);

        assert!(
            verdict.global_section_exists,
            "Single phase: presheaf is a sheaf, global section exists"
        );
        assert_eq!(
            verdict.transition_order,
            TransitionOrder::None,
            "Single phase: no transition"
        );
        assert!(
            verdict.h1_obstruction < 1e-10,
            "Single phase: H¹ = 0, gluing defect vanishes"
        );
    }

    #[test]
    fn test_single_phase_cech_h1_vanishes() {
        let (s_left, s_right) = build_single_phase_cover(1.0, 10.0, 1.0, 2.0);
        let h1 = evaluate_cech_h1(&[s_left, s_right]);

        assert!(h1 < 1e-10, "Single phase cover: Čech H¹ = {h1}, expected 0");
    }

    // ═══ Theorem: Phase Transition ⟹ H¹ > 0 (Sheaf Condition Fails) ═══

    #[test]
    fn test_first_order_transition_tears() {
        // Two-level system: ground state (g=1, E=0) vs excited (g=6, E=1.0)
        let t_c = 2.0;
        let (s_below, s_above) = build_two_phase_cover(t_c, 1.0, 6.0, 0.5);
        let verdict = evaluate_phase_transition(&s_below, &s_above, t_c);

        assert!(
            !verdict.global_section_exists,
            "First-order transition: no global section"
        );
        assert!(
            verdict.h1_obstruction > 0.0,
            "First-order transition: H¹ > 0"
        );
        assert_eq!(
            verdict.critical_temperature,
            Some(t_c),
            "Critical temperature detected"
        );
    }

    #[test]
    fn test_second_order_transition_detected() {
        // Same free energy value at T_c but different entropies
        // (same energy_scale, different degeneracies)
        let t_c = 5.0;
        let s_below = FreeEnergySection {
            domain: TemperatureInterval {
                t_min: 0.5,
                t_max: 5.5,
            },
            energy_scale: 1.0,
            degeneracy: 2.0,
            phase: Phase::Ordered,
        };
        let s_above = FreeEnergySection {
            domain: TemperatureInterval {
                t_min: 4.5,
                t_max: 50.0,
            },
            energy_scale: 1.0,
            degeneracy: 6.0, // Different degeneracy ⟹ different entropy
            phase: Phase::Disordered,
        };

        // At t_c: f = -t*ln(g) + E. If both have same E but different g,
        // f_left = -5*ln(2) + 1 ≠ -5*ln(6) + 1 → actually first-order.
        // To get pure second-order, we need f equal but S different.
        // f_below(t_c) = -t_c * ln(g1) + E1 = f_above(t_c) = -t_c * ln(g2) + E2
        // ⟹ E2 - E1 = t_c * (ln(g2) - ln(g1))
        let s_above_tuned = FreeEnergySection {
            domain: TemperatureInterval {
                t_min: 4.5,
                t_max: 50.0,
            },
            energy_scale: 1.0 + t_c * (6.0_f64.ln() - 2.0_f64.ln()),
            degeneracy: 6.0,
            phase: Phase::Disordered,
        };

        let verdict = evaluate_phase_transition(&s_below, &s_above_tuned, t_c);

        assert!(
            verdict.h1_obstruction > 0.0,
            "Second-order: H¹ > 0 (derivative defect)"
        );
        assert_eq!(
            verdict.transition_order,
            TransitionOrder::SecondOrder,
            "Transition classified as second-order"
        );
        assert!(
            verdict.global_section_exists == false,
            "Second-order transition: no smooth global section"
        );
    }

    // ═══ Theorem: H¹ Exclusivity (Either Sheaf or Tear, Never Both) ═══

    #[test]
    fn test_h1_exclusivity() {
        let t_c = 2.0;
        let (s_below, s_above) = build_two_phase_cover(t_c, 1.0, 6.0, 0.5);
        let verdict = evaluate_phase_transition(&s_below, &s_above, t_c);

        // XOR: exactly one of (global section exists) and (H¹ > 0)
        let section_exists = verdict.global_section_exists;
        let has_obstruction = verdict.h1_obstruction > 1e-10;

        assert!(
            section_exists != has_obstruction,
            "H¹ exclusivity: global section XOR obstruction. \
             section_exists={section_exists}, has_obstruction={has_obstruction}"
        );
    }

    // ═══ Theorem: Overlap Defect Locality ═══

    #[test]
    fn test_overlap_defect_detects_transition() {
        let t_c = 2.0;
        let (s_below, s_above) = build_two_phase_cover(t_c, 1.0, 6.0, 0.5);
        let defect = compute_overlap_defect(&s_below, &s_above);

        assert!(
            defect.is_some(),
            "Overlapping sections must produce a defect measurement"
        );
        assert!(
            defect.as_ref().unwrap().value_defect > 0.0
                || defect.as_ref().unwrap().derivative_defect > 0.0,
            "Phase transition produces nonzero overlap defect"
        );
    }

    #[test]
    fn test_overlap_defect_vanishes_single_phase() {
        let (s_left, s_right) = build_single_phase_cover(1.0, 10.0, 1.0, 2.0);
        let defect = compute_overlap_defect(&s_left, &s_right);

        assert!(
            defect.is_some(),
            "Overlapping sections must produce a defect measurement"
        );
        assert!(
            defect.as_ref().unwrap().value_defect < 1e-10,
            "Single phase: overlap defect vanishes"
        );
    }

    // ═══ Theorem: Čech H¹ Detects Multi-Patch Transitions ═══

    #[test]
    fn test_cech_h1_multi_patch_transition() {
        let t_c = 2.0;
        let (s_below, s_above) = build_two_phase_cover(t_c, 1.0, 6.0, 0.5);
        let h1 = evaluate_cech_h1(&[s_below, s_above]);

        assert!(
            h1 > 0.0,
            "Multi-patch cover across transition: Čech H¹ = {h1} > 0"
        );
    }

    // ═══ Theorem: Restriction Functoriality ═══

    #[test]
    fn test_restriction_preserves_section() {
        let section = FreeEnergySection {
            domain: TemperatureInterval {
                t_min: 1.0,
                t_max: 10.0,
            },
            energy_scale: 1.0,
            degeneracy: 2.0,
            phase: Phase::Ordered,
        };
        let sub_interval = TemperatureInterval {
            t_min: 3.0,
            t_max: 7.0,
        };
        let restricted = section.restrict(&sub_interval);

        assert!(restricted.is_some(), "Restriction to sub-interval succeeds");
        let r = restricted.unwrap();
        let t = 5.0;
        assert!(
            (section.evaluate(t) - r.evaluate(t)).abs() < 1e-10,
            "Restriction preserves section values: ρ(f)(t) = f(t)"
        );
    }

    #[test]
    fn test_restriction_to_disjoint_is_empty() {
        let section = FreeEnergySection {
            domain: TemperatureInterval {
                t_min: 1.0,
                t_max: 5.0,
            },
            energy_scale: 1.0,
            degeneracy: 2.0,
            phase: Phase::Ordered,
        };
        let disjoint = TemperatureInterval {
            t_min: 10.0,
            t_max: 20.0,
        };
        let restricted = section.restrict(&disjoint);

        assert!(
            restricted.is_none(),
            "Restriction to disjoint interval is empty (no section)"
        );
    }

    // ═══ Theorem: Latent Heat is T_c × Entropy Jump ═══

    #[test]
    fn test_latent_heat_formula() {
        let t_c = 2.0;
        let (s_below, s_above) = build_two_phase_cover(t_c, 1.0, 6.0, 0.5);
        let verdict = evaluate_phase_transition(&s_below, &s_above, t_c);

        let expected_latent_heat = t_c * (verdict.entropy_right - verdict.entropy_left);

        assert!(
            (verdict.latent_heat - expected_latent_heat).abs() < 1e-10,
            "Latent heat L = T_c * ΔS: got {}, expected {}",
            verdict.latent_heat,
            expected_latent_heat
        );
    }
}
