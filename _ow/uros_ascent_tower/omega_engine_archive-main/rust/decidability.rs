// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__decidability.rs bytes=7312 sha256=f9df3d2d7af02e18551c8c0b7dad7c95d0538889fa6bab921b1d768e1b4e2fb1
//! Decidability: Halting problem, Rice's theorem, UTM, Y combinator, consistency hierarchy
//!
//! P-IV-012: Consistency strength hierarchy
//! P-IV-018: Y combinator fixed-point verification
//! P-IV-021: Halting problem full diagonal proof
//! P-IV-022: Rice's theorem reduction

/// A theory in the consistency strength hierarchy.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Theory {
    pub name: &'static str,
    pub ordinal_analysis: &'static str,
    pub proves_consistency_of: Vec<&'static str>,
}

/// Many-one reduction: A <=_m B via computable f.
#[derive(Debug, Clone)]
pub struct ManyOneReduction {
    pub source: &'static str,
    pub target: &'static str,
    pub reduction_description: &'static str,
    pub is_computable: bool,
}

// ============================================================================
// P-IV-012: Consistency Strength Hierarchy
// ============================================================================

/// The consistency strength ordering: T_1 <= T_2 iff T_2 |- Con(T_1).
pub fn consistency_hierarchy() -> Vec<Theory> {
    vec![
        Theory {
            name: "Robinson Q",
            ordinal_analysis: "omega",
            proves_consistency_of: vec![],
        },
        Theory {
            name: "PA (Peano Arithmetic)",
            ordinal_analysis: "eps_0",
            proves_consistency_of: vec!["Robinson Q"],
        },
        Theory {
            name: "PA + Con(PA)",
            ordinal_analysis: "eps_1",
            proves_consistency_of: vec!["Robinson Q", "PA"],
        },
        Theory {
            name: "ZFC",
            ordinal_analysis: "> all recursive ordinals",
            proves_consistency_of: vec!["Robinson Q", "PA", "PA + Con(PA)"],
        },
        Theory {
            name: "ZFC + Inaccessible Cardinal",
            ordinal_analysis: "beyond ZFC ordinals",
            proves_consistency_of: vec!["Robinson Q", "PA", "PA + Con(PA)", "ZFC"],
        },
    ]
}

/// Verify the hierarchy is strictly ordered (Godel's 2nd ensures strictness).
pub fn verify_hierarchy_strict(theories: &[Theory]) -> bool {
    theories
        .windows(2)
        .all(|pair| pair[1].proves_consistency_of.contains(&pair[0].name))
}

// ============================================================================
// P-IV-018: Y Combinator Fixed Point
// ============================================================================

/// Y combinator verification: Y F = F (Y F).
/// We represent this computationally: given F as a closure, find the fixed point.
///
/// Y = lambda f. (lambda x. f(x x))(lambda x. f(x x))
/// Y F ->beta (lambda x. F(x x))(lambda x. F(x x)) ->beta F((lambda x. F(x x))(lambda x. F(x x))) = F(Y F)
pub fn y_combinator_verify(f: impl Fn(u64) -> u64, seed: u64, max_depth: usize) -> (u64, bool) {
    // Iteratively find fixed point: x_{n+1} = f(x_n)
    let result = (0..max_depth).fold((seed, false), |(x, found), _| {
        match found {
            true => (x, true),
            false => {
                let fx = f(x);
                match fx == x {
                    true => (x, true), // fixed point found
                    false => (fx, false),
                }
            }
        }
    });
    result
}

// ============================================================================
// P-IV-021: Halting Problem (Full Diagonal Proof)
// ============================================================================

/// The full diagonal construction for the halting problem.
///
/// Theorem: HALT = {(M, w) : M halts on w} is undecidable.
///
/// Proof structure:
/// 1. Assume H(M, w) is a total decider.
/// 2. Define D(M) = { loop if H(M,M) = accept; halt if H(M,M) = reject }.
/// 3. Consider D(D):
///    - If H(D,D) = accept -> D loops -> D doesn't halt on D -> H should reject. contradiction
///    - If H(D,D) = reject -> D halts -> D halts on D -> H should accept. contradiction
/// 4. Contradiction in both cases. QED
pub fn halting_proof_structure() -> Vec<&'static str> {
    vec![
        "1. ASSUME: H(M,w) is a total computable function deciding HALT.",
        "2. CONSTRUCT: D(M) = if H(M,M)=accept then loop else halt.",
        "3. CASE H(D,D) = accept: D(D) loops -> D does not halt on D -> H(D,D) should = reject. contradiction",
        "4. CASE H(D,D) = reject: D(D) halts -> D halts on D -> H(D,D) should = accept. contradiction",
        "5. CONCLUDE: H cannot exist. HALT is undecidable. QED",
    ]
}

// ============================================================================
// P-IV-022: Rice's Theorem
// ============================================================================

/// Rice's Theorem: every non-trivial semantic property of programs is undecidable.
///
/// Property P is non-trivial if exists i: phi_i in P and exists j: phi_j not in P.
/// Proof: reduce HALT to {i : phi_i in P}.
pub fn rice_theorem_reduction() -> ManyOneReduction {
    ManyOneReduction {
        source: "HALT",
        target: "{i : phi_i satisfies P}",
        reduction_description: concat!(
            "Given (M, w), construct program M' that: ",
            "(1) ignores its input x, ",
            "(2) runs M on w, ",
            "(3) if M halts, runs a fixed program q in P on x. ",
            "Then: M halts on w => phi_{M'} = phi_q in P; ",
            "M loops on w => phi_{M'} = empty not in P (assuming empty not in P)."
        ),
        is_computable: true,
    }
}

// ============================================================================
// P-IV-023: Many-One Reducibility
// ============================================================================

/// The m-completeness of K = {i : phi_i(i) halts} for r.e. sets.
pub fn k_is_re_complete() -> Vec<ManyOneReduction> {
    vec![
        ManyOneReduction {
            source: "Any r.e. set A",
            target: "K = {i : phi_i(i) halts}",
            reduction_description: "Given A = W_e, define f(x) = index of program that runs phi_e(x). Then x in A iff f(x) in K.",
            is_computable: true,
        },
        ManyOneReduction {
            source: "K",
            target: "HALT",
            reduction_description: "f(i) = (i, i). Then i in K iff phi_i(i) halts iff (i,i) in HALT.",
            is_computable: true,
        },
    ]
}

/// Transitivity of <=_m: if A <=_m B via f and B <=_m C via g, then A <=_m C via g.f.
pub fn many_one_transitive(f_desc: &str, g_desc: &str) -> String {
    format!(
        "A <=_m C via (g . f), where f: {} and g: {}",
        f_desc, g_desc
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_consistency_hierarchy_strict() {
        let h = consistency_hierarchy();
        assert!(
            verify_hierarchy_strict(&h),
            "Hierarchy must be strictly ordered"
        );
    }

    #[test]
    fn test_y_combinator_fixed_point() {
        // f(x) = x/2 (rounded). Fixed point is 0.
        let (fp, found) = y_combinator_verify(|x| x / 2, 100, 20);
        assert!(found, "Should find fixed point");
        assert_eq!(fp, 0, "Fixed point of x/2 is 0");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__decidability.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__decidability.rs bytes=4439 sha256=f58019e9ada4f36f6aeb22311bd18f9d4c430afd3c3ddb6264720f6b9dbfd7dc

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Theory {
    pub name: &'static str,
    pub ordinal_analysis: &'static str,
    pub proves_consistency_of: Vec<&'static str>,
}

#[derive(Debug, Clone)]
pub struct ManyOneReduction {
    pub source: &'static str,
    pub target: &'static str,
    pub reduction_description: &'static str,
    pub is_computable: bool,
}

pub fn consistency_hierarchy() -> Vec<Theory> {
    vec![
        Theory {
            name: "Robinson Q",
            ordinal_analysis: "omega",
            proves_consistency_of: vec![],
        },
        Theory {
            name: "PA (Peano Arithmetic)",
            ordinal_analysis: "eps_0",
            proves_consistency_of: vec!["Robinson Q"],
        },
        Theory {
            name: "PA + Con(PA)",
            ordinal_analysis: "eps_1",
            proves_consistency_of: vec!["Robinson Q", "PA"],
        },
        Theory {
            name: "ZFC",
            ordinal_analysis: "> all recursive ordinals",
            proves_consistency_of: vec!["Robinson Q", "PA", "PA + Con(PA)"],
        },
        Theory {
            name: "ZFC + Inaccessible Cardinal",
            ordinal_analysis: "beyond ZFC ordinals",
            proves_consistency_of: vec!["Robinson Q", "PA", "PA + Con(PA)", "ZFC"],
        },
    ]
}

pub fn verify_hierarchy_strict(theories: &[Theory]) -> bool {
    theories
        .windows(2)
        .all(|pair| pair[1].proves_consistency_of.contains(&pair[0].name))
}

pub fn y_combinator_verify(f: impl Fn(u64) -> u64, seed: u64, max_depth: usize) -> (u64, bool) {
    let result = (0..max_depth).fold((seed, false), |(x, found), _| {
        match found {
            true => (x, true),
            false => {
                let fx = f(x);
                match fx == x {
                    true => (x, true), // fixed point found
                    false => (fx, false),
                }
            }
        }
    });
    result
}

pub fn halting_proof_structure() -> Vec<&'static str> {
    vec![
        "1. ASSUME: H(M,w) is a total computable function deciding HALT.",
        "2. CONSTRUCT: D(M) = if H(M,M)=accept then loop else halt.",
        "3. CASE H(D,D) = accept: D(D) loops -> D does not halt on D -> H(D,D) should = reject. contradiction",
        "4. CASE H(D,D) = reject: D(D) halts -> D halts on D -> H(D,D) should = accept. contradiction",
        "5. CONCLUDE: H cannot exist. HALT is undecidable. QED",
    ]
}

pub fn rice_theorem_reduction() -> ManyOneReduction {
    ManyOneReduction {
        source: "HALT",
        target: "{i : phi_i satisfies P}",
        reduction_description: concat!(
            "Given (M, w), construct program M' that: ",
            "(1) ignores its input x, ",
            "(2) runs M on w, ",
            "(3) if M halts, runs a fixed program q in P on x. ",
            "Then: M halts on w => phi_{M'} = phi_q in P; ",
            "M loops on w => phi_{M'} = empty not in P (assuming empty not in P)."
        ),
        is_computable: true,
    }
}

pub fn k_is_re_complete() -> Vec<ManyOneReduction> {
    vec![
        ManyOneReduction {
            source: "Any r.e. set A",
            target: "K = {i : phi_i(i) halts}",
            reduction_description: "Given A = W_e, define f(x) = index of program that runs phi_e(x). Then x in A iff f(x) in K.",
            is_computable: true,
        },
        ManyOneReduction {
            source: "K",
            target: "HALT",
            reduction_description: "f(i) = (i, i). Then i in K iff phi_i(i) halts iff (i,i) in HALT.",
            is_computable: true,
        },
    ]
}

pub fn many_one_transitive(f_desc: &str, g_desc: &str) -> String {
    format!(
        "A <=_m C via (g . f), where f: {} and g: {}",
        f_desc, g_desc
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_consistency_hierarchy_strict() {
        let h = consistency_hierarchy();
        assert!(
            verify_hierarchy_strict(&h),
            "Hierarchy must be strictly ordered"
        );
    }

    #[test]
    fn test_y_combinator_fixed_point() {
        let (fp, found) = y_combinator_verify(|x| x / 2, 100, 20);
        assert!(found, "Should find fixed point");
        assert_eq!(fp, 0, "Fixed point of x/2 is 0");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__decidability.rs
