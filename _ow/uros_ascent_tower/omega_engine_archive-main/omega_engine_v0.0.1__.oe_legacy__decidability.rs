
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
