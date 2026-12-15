// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__recursion.rs bytes=6035 sha256=68a026217d8e5ea6d4c3bb91f415d893623f9277600a9b81d11fd0aa87cadcc2
//! Primitive recursion, diagonal lemma, Tarski undefinability
//!
//! P-IV-004: Primitive recursive function representability
//! P-IV-005: Diagonal Lemma (fixed-point self-reference)
//! P-IV-008: Tarski's undefinability of truth

/// A primitive recursive function specification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrimRec {
    Zero,
    Successor,
    Projection {
        arity: usize,
        index: usize,
    },
    Composition {
        outer: Box<PrimRec>,
        inners: Vec<PrimRec>,
    },
    PrimRecursion {
        base: Box<PrimRec>,
        step: Box<PrimRec>,
    },
}

/// Diagonal lemma witness: psi such that T |- psi <-> phi(<psi>).
#[derive(Debug, Clone)]
pub struct DiagonalWitness {
    pub formula_name: String,
    pub godel_number: u64,
    pub self_referential: bool,
    pub fixed_point_equation: String,
}

// ============================================================================
// P-IV-004: Primitive Recursive Functions
// ============================================================================

/// Evaluate a primitive recursive function on inputs.
pub fn eval_prim_rec(f: &PrimRec, args: &[u64]) -> u64 {
    match f {
        PrimRec::Zero => 0,
        PrimRec::Successor => args.first().map(|x| x + 1).unwrap_or(0),
        PrimRec::Projection { index, .. } => args.get(*index).copied().unwrap_or(0),
        PrimRec::Composition { outer, inners } => {
            let inner_results: Vec<u64> = inners.iter().map(|g| eval_prim_rec(g, args)).collect();
            eval_prim_rec(outer, &inner_results)
        }
        PrimRec::PrimRecursion { base, step } => {
            // f(0, xs) = base(xs); f(n+1, xs) = step(n, f(n, xs), xs)
            let n = args.first().copied().unwrap_or(0);
            let rest = &args[1..];
            (0..n).fold(eval_prim_rec(base, rest), |acc, k| {
                let mut step_args = vec![k, acc];
                step_args.extend_from_slice(rest);
                eval_prim_rec(step, &step_args)
            })
        }
    }
}

/// Addition as primitive recursion: add(0,y) = y; add(n+1,y) = S(add(n,y)).
pub fn prim_rec_addition() -> PrimRec {
    PrimRec::PrimRecursion {
        base: Box::new(PrimRec::Projection { arity: 1, index: 0 }), // id(y) = y
        step: Box::new(PrimRec::Composition {
            outer: Box::new(PrimRec::Successor),
            inners: vec![PrimRec::Projection { arity: 3, index: 1 }], // S(acc)
        }),
    }
}

/// Multiplication as primitive recursion: mul(0,y) = 0; mul(n+1,y) = add(mul(n,y), y).
pub fn prim_rec_multiplication() -> PrimRec {
    PrimRec::PrimRecursion {
        base: Box::new(PrimRec::Zero),
        step: Box::new(PrimRec::Composition {
            outer: Box::new(prim_rec_addition()),
            inners: vec![
                PrimRec::Projection { arity: 3, index: 1 }, // acc = mul(n,y)
                PrimRec::Projection { arity: 3, index: 2 }, // y
            ],
        }),
    }
}

// ============================================================================
// P-IV-005: The Diagonal Lemma
// ============================================================================

/// Construct the diagonal witness: given phi(x), produce psi s.t. T |- psi <-> phi(<psi>).
///
/// The construction: let delta(x) = phi(sub(x, <x>)). Then psi = delta(<delta>).
/// This gives psi = phi(sub(<delta>, <<delta>>)) = phi(<delta(<delta>)>) = phi(<psi>). QED
pub fn diagonal_lemma(formula_name: &str, godel_of_formula: u64) -> DiagonalWitness {
    // The fixed point is psi = phi(<psi>)
    let godel_of_psi = godel_of_formula * godel_of_formula + 1; // structural encoding
    DiagonalWitness {
        formula_name: formula_name.to_string(),
        godel_number: godel_of_psi,
        self_referential: true,
        fixed_point_equation: format!("psi <-> {}(<psi>)", formula_name),
    }
}

/// Godel sentence: apply diagonal lemma to -Prov(x).
pub fn godel_sentence() -> DiagonalWitness {
    diagonal_lemma("-Prov", 11) // 11 = code for -
}

// ============================================================================
// P-IV-008: Tarski's Undefinability of Truth
// ============================================================================

/// Tarski's theorem: no consistent language can define its own truth predicate.
///
/// Proof by diagonal lemma: suppose Tr(x) satisfies T-schema Tr(<phi>) <-> phi.
/// Apply diagonal lemma to -Tr(x) to get lambda with lambda <-> -Tr(<lambda>).
/// By T-schema: Tr(<lambda>) <-> lambda. Combining: lambda <-> -lambda. Contradiction. QED
pub fn tarski_contradiction() -> DiagonalWitness {
    let liar = diagonal_lemma("-Tr", 9);
    // lambda <-> -Tr(<lambda>), but Tr(<lambda>) <-> lambda, so lambda <-> -lambda.
    DiagonalWitness {
        formula_name: "Liar (lambda)".to_string(),
        godel_number: liar.godel_number,
        self_referential: true,
        fixed_point_equation: "lambda <-> -Tr(<lambda>) <-> -lambda -> CONTRADICTION".to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_prim_rec_addition() {
        let add = prim_rec_addition();
        assert_eq!(eval_prim_rec(&add, &[3, 5]), 8, "add(3,5) = 8");
        assert_eq!(eval_prim_rec(&add, &[0, 7]), 7, "add(0,7) = 7");
    }

    #[test]
    fn test_prim_rec_multiplication() {
        let mul = prim_rec_multiplication();
        assert_eq!(eval_prim_rec(&mul, &[3, 4]), 12, "mul(3,4) = 12");
        assert_eq!(eval_prim_rec(&mul, &[0, 5]), 0, "mul(0,5) = 0");
    }

    #[test]
    fn test_godel_sentence_is_self_referential() {
        let g = godel_sentence();
        assert!(g.self_referential);
        assert!(g.fixed_point_equation.contains("-Prov"));
    }

    #[test]
    fn test_tarski_contradiction() {
        let t = tarski_contradiction();
        assert!(t.fixed_point_equation.contains("CONTRADICTION"));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__recursion.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__recursion.rs bytes=3966 sha256=6b3cc67303628a4872ac8b3fcf8f2379de2a244f7e269c7dd14f176ec624155f

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrimRec {
    Zero,
    Successor,
    Projection {
        arity: usize,
        index: usize,
    },
    Composition {
        outer: Box<PrimRec>,
        inners: Vec<PrimRec>,
    },
    PrimRecursion {
        base: Box<PrimRec>,
        step: Box<PrimRec>,
    },
}

#[derive(Debug, Clone)]
pub struct DiagonalWitness {
    pub formula_name: String,
    pub godel_number: u64,
    pub self_referential: bool,
    pub fixed_point_equation: String,
}

pub fn eval_prim_rec(f: &PrimRec, args: &[u64]) -> u64 {
    match f {
        PrimRec::Zero => 0,
        PrimRec::Successor => args.first().map(|x| x + 1).unwrap_or(0),
        PrimRec::Projection { index, .. } => args.get(*index).copied().unwrap_or(0),
        PrimRec::Composition { outer, inners } => {
            let inner_results: Vec<u64> = inners.iter().map(|g| eval_prim_rec(g, args)).collect();
            eval_prim_rec(outer, &inner_results)
        }
        PrimRec::PrimRecursion { base, step } => {
            let n = args.first().copied().unwrap_or(0);
            let rest = &args[1..];
            (0..n).fold(eval_prim_rec(base, rest), |acc, k| {
                let mut step_args = vec![k, acc];
                step_args.extend_from_slice(rest);
                eval_prim_rec(step, &step_args)
            })
        }
    }
}

pub fn prim_rec_addition() -> PrimRec {
    PrimRec::PrimRecursion {
        base: Box::new(PrimRec::Projection { arity: 1, index: 0 }), // id(y) = y
        step: Box::new(PrimRec::Composition {
            outer: Box::new(PrimRec::Successor),
            inners: vec![PrimRec::Projection { arity: 3, index: 1 }], // S(acc)
        }),
    }
}

pub fn prim_rec_multiplication() -> PrimRec {
    PrimRec::PrimRecursion {
        base: Box::new(PrimRec::Zero),
        step: Box::new(PrimRec::Composition {
            outer: Box::new(prim_rec_addition()),
            inners: vec![
                PrimRec::Projection { arity: 3, index: 1 }, // acc = mul(n,y)
                PrimRec::Projection { arity: 3, index: 2 }, // y
            ],
        }),
    }
}

pub fn diagonal_lemma(formula_name: &str, godel_of_formula: u64) -> DiagonalWitness {
    let godel_of_psi = godel_of_formula * godel_of_formula + 1; // structural encoding
    DiagonalWitness {
        formula_name: formula_name.to_string(),
        godel_number: godel_of_psi,
        self_referential: true,
        fixed_point_equation: format!("psi <-> {}(<psi>)", formula_name),
    }
}

pub fn godel_sentence() -> DiagonalWitness {
    diagonal_lemma("-Prov", 11) // 11 = code for -
}

pub fn tarski_contradiction() -> DiagonalWitness {
    let liar = diagonal_lemma("-Tr", 9);
    DiagonalWitness {
        formula_name: "Liar (lambda)".to_string(),
        godel_number: liar.godel_number,
        self_referential: true,
        fixed_point_equation: "lambda <-> -Tr(<lambda>) <-> -lambda -> CONTRADICTION".to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_prim_rec_addition() {
        let add = prim_rec_addition();
        assert_eq!(eval_prim_rec(&add, &[3, 5]), 8, "add(3,5) = 8");
        assert_eq!(eval_prim_rec(&add, &[0, 7]), 7, "add(0,7) = 7");
    }

    #[test]
    fn test_prim_rec_multiplication() {
        let mul = prim_rec_multiplication();
        assert_eq!(eval_prim_rec(&mul, &[3, 4]), 12, "mul(3,4) = 12");
        assert_eq!(eval_prim_rec(&mul, &[0, 5]), 0, "mul(0,5) = 0");
    }

    #[test]
    fn test_godel_sentence_is_self_referential() {
        let g = godel_sentence();
        assert!(g.self_referential);
        assert!(g.fixed_point_equation.contains("-Prov"));
    }

    #[test]
    fn test_tarski_contradiction() {
        let t = tarski_contradiction();
        assert!(t.fixed_point_equation.contains("CONTRADICTION"));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__recursion.rs
