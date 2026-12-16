// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l448_type_theory__type_theory.rs bytes=44148 sha256=0764cc4bd96a3a7526176a30d1b8fac0e1c85ce7b2048b86f86e0ddc85ba1afc
//! --- yaml
//! title: type_theory
//! lambda: L448
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Type Theory / Lambda Calculus / Curry-Howard
//! substrate: Rust
//! ---
//! # L448 — Type Theory & Curry-Howard Correspondence
//!
//! Types as propositions, programs as proofs. The fundamental bridge
//! between logic and computation formalized categorically.
//!
//! ## Core Components
//!
//! 1. **Simply-Typed Lambda Calculus (STLC)**: Base types, arrow types,
//!    typing judgments, beta reduction.
//!
//! 2. **Curry-Howard Correspondence**: Propositions = Types, Proofs = Programs.
//!    - Implication (A -> B) = Function type (A -> B)
//!    - Conjunction (A /\ B) = Product type (A, B)
//!    - Disjunction (A \/ B) = Sum type (Either A B)
//!    - True = Unit type
//!    - False = Empty type (no inhabitants)
//!
//! 3. **System F (Polymorphic Lambda Calculus)**: Type abstraction (forall),
//!    type application, parametric polymorphism.
//!
//! 4. **Dependent Types**: Pi types (forall x:A, B(x)), Sigma types (exists x:A, B(x)),
//!    universe hierarchy.
//!
//! 5. **Metatheoretic Properties**:
//!    - Subject reduction: typing preserved under reduction
//!    - Progress: well-typed terms step or are values
//!    - Strong normalization: all reductions terminate (for STLC)
//!
//! Tower bridges:
//!   down -> L035 (Epistemic Topoi: Heyting algebras as type-theoretic semantics)
//!   across -> L063 (Proof Theory: cut elimination corresponds to beta reduction)
//!   up -> L087 (Logic Programming: SLD resolution as proof search)

use std::collections::HashMap;

// =============================================================================
// SIMPLE TYPES
// =============================================================================

/// Simple types for the simply-typed lambda calculus.
///
/// Arrow types represent function types; Base types are atomic.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SimpleType {
    /// Base type (atomic, e.g., "Nat", "Bool")
    Base(String),
    /// Arrow type: A -> B (function from A to B)
    Arrow(Box<SimpleType>, Box<SimpleType>),
    /// Product type: A x B (pair)
    Product(Box<SimpleType>, Box<SimpleType>),
    /// Sum type: A + B (either)
    Sum(Box<SimpleType>, Box<SimpleType>),
    /// Unit type (True in Curry-Howard)
    Unit,
    /// Empty type (False in Curry-Howard, no inhabitants)
    Empty,
}

impl SimpleType {
    /// Create a base type.
    pub fn base(name: &str) -> Self {
        SimpleType::Base(name.to_string())
    }

    /// Create an arrow type A -> B.
    pub fn arrow(dom: SimpleType, cod: SimpleType) -> Self {
        SimpleType::Arrow(Box::new(dom), Box::new(cod))
    }

    /// Create a product type A x B.
    pub fn product(left: SimpleType, right: SimpleType) -> Self {
        SimpleType::Product(Box::new(left), Box::new(right))
    }

    /// Create a sum type A + B.
    pub fn sum(left: SimpleType, right: SimpleType) -> Self {
        SimpleType::Sum(Box::new(left), Box::new(right))
    }

    /// Compute the depth (nesting) of the type.
    pub fn depth(&self) -> usize {
        match self {
            SimpleType::Base(_) | SimpleType::Unit | SimpleType::Empty => 0,
            SimpleType::Arrow(a, b) | SimpleType::Product(a, b) | SimpleType::Sum(a, b) => {
                1 + a.depth().max(b.depth())
            }
        }
    }

    /// Count the number of type constructors.
    pub fn size(&self) -> usize {
        match self {
            SimpleType::Base(_) | SimpleType::Unit | SimpleType::Empty => 1,
            SimpleType::Arrow(a, b) | SimpleType::Product(a, b) | SimpleType::Sum(a, b) => {
                1 + a.size() + b.size()
            }
        }
    }
}

// =============================================================================
// SIMPLY-TYPED LAMBDA CALCULUS TERMS
// =============================================================================

/// Lambda calculus terms (STLC).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    /// Variable: x
    Var(String),
    /// Abstraction: \x:A. t (lambda x of type A, body t)
    Abs(String, SimpleType, Box<Term>),
    /// Application: t u
    App(Box<Term>, Box<Term>),
    /// Pair constructor: (t, u)
    Pair(Box<Term>, Box<Term>),
    /// First projection: fst t
    Fst(Box<Term>),
    /// Second projection: snd t
    Snd(Box<Term>),
    /// Left injection: inl t (into sum type)
    Inl(Box<Term>, SimpleType),
    /// Right injection: inr t (into sum type)
    Inr(Box<Term>, SimpleType),
    /// Case analysis: case t of inl x => u | inr y => v
    Case(Box<Term>, String, Box<Term>, String, Box<Term>),
    /// Unit value: ()
    UnitVal,
    /// Absurd elimination: absurd t (from Empty type)
    Absurd(Box<Term>, SimpleType),
}

impl Term {
    /// Create a variable.
    pub fn var(name: &str) -> Self {
        Term::Var(name.to_string())
    }

    /// Create an abstraction.
    pub fn abs(var: &str, ty: SimpleType, body: Term) -> Self {
        Term::Abs(var.to_string(), ty, Box::new(body))
    }

    /// Create an application.
    pub fn app(func: Term, arg: Term) -> Self {
        Term::App(Box::new(func), Box::new(arg))
    }

    /// Create a pair.
    pub fn pair(left: Term, right: Term) -> Self {
        Term::Pair(Box::new(left), Box::new(right))
    }

    /// Compute free variables in the term.
    pub fn free_vars(&self) -> Vec<String> {
        match self {
            Term::Var(x) => vec![x.clone()],
            Term::Abs(x, _, body) => body.free_vars().into_iter().filter(|v| v != x).collect(),
            Term::App(t1, t2) | Term::Pair(t1, t2) => {
                let mut fv = t1.free_vars();
                fv.extend(t2.free_vars());
                fv.sort();
                fv.dedup();
                fv
            }
            Term::Fst(t)
            | Term::Snd(t)
            | Term::Inl(t, _)
            | Term::Inr(t, _)
            | Term::Absurd(t, _) => t.free_vars(),
            Term::Case(t, x, u, y, v) => {
                let mut fv = t.free_vars();
                fv.extend(u.free_vars().into_iter().filter(|var| var != x));
                fv.extend(v.free_vars().into_iter().filter(|var| var != y));
                fv.sort();
                fv.dedup();
                fv
            }
            Term::UnitVal => vec![],
        }
    }

    /// Check if a term is a value (irreducible).
    pub fn is_value(&self) -> bool {
        match self {
            Term::Var(_) => true,
            Term::Abs(_, _, _) => true,
            Term::Pair(t1, t2) => t1.is_value() && t2.is_value(),
            Term::Inl(t, _) | Term::Inr(t, _) => t.is_value(),
            Term::UnitVal => true,
            _ => false,
        }
    }

    /// Compute term size (number of constructors).
    pub fn size(&self) -> usize {
        match self {
            Term::Var(_) | Term::UnitVal => 1,
            Term::Abs(_, _, body) => 1 + body.size(),
            Term::App(t1, t2) | Term::Pair(t1, t2) => 1 + t1.size() + t2.size(),
            Term::Fst(t)
            | Term::Snd(t)
            | Term::Inl(t, _)
            | Term::Inr(t, _)
            | Term::Absurd(t, _) => 1 + t.size(),
            Term::Case(t, _, u, _, v) => 1 + t.size() + u.size() + v.size(),
        }
    }
}

// =============================================================================
// SUBSTITUTION
// =============================================================================

/// Generate a fresh variable name not in the given set.
fn fresh_var(base: &str, avoid: &[String]) -> String {
    (0..)
        .map(|i| match i {
            0 => base.to_string(),
            _ => format!("{}{}", base, i),
        })
        .find(|candidate| !avoid.contains(candidate))
        .unwrap_or_else(|| format!("{}_{}", base, avoid.len()))
}

/// Substitute term s for variable x in term t: t[s/x].
/// Performs capture-avoiding substitution.
pub fn substitute(t: &Term, x: &str, s: &Term) -> Term {
    match t {
        Term::Var(y) => (y == x).then(|| s.clone()).unwrap_or_else(|| t.clone()),
        Term::Abs(y, ty, body) => (y == x).then(|| t.clone()).unwrap_or_else(|| {
            let fv_s = s.free_vars();
            let needs_rename = fv_s.contains(y);
            match needs_rename {
                true => {
                    let mut avoid = body.free_vars();
                    avoid.extend(fv_s);
                    avoid.push(x.to_string());
                    let y_fresh = fresh_var(y, &avoid);
                    let body_renamed = substitute(body, y, &Term::Var(y_fresh.clone()));
                    let body_subst = substitute(&body_renamed, x, s);
                    Term::Abs(y_fresh, ty.clone(), Box::new(body_subst))
                }
                false => Term::Abs(y.clone(), ty.clone(), Box::new(substitute(body, x, s))),
            }
        }),
        Term::App(t1, t2) => Term::App(
            Box::new(substitute(t1, x, s)),
            Box::new(substitute(t2, x, s)),
        ),
        Term::Pair(t1, t2) => Term::Pair(
            Box::new(substitute(t1, x, s)),
            Box::new(substitute(t2, x, s)),
        ),
        Term::Fst(t1) => Term::Fst(Box::new(substitute(t1, x, s))),
        Term::Snd(t1) => Term::Snd(Box::new(substitute(t1, x, s))),
        Term::Inl(t1, ty) => Term::Inl(Box::new(substitute(t1, x, s)), ty.clone()),
        Term::Inr(t1, ty) => Term::Inr(Box::new(substitute(t1, x, s)), ty.clone()),
        Term::Case(t0, y1, u, y2, v) => {
            let t0_sub = substitute(t0, x, s);
            let u_sub = (y1 == x)
                .then(|| u.as_ref().clone())
                .unwrap_or_else(|| substitute(u, x, s));
            let v_sub = (y2 == x)
                .then(|| v.as_ref().clone())
                .unwrap_or_else(|| substitute(v, x, s));
            Term::Case(
                Box::new(t0_sub),
                y1.clone(),
                Box::new(u_sub),
                y2.clone(),
                Box::new(v_sub),
            )
        }
        Term::UnitVal => Term::UnitVal,
        Term::Absurd(t1, ty) => Term::Absurd(Box::new(substitute(t1, x, s)), ty.clone()),
    }
}

// =============================================================================
// BETA REDUCTION
// =============================================================================

/// Perform one step of beta reduction (small-step semantics).
/// Returns None if no reduction is possible.
pub fn beta_step(t: &Term) -> Option<Term> {
    match t {
        // Beta: (\x:A. body) arg --> body[arg/x]
        Term::App(func, arg) => {
            match func.as_ref() {
                Term::Abs(x, _, body) => Some(substitute(body, x, arg)),
                _ => {
                    // Try reducing the function first
                    beta_step(func)
                        .map(|f_reduced| Term::App(Box::new(f_reduced), arg.clone()))
                        .or_else(|| {
                            // Then try reducing the argument
                            beta_step(arg)
                                .map(|a_reduced| Term::App(func.clone(), Box::new(a_reduced)))
                        })
                }
            }
        }
        // Pair projections
        Term::Fst(p) => match p.as_ref() {
            Term::Pair(t1, _) => Some(t1.as_ref().clone()),
            _ => beta_step(p).map(|p_reduced| Term::Fst(Box::new(p_reduced))),
        },
        Term::Snd(p) => match p.as_ref() {
            Term::Pair(_, t2) => Some(t2.as_ref().clone()),
            _ => beta_step(p).map(|p_reduced| Term::Snd(Box::new(p_reduced))),
        },
        // Case analysis
        Term::Case(scrutinee, x, u, y, v) => match scrutinee.as_ref() {
            Term::Inl(val, _) => Some(substitute(u, x, val)),
            Term::Inr(val, _) => Some(substitute(v, y, val)),
            _ => beta_step(scrutinee).map(|s_reduced| {
                Term::Case(
                    Box::new(s_reduced),
                    x.clone(),
                    u.clone(),
                    y.clone(),
                    v.clone(),
                )
            }),
        },
        // Under lambda (for full beta reduction)
        Term::Abs(x, ty, body) => {
            beta_step(body).map(|b_reduced| Term::Abs(x.clone(), ty.clone(), Box::new(b_reduced)))
        }
        // Pairs
        Term::Pair(t1, t2) => beta_step(t1)
            .map(|t1_reduced| Term::Pair(Box::new(t1_reduced), t2.clone()))
            .or_else(|| {
                beta_step(t2).map(|t2_reduced| Term::Pair(t1.clone(), Box::new(t2_reduced)))
            }),
        // Injections
        Term::Inl(t1, ty) => {
            beta_step(t1).map(|t1_reduced| Term::Inl(Box::new(t1_reduced), ty.clone()))
        }
        Term::Inr(t1, ty) => {
            beta_step(t1).map(|t1_reduced| Term::Inr(Box::new(t1_reduced), ty.clone()))
        }
        // No reduction possible
        Term::Var(_) | Term::UnitVal | Term::Absurd(_, _) => None,
    }
}

/// Normalize a term by repeatedly applying beta reduction.
/// Returns the normal form if one exists within max_steps.
pub fn normalize(t: &Term, max_steps: usize) -> (Term, usize) {
    (0..max_steps)
        .try_fold((t.clone(), 0usize), |(current, steps), _| {
            beta_step(&current)
                .map(|reduced| (reduced, steps + 1))
                .ok_or((current, steps))
        })
        .unwrap_or_else(|result| result)
}

/// Check if a term is in normal form (no beta redex).
pub fn is_normal_form(t: &Term) -> bool {
    beta_step(t).is_none()
}

// =============================================================================
// TYPE CHECKING
// =============================================================================

/// Typing context: maps variable names to their types.
pub type Context = HashMap<String, SimpleType>;

/// Type checking error.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeError {
    /// Variable not found in context.
    UnboundVariable(String),
    /// Expected a function type but got something else.
    NotAFunction(SimpleType),
    /// Argument type mismatch.
    TypeMismatch {
        expected: SimpleType,
        actual: SimpleType,
    },
    /// Expected a product type.
    NotAProduct(SimpleType),
    /// Expected a sum type.
    NotASum(SimpleType),
    /// Expected Empty type for absurd.
    NotEmpty(SimpleType),
}

/// Type check a term in a context.
/// Returns Ok(type) if well-typed, Err otherwise.
pub fn type_check(ctx: &Context, t: &Term) -> Result<SimpleType, TypeError> {
    match t {
        Term::Var(x) => ctx
            .get(x)
            .cloned()
            .ok_or_else(|| TypeError::UnboundVariable(x.clone())),

        Term::Abs(x, ty_x, body) => {
            let mut extended_ctx = ctx.clone();
            extended_ctx.insert(x.clone(), ty_x.clone());
            type_check(&extended_ctx, body).map(|ty_body| SimpleType::arrow(ty_x.clone(), ty_body))
        }

        Term::App(func, arg) => {
            let ty_func = type_check(ctx, func)?;
            let ty_arg = type_check(ctx, arg)?;
            match ty_func {
                SimpleType::Arrow(ty_dom, ty_cod) => (ty_dom.as_ref() == &ty_arg)
                    .then(|| ty_cod.as_ref().clone())
                    .ok_or(TypeError::TypeMismatch {
                        expected: ty_dom.as_ref().clone(),
                        actual: ty_arg,
                    }),
                other => Err(TypeError::NotAFunction(other)),
            }
        }

        Term::Pair(t1, t2) => {
            let ty1 = type_check(ctx, t1)?;
            let ty2 = type_check(ctx, t2)?;
            Ok(SimpleType::product(ty1, ty2))
        }

        Term::Fst(p) => {
            let ty_p = type_check(ctx, p)?;
            match ty_p {
                SimpleType::Product(ty1, _) => Ok(ty1.as_ref().clone()),
                other => Err(TypeError::NotAProduct(other)),
            }
        }

        Term::Snd(p) => {
            let ty_p = type_check(ctx, p)?;
            match ty_p {
                SimpleType::Product(_, ty2) => Ok(ty2.as_ref().clone()),
                other => Err(TypeError::NotAProduct(other)),
            }
        }

        Term::Inl(val, ty_sum) => {
            let ty_val = type_check(ctx, val)?;
            match ty_sum {
                SimpleType::Sum(ty_left, _) => (ty_left.as_ref() == &ty_val)
                    .then(|| ty_sum.clone())
                    .ok_or(TypeError::TypeMismatch {
                        expected: ty_left.as_ref().clone(),
                        actual: ty_val,
                    }),
                other => Err(TypeError::NotASum(other.clone())),
            }
        }

        Term::Inr(val, ty_sum) => {
            let ty_val = type_check(ctx, val)?;
            match ty_sum {
                SimpleType::Sum(_, ty_right) => (ty_right.as_ref() == &ty_val)
                    .then(|| ty_sum.clone())
                    .ok_or(TypeError::TypeMismatch {
                        expected: ty_right.as_ref().clone(),
                        actual: ty_val,
                    }),
                other => Err(TypeError::NotASum(other.clone())),
            }
        }

        Term::Case(scrutinee, x, u, y, v) => {
            let ty_scrut = type_check(ctx, scrutinee)?;
            match ty_scrut {
                SimpleType::Sum(ty_left, ty_right) => {
                    let mut ctx_left = ctx.clone();
                    ctx_left.insert(x.clone(), ty_left.as_ref().clone());
                    let ty_u = type_check(&ctx_left, u)?;

                    let mut ctx_right = ctx.clone();
                    ctx_right.insert(y.clone(), ty_right.as_ref().clone());
                    let ty_v = type_check(&ctx_right, v)?;

                    (ty_u == ty_v)
                        .then(|| ty_u.clone())
                        .ok_or(TypeError::TypeMismatch {
                            expected: ty_u,
                            actual: ty_v,
                        })
                }
                other => Err(TypeError::NotASum(other)),
            }
        }

        Term::UnitVal => Ok(SimpleType::Unit),

        Term::Absurd(proof_of_false, result_ty) => {
            let ty_proof = type_check(ctx, proof_of_false)?;
            match ty_proof {
                SimpleType::Empty => Ok(result_ty.clone()),
                other => Err(TypeError::NotEmpty(other)),
            }
        }
    }
}

// =============================================================================
// SUBJECT REDUCTION (TYPE PRESERVATION)
// =============================================================================

/// Verify subject reduction: if t : T and t --> t', then t' : T.
/// Returns Ok(()) if preservation holds, Err with the problematic terms otherwise.
pub fn verify_subject_reduction(ctx: &Context, t: &Term) -> Result<(), String> {
    let ty = type_check(ctx, t).map_err(|e| format!("Initial term ill-typed: {:?}", e))?;

    beta_step(t)
        .map(|t_reduced| {
            type_check(ctx, &t_reduced)
                .map_err(|e| format!("Reduced term ill-typed: {:?}", e))
                .and_then(|ty_reduced| {
                    (ty == ty_reduced)
                        .then(|| ())
                        .ok_or_else(|| format!("Type changed: {:?} --> {:?}", ty, ty_reduced))
                })
        })
        .unwrap_or(Ok(())) // No reduction possible, trivially holds
}

// =============================================================================
// PROGRESS
// =============================================================================

/// Progress property: a well-typed closed term is either a value or can step.
/// Returns Ok(true) if progress holds for this term.
pub fn verify_progress(t: &Term) -> Result<bool, String> {
    let ctx: Context = HashMap::new();
    type_check(&ctx, t).map_err(|e| format!("Term not well-typed: {:?}", e))?;

    let fv = t.free_vars();
    (!fv.is_empty())
        .then(|| Err(format!("Term has free variables: {:?}", fv)))
        .unwrap_or_else(|| Ok(t.is_value() || beta_step(t).is_some()))
}

// =============================================================================
// NORMALIZATION CHECK
// =============================================================================

/// Check strong normalization: can the term reach a normal form?
/// For STLC, all well-typed terms are strongly normalizing.
pub fn check_normalization(t: &Term, max_steps: usize) -> NormalizationResult {
    let (normal, steps) = normalize(t, max_steps);
    let reached_normal_form = is_normal_form(&normal);

    NormalizationResult {
        normal_form: reached_normal_form.then(|| normal.clone()),
        steps_taken: steps,
        final_term: normal,
        terminated: reached_normal_form,
    }
}

/// Result of normalization check.
#[derive(Debug, Clone)]
pub struct NormalizationResult {
    /// The normal form, if reached.
    pub normal_form: Option<Term>,
    /// Number of reduction steps taken.
    pub steps_taken: usize,
    /// Final term (may not be normal form if max steps exceeded).
    pub final_term: Term,
    /// Whether a normal form was reached.
    pub terminated: bool,
}

// =============================================================================
// CURRY-HOWARD CORRESPONDENCE
// =============================================================================

/// Logical propositions (for Curry-Howard).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Proposition {
    /// Atomic proposition.
    Atom(String),
    /// Implication: P -> Q.
    Implies(Box<Proposition>, Box<Proposition>),
    /// Conjunction: P /\ Q.
    And(Box<Proposition>, Box<Proposition>),
    /// Disjunction: P \/ Q.
    Or(Box<Proposition>, Box<Proposition>),
    /// Truth (top).
    True,
    /// Falsity (bottom).
    False,
}

/// Convert a proposition to its corresponding type (Curry-Howard).
pub fn proposition_to_type(prop: &Proposition) -> SimpleType {
    match prop {
        Proposition::Atom(a) => SimpleType::Base(a.clone()),
        Proposition::Implies(p, q) => {
            SimpleType::arrow(proposition_to_type(p), proposition_to_type(q))
        }
        Proposition::And(p, q) => {
            SimpleType::product(proposition_to_type(p), proposition_to_type(q))
        }
        Proposition::Or(p, q) => SimpleType::sum(proposition_to_type(p), proposition_to_type(q)),
        Proposition::True => SimpleType::Unit,
        Proposition::False => SimpleType::Empty,
    }
}

/// Convert a type to its corresponding proposition (inverse Curry-Howard).
pub fn type_to_proposition(ty: &SimpleType) -> Proposition {
    match ty {
        SimpleType::Base(a) => Proposition::Atom(a.clone()),
        SimpleType::Arrow(a, b) => Proposition::Implies(
            Box::new(type_to_proposition(a)),
            Box::new(type_to_proposition(b)),
        ),
        SimpleType::Product(a, b) => Proposition::And(
            Box::new(type_to_proposition(a)),
            Box::new(type_to_proposition(b)),
        ),
        SimpleType::Sum(a, b) => Proposition::Or(
            Box::new(type_to_proposition(a)),
            Box::new(type_to_proposition(b)),
        ),
        SimpleType::Unit => Proposition::True,
        SimpleType::Empty => Proposition::False,
    }
}

/// A proof-term assignment: relates propositions to their proof-terms.
#[derive(Debug, Clone)]
pub struct CurryHowardWitness {
    /// The proposition being proven.
    pub proposition: Proposition,
    /// The type corresponding to the proposition.
    pub proof_type: SimpleType,
    /// The proof term (inhabitant of the type).
    pub proof_term: Term,
}

impl CurryHowardWitness {
    /// Verify that the proof term has the correct type.
    pub fn verify(&self) -> Result<(), String> {
        let expected_ty = proposition_to_type(&self.proposition);
        let ctx: Context = HashMap::new();
        type_check(&ctx, &self.proof_term)
            .map_err(|e| format!("Proof term ill-typed: {:?}", e))
            .and_then(|actual_ty| {
                (expected_ty == actual_ty).then(|| ()).ok_or_else(|| {
                    format!(
                        "Type mismatch: expected {:?}, got {:?}",
                        expected_ty, actual_ty
                    )
                })
            })
    }
}

// =============================================================================
// SYSTEM F (POLYMORPHIC LAMBDA CALCULUS)
// =============================================================================

/// Polymorphic types (System F).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PolyType {
    /// Type variable: a, b, c, ...
    TyVar(String),
    /// Arrow type: A -> B.
    Arrow(Box<PolyType>, Box<PolyType>),
    /// Universal quantification: forall a. A.
    Forall(String, Box<PolyType>),
    /// Product type: A x B.
    Product(Box<PolyType>, Box<PolyType>),
    /// Sum type: A + B.
    Sum(Box<PolyType>, Box<PolyType>),
    /// Unit type.
    Unit,
    /// Empty type.
    Empty,
}

impl PolyType {
    /// Free type variables.
    pub fn free_type_vars(&self) -> Vec<String> {
        match self {
            PolyType::TyVar(a) => vec![a.clone()],
            PolyType::Arrow(a, b) | PolyType::Product(a, b) | PolyType::Sum(a, b) => {
                let mut fv = a.free_type_vars();
                fv.extend(b.free_type_vars());
                fv.sort();
                fv.dedup();
                fv
            }
            PolyType::Forall(a, body) => body
                .free_type_vars()
                .into_iter()
                .filter(|v| v != a)
                .collect(),
            PolyType::Unit | PolyType::Empty => vec![],
        }
    }

    /// Substitute a type for a type variable.
    pub fn type_subst(&self, var: &str, replacement: &PolyType) -> PolyType {
        match self {
            PolyType::TyVar(a) => (a == var)
                .then(|| replacement.clone())
                .unwrap_or_else(|| self.clone()),
            PolyType::Arrow(a, b) => PolyType::Arrow(
                Box::new(a.type_subst(var, replacement)),
                Box::new(b.type_subst(var, replacement)),
            ),
            PolyType::Forall(a, body) => (a == var).then(|| self.clone()).unwrap_or_else(|| {
                PolyType::Forall(a.clone(), Box::new(body.type_subst(var, replacement)))
            }),
            PolyType::Product(a, b) => PolyType::Product(
                Box::new(a.type_subst(var, replacement)),
                Box::new(b.type_subst(var, replacement)),
            ),
            PolyType::Sum(a, b) => PolyType::Sum(
                Box::new(a.type_subst(var, replacement)),
                Box::new(b.type_subst(var, replacement)),
            ),
            PolyType::Unit | PolyType::Empty => self.clone(),
        }
    }
}

/// System F terms with type abstraction and application.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SystemFTerm {
    /// Variable.
    Var(String),
    /// Term abstraction: \x:A. t.
    Abs(String, PolyType, Box<SystemFTerm>),
    /// Term application: t u.
    App(Box<SystemFTerm>, Box<SystemFTerm>),
    /// Type abstraction: /\a. t (capital lambda).
    TyAbs(String, Box<SystemFTerm>),
    /// Type application: t [A].
    TyApp(Box<SystemFTerm>, PolyType),
}

// =============================================================================
// DEPENDENT TYPES (PI AND SIGMA)
// =============================================================================

/// Universe level for dependent type theory.
pub type Level = usize;

/// Dependent types.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DependentType {
    /// Type universe at level n: Type_n.
    Universe(Level),
    /// Variable (de Bruijn index).
    Var(usize),
    /// Pi type (dependent function): (x : A) -> B(x).
    Pi(Box<DependentType>, Box<DependentType>),
    /// Sigma type (dependent pair): (x : A) * B(x).
    Sigma(Box<DependentType>, Box<DependentType>),
    /// Arrow (non-dependent function, sugar for Pi where B doesn't use x).
    Arrow(Box<DependentType>, Box<DependentType>),
    /// Product (non-dependent pair).
    Product(Box<DependentType>, Box<DependentType>),
    /// Unit type.
    Unit,
    /// Empty type.
    Empty,
    /// Natural numbers.
    Nat,
}

impl DependentType {
    /// Check universe hierarchy: Type_i : Type_{i+1}.
    pub fn universe_level(&self) -> Option<Level> {
        match self {
            DependentType::Universe(n) => Some(*n),
            _ => None,
        }
    }

    /// Check if this type is well-formed in a given universe.
    pub fn max_universe(&self) -> Level {
        match self {
            DependentType::Universe(n) => *n + 1,
            DependentType::Pi(a, b)
            | DependentType::Sigma(a, b)
            | DependentType::Arrow(a, b)
            | DependentType::Product(a, b) => a.max_universe().max(b.max_universe()),
            DependentType::Var(_)
            | DependentType::Unit
            | DependentType::Empty
            | DependentType::Nat => 0,
        }
    }

    /// Check if this type can inhabit the given universe level.
    pub fn inhabits_universe(&self, level: Level) -> bool {
        self.max_universe() <= level
    }
}

/// Dependent type terms.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DependentTerm {
    /// Variable (de Bruijn index).
    Var(usize),
    /// Lambda abstraction: \(x : A). t.
    Lam(Box<DependentType>, Box<DependentTerm>),
    /// Application: t u.
    App(Box<DependentTerm>, Box<DependentTerm>),
    /// Dependent pair: (t, u) : (x : A) * B.
    Pair(Box<DependentTerm>, Box<DependentTerm>),
    /// First projection: fst p.
    Fst(Box<DependentTerm>),
    /// Second projection: snd p.
    Snd(Box<DependentTerm>),
    /// Type annotation: t : A.
    Ann(Box<DependentTerm>, Box<DependentType>),
    /// Unit value.
    Unit,
    /// Zero.
    Zero,
    /// Successor: S n.
    Succ(Box<DependentTerm>),
    /// Nat elimination (recursor).
    NatRec {
        motive: Box<DependentType>,
        base: Box<DependentTerm>,
        step: Box<DependentTerm>,
        scrutinee: Box<DependentTerm>,
    },
}

// =============================================================================
// PROOF SEARCH (SIMPLE)
// =============================================================================

/// Attempt to find a proof (inhabitant) for a given type.
/// Uses a simple proof search strategy.
pub fn proof_search(ctx: &Context, goal: &SimpleType, depth: usize) -> Option<Term> {
    (depth == 0).then(|| None).unwrap_or_else(|| {
        // Try to find a variable of the right type
        let from_ctx = ctx
            .iter()
            .find(|(_, ty)| *ty == goal)
            .map(|(name, _)| Term::Var(name.clone()));

        from_ctx.or_else(|| {
            match goal {
                SimpleType::Arrow(dom, cod) => {
                    // To prove A -> B, assume A and prove B
                    let fresh_name = fresh_var("x", &ctx.keys().cloned().collect::<Vec<_>>());
                    let mut extended = ctx.clone();
                    extended.insert(fresh_name.clone(), dom.as_ref().clone());
                    proof_search(&extended, cod, depth - 1)
                        .map(|body| Term::Abs(fresh_name, dom.as_ref().clone(), Box::new(body)))
                }
                SimpleType::Product(a, b) => {
                    // To prove A x B, prove A and prove B
                    proof_search(ctx, a, depth - 1).and_then(|proof_a| {
                        proof_search(ctx, b, depth - 1)
                            .map(|proof_b| Term::Pair(Box::new(proof_a), Box::new(proof_b)))
                    })
                }
                SimpleType::Unit => Some(Term::UnitVal),
                SimpleType::Sum(a, _b) => {
                    // Try left injection first
                    proof_search(ctx, a, depth - 1)
                        .map(|proof_a| Term::Inl(Box::new(proof_a), goal.clone()))
                }
                _ => {
                    // Try applying functions in context
                    ctx.iter()
                        .filter_map(|(name, ty)| match ty {
                            SimpleType::Arrow(dom, cod) if cod.as_ref() == goal => {
                                proof_search(ctx, dom, depth - 1).map(|arg| {
                                    Term::App(Box::new(Term::Var(name.clone())), Box::new(arg))
                                })
                            }
                            _ => None,
                        })
                        .next()
                }
            }
        })
    })
}

// =============================================================================
// TESTS
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn nat_ty() -> SimpleType {
        SimpleType::base("Nat")
    }

    fn bool_ty() -> SimpleType {
        SimpleType::base("Bool")
    }

    #[test]
    fn test_simple_type_depth() {
        let t1 = nat_ty();
        assert_eq!(t1.depth(), 0);

        let t2 = SimpleType::arrow(nat_ty(), bool_ty());
        assert_eq!(t2.depth(), 1);

        let t3 = SimpleType::arrow(
            SimpleType::arrow(nat_ty(), nat_ty()),
            SimpleType::arrow(nat_ty(), bool_ty()),
        );
        assert_eq!(t3.depth(), 2);
    }

    #[test]
    fn test_free_vars() {
        let x = Term::var("x");
        assert_eq!(x.free_vars(), vec!["x".to_string()]);

        let lam = Term::abs("x", nat_ty(), Term::var("x"));
        assert!(lam.free_vars().is_empty());

        let lam_y = Term::abs("x", nat_ty(), Term::var("y"));
        assert_eq!(lam_y.free_vars(), vec!["y".to_string()]);
    }

    #[test]
    fn test_substitution_simple() {
        // (\x. x)[y/z] = \x. x (no capture)
        let lam_x = Term::abs("x", nat_ty(), Term::var("x"));
        let result = substitute(&lam_x, "z", &Term::var("y"));
        assert_eq!(result, lam_x);
    }

    #[test]
    fn test_substitution_in_free_var() {
        // (\x. y)[z/y] = \x. z
        let lam = Term::abs("x", nat_ty(), Term::var("y"));
        let result = substitute(&lam, "y", &Term::var("z"));
        match result {
            Term::Abs(_, _, body) => {
                assert_eq!(*body, Term::var("z"));
            }
            _ => panic!("Expected abstraction"),
        }
    }

    #[test]
    fn test_beta_reduction() {
        // (\x:Nat. x) y --> y
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        let app = Term::app(id, Term::var("y"));
        let reduced = beta_step(&app).unwrap();
        assert_eq!(reduced, Term::var("y"));
    }

    #[test]
    fn test_normalization() {
        // ((\x. \y. x) a) b --> a
        let k = Term::abs("x", nat_ty(), Term::abs("y", nat_ty(), Term::var("x")));
        let app = Term::app(Term::app(k, Term::var("a")), Term::var("b"));
        let (normal, steps) = normalize(&app, 100);
        assert_eq!(normal, Term::var("a"));
        assert!(steps >= 2);
    }

    #[test]
    fn test_type_check_identity() {
        // \x:Nat. x : Nat -> Nat
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        let ctx = HashMap::new();
        let ty = type_check(&ctx, &id).unwrap();
        assert_eq!(ty, SimpleType::arrow(nat_ty(), nat_ty()));
    }

    #[test]
    fn test_type_check_application() {
        // (\x:Nat. x) y where y:Nat should type-check to Nat
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        let app = Term::app(id, Term::var("y"));
        let mut ctx = HashMap::new();
        ctx.insert("y".to_string(), nat_ty());
        let ty = type_check(&ctx, &app).unwrap();
        assert_eq!(ty, nat_ty());
    }

    #[test]
    fn test_type_error_unbound() {
        let x = Term::var("x");
        let ctx = HashMap::new();
        let result = type_check(&ctx, &x);
        assert!(matches!(result, Err(TypeError::UnboundVariable(_))));
    }

    #[test]
    fn test_type_error_mismatch() {
        // (\x:Nat. x) applied to Bool-typed variable
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        let app = Term::app(id, Term::var("y"));
        let mut ctx = HashMap::new();
        ctx.insert("y".to_string(), bool_ty());
        let result = type_check(&ctx, &app);
        assert!(matches!(result, Err(TypeError::TypeMismatch { .. })));
    }

    #[test]
    fn test_subject_reduction() {
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        let app = Term::app(id, Term::var("y"));
        let mut ctx = HashMap::new();
        ctx.insert("y".to_string(), nat_ty());
        assert!(verify_subject_reduction(&ctx, &app).is_ok());
    }

    #[test]
    fn test_pair_type_check() {
        // (x, y) : Nat x Bool
        let pair = Term::pair(Term::var("x"), Term::var("y"));
        let mut ctx = HashMap::new();
        ctx.insert("x".to_string(), nat_ty());
        ctx.insert("y".to_string(), bool_ty());
        let ty = type_check(&ctx, &pair).unwrap();
        assert_eq!(ty, SimpleType::product(nat_ty(), bool_ty()));
    }

    #[test]
    fn test_fst_snd_reduction() {
        // fst (a, b) --> a
        let pair = Term::pair(Term::var("a"), Term::var("b"));
        let fst = Term::Fst(Box::new(pair));
        let reduced = beta_step(&fst).unwrap();
        assert_eq!(reduced, Term::var("a"));
    }

    #[test]
    fn test_curry_howard_implication() {
        // P -> P corresponds to A -> A
        let prop = Proposition::Implies(
            Box::new(Proposition::Atom("P".to_string())),
            Box::new(Proposition::Atom("P".to_string())),
        );
        let ty = proposition_to_type(&prop);
        assert_eq!(
            ty,
            SimpleType::arrow(SimpleType::base("P"), SimpleType::base("P"))
        );
    }

    #[test]
    fn test_curry_howard_witness() {
        // Proof of P -> P is \x:P. x
        let prop = Proposition::Implies(
            Box::new(Proposition::Atom("P".to_string())),
            Box::new(Proposition::Atom("P".to_string())),
        );
        let proof = Term::abs("x", SimpleType::base("P"), Term::var("x"));
        let witness = CurryHowardWitness {
            proposition: prop,
            proof_type: SimpleType::arrow(SimpleType::base("P"), SimpleType::base("P")),
            proof_term: proof,
        };
        assert!(witness.verify().is_ok());
    }

    #[test]
    fn test_system_f_type_subst() {
        // (a -> a)[Nat/a] = Nat -> Nat
        let ty = PolyType::Arrow(
            Box::new(PolyType::TyVar("a".to_string())),
            Box::new(PolyType::TyVar("a".to_string())),
        );
        let subst = ty.type_subst("a", &PolyType::TyVar("Nat".to_string()));
        assert_eq!(
            subst,
            PolyType::Arrow(
                Box::new(PolyType::TyVar("Nat".to_string())),
                Box::new(PolyType::TyVar("Nat".to_string())),
            )
        );
    }

    #[test]
    fn test_dependent_type_universe() {
        let u0 = DependentType::Universe(0);
        let u1 = DependentType::Universe(1);
        assert_eq!(u0.max_universe(), 1);
        assert_eq!(u1.max_universe(), 2);
        assert!(u0.inhabits_universe(1));
        assert!(!u1.inhabits_universe(1));
    }

    #[test]
    fn test_proof_search_identity() {
        // Can we find a proof of A -> A?
        let goal = SimpleType::arrow(SimpleType::base("A"), SimpleType::base("A"));
        let ctx = HashMap::new();
        let proof = proof_search(&ctx, &goal, 5);
        assert!(proof.is_some());
        // Should be \x:A. x
        let p = proof.unwrap();
        assert!(matches!(p, Term::Abs(_, _, _)));
    }

    #[test]
    fn test_proof_search_from_context() {
        // With A in context, can we prove A?
        let mut ctx = HashMap::new();
        ctx.insert("assumption".to_string(), SimpleType::base("A"));
        let proof = proof_search(&ctx, &SimpleType::base("A"), 5);
        assert!(proof.is_some());
        assert_eq!(proof.unwrap(), Term::var("assumption"));
    }

    #[test]
    fn test_unit_inhabitant() {
        let ctx = HashMap::new();
        let proof = proof_search(&ctx, &SimpleType::Unit, 5);
        assert!(proof.is_some());
        assert_eq!(proof.unwrap(), Term::UnitVal);
    }

    #[test]
    fn test_is_normal_form() {
        // \x. x is in normal form
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        assert!(is_normal_form(&id));

        // (\x. x) y is not in normal form
        let app = Term::app(id.clone(), Term::var("y"));
        assert!(!is_normal_form(&app));
    }

    #[test]
    fn test_progress_closed_term() {
        // (\x:Nat. x) is a value, so progress holds
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        assert!(verify_progress(&id).unwrap());
    }

    #[test]
    fn test_normalization_result() {
        // (\x. x) y should normalize to y in one step
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        let app = Term::app(id, Term::var("y"));
        // Need y in context for type checking in a general term
        // but for normalization we just reduce
        let result = check_normalization(&app, 10);
        assert!(result.terminated);
        assert_eq!(result.steps_taken, 1);
        assert_eq!(result.final_term, Term::var("y"));
    }

    #[test]
    fn test_case_analysis_reduction() {
        // case (inl a) of inl x => x | inr y => y --> a
        let scrutinee = Term::Inl(
            Box::new(Term::var("a")),
            SimpleType::sum(nat_ty(), bool_ty()),
        );
        let case_term = Term::Case(
            Box::new(scrutinee),
            "x".to_string(),
            Box::new(Term::var("x")),
            "y".to_string(),
            Box::new(Term::var("y")),
        );
        let reduced = beta_step(&case_term).unwrap();
        assert_eq!(reduced, Term::var("a"));
    }

    #[test]
    fn test_type_to_proposition_roundtrip() {
        let prop = Proposition::Implies(
            Box::new(Proposition::And(
                Box::new(Proposition::Atom("A".to_string())),
                Box::new(Proposition::Atom("B".to_string())),
            )),
            Box::new(Proposition::Atom("A".to_string())),
        );
        let ty = proposition_to_type(&prop);
        let prop_back = type_to_proposition(&ty);
        assert_eq!(prop, prop_back);
    }

    #[test]
    fn test_poly_type_free_vars() {
        // forall a. a -> b has free variable b
        let ty = PolyType::Forall(
            "a".to_string(),
            Box::new(PolyType::Arrow(
                Box::new(PolyType::TyVar("a".to_string())),
                Box::new(PolyType::TyVar("b".to_string())),
            )),
        );
        let fv = ty.free_type_vars();
        assert_eq!(fv, vec!["b".to_string()]);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l448_type_theory__type_theory.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__type_theory.rs bytes=33216 sha256=7461bad249ddf2aadc94d29a3fb8744ec4980cb105b8098f80b12eae83ee2fb2

use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SimpleType {
    Base(String),
    Arrow(Box<SimpleType>, Box<SimpleType>),
    Product(Box<SimpleType>, Box<SimpleType>),
    Sum(Box<SimpleType>, Box<SimpleType>),
    Unit,
    Empty,
}

impl SimpleType {
    pub fn base(name: &str) -> Self {
        SimpleType::Base(name.to_string())
    }

    pub fn arrow(dom: SimpleType, cod: SimpleType) -> Self {
        SimpleType::Arrow(Box::new(dom), Box::new(cod))
    }

    pub fn product(left: SimpleType, right: SimpleType) -> Self {
        SimpleType::Product(Box::new(left), Box::new(right))
    }

    pub fn sum(left: SimpleType, right: SimpleType) -> Self {
        SimpleType::Sum(Box::new(left), Box::new(right))
    }

    pub fn depth(&self) -> usize {
        match self {
            SimpleType::Base(_) | SimpleType::Unit | SimpleType::Empty => 0,
            SimpleType::Arrow(a, b) | SimpleType::Product(a, b) | SimpleType::Sum(a, b) => {
                1 + a.depth().max(b.depth())
            }
        }
    }

    pub fn size(&self) -> usize {
        match self {
            SimpleType::Base(_) | SimpleType::Unit | SimpleType::Empty => 1,
            SimpleType::Arrow(a, b) | SimpleType::Product(a, b) | SimpleType::Sum(a, b) => {
                1 + a.size() + b.size()
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    Var(String),
    Abs(String, SimpleType, Box<Term>),
    App(Box<Term>, Box<Term>),
    Pair(Box<Term>, Box<Term>),
    Fst(Box<Term>),
    Snd(Box<Term>),
    Inl(Box<Term>, SimpleType),
    Inr(Box<Term>, SimpleType),
    Case(Box<Term>, String, Box<Term>, String, Box<Term>),
    UnitVal,
    Absurd(Box<Term>, SimpleType),
}

impl Term {
    pub fn var(name: &str) -> Self {
        Term::Var(name.to_string())
    }

    pub fn abs(var: &str, ty: SimpleType, body: Term) -> Self {
        Term::Abs(var.to_string(), ty, Box::new(body))
    }

    pub fn app(func: Term, arg: Term) -> Self {
        Term::App(Box::new(func), Box::new(arg))
    }

    pub fn pair(left: Term, right: Term) -> Self {
        Term::Pair(Box::new(left), Box::new(right))
    }

    pub fn free_vars(&self) -> Vec<String> {
        match self {
            Term::Var(x) => vec![x.clone()],
            Term::Abs(x, _, body) => body.free_vars().into_iter().filter(|v| v != x).collect(),
            Term::App(t1, t2) | Term::Pair(t1, t2) => {
                let mut fv = t1.free_vars();
                fv.extend(t2.free_vars());
                fv.sort();
                fv.dedup();
                fv
            }
            Term::Fst(t)
            | Term::Snd(t)
            | Term::Inl(t, _)
            | Term::Inr(t, _)
            | Term::Absurd(t, _) => t.free_vars(),
            Term::Case(t, x, u, y, v) => {
                let mut fv = t.free_vars();
                fv.extend(u.free_vars().into_iter().filter(|var| var != x));
                fv.extend(v.free_vars().into_iter().filter(|var| var != y));
                fv.sort();
                fv.dedup();
                fv
            }
            Term::UnitVal => vec![],
        }
    }

    pub fn is_value(&self) -> bool {
        match self {
            Term::Var(_) => true,
            Term::Abs(_, _, _) => true,
            Term::Pair(t1, t2) => t1.is_value() && t2.is_value(),
            Term::Inl(t, _) | Term::Inr(t, _) => t.is_value(),
            Term::UnitVal => true,
            _ => false,
        }
    }

    pub fn size(&self) -> usize {
        match self {
            Term::Var(_) | Term::UnitVal => 1,
            Term::Abs(_, _, body) => 1 + body.size(),
            Term::App(t1, t2) | Term::Pair(t1, t2) => 1 + t1.size() + t2.size(),
            Term::Fst(t)
            | Term::Snd(t)
            | Term::Inl(t, _)
            | Term::Inr(t, _)
            | Term::Absurd(t, _) => 1 + t.size(),
            Term::Case(t, _, u, _, v) => 1 + t.size() + u.size() + v.size(),
        }
    }
}

fn fresh_var(base: &str, avoid: &[String]) -> String {
    (0..)
        .map(|i| match i {
            0 => base.to_string(),
            _ => format!("{}{}", base, i),
        })
        .find(|candidate| !avoid.contains(candidate))
        .unwrap_or_else(|| format!("{}_{}", base, avoid.len()))
}

pub fn substitute(t: &Term, x: &str, s: &Term) -> Term {
    match t {
        Term::Var(y) => (y == x).then(|| s.clone()).unwrap_or_else(|| t.clone()),
        Term::Abs(y, ty, body) => (y == x).then(|| t.clone()).unwrap_or_else(|| {
            let fv_s = s.free_vars();
            let needs_rename = fv_s.contains(y);
            match needs_rename {
                true => {
                    let mut avoid = body.free_vars();
                    avoid.extend(fv_s);
                    avoid.push(x.to_string());
                    let y_fresh = fresh_var(y, &avoid);
                    let body_renamed = substitute(body, y, &Term::Var(y_fresh.clone()));
                    let body_subst = substitute(&body_renamed, x, s);
                    Term::Abs(y_fresh, ty.clone(), Box::new(body_subst))
                }
                false => Term::Abs(y.clone(), ty.clone(), Box::new(substitute(body, x, s))),
            }
        }),
        Term::App(t1, t2) => Term::App(
            Box::new(substitute(t1, x, s)),
            Box::new(substitute(t2, x, s)),
        ),
        Term::Pair(t1, t2) => Term::Pair(
            Box::new(substitute(t1, x, s)),
            Box::new(substitute(t2, x, s)),
        ),
        Term::Fst(t1) => Term::Fst(Box::new(substitute(t1, x, s))),
        Term::Snd(t1) => Term::Snd(Box::new(substitute(t1, x, s))),
        Term::Inl(t1, ty) => Term::Inl(Box::new(substitute(t1, x, s)), ty.clone()),
        Term::Inr(t1, ty) => Term::Inr(Box::new(substitute(t1, x, s)), ty.clone()),
        Term::Case(t0, y1, u, y2, v) => {
            let t0_sub = substitute(t0, x, s);
            let u_sub = (y1 == x)
                .then(|| u.as_ref().clone())
                .unwrap_or_else(|| substitute(u, x, s));
            let v_sub = (y2 == x)
                .then(|| v.as_ref().clone())
                .unwrap_or_else(|| substitute(v, x, s));
            Term::Case(
                Box::new(t0_sub),
                y1.clone(),
                Box::new(u_sub),
                y2.clone(),
                Box::new(v_sub),
            )
        }
        Term::UnitVal => Term::UnitVal,
        Term::Absurd(t1, ty) => Term::Absurd(Box::new(substitute(t1, x, s)), ty.clone()),
    }
}

pub fn beta_step(t: &Term) -> Option<Term> {
    match t {
        Term::App(func, arg) => {
            match func.as_ref() {
                Term::Abs(x, _, body) => Some(substitute(body, x, arg)),
                _ => {
                    beta_step(func)
                        .map(|f_reduced| Term::App(Box::new(f_reduced), arg.clone()))
                        .or_else(|| {
                            beta_step(arg)
                                .map(|a_reduced| Term::App(func.clone(), Box::new(a_reduced)))
                        })
                }
            }
        }
        Term::Fst(p) => match p.as_ref() {
            Term::Pair(t1, _) => Some(t1.as_ref().clone()),
            _ => beta_step(p).map(|p_reduced| Term::Fst(Box::new(p_reduced))),
        },
        Term::Snd(p) => match p.as_ref() {
            Term::Pair(_, t2) => Some(t2.as_ref().clone()),
            _ => beta_step(p).map(|p_reduced| Term::Snd(Box::new(p_reduced))),
        },
        Term::Case(scrutinee, x, u, y, v) => match scrutinee.as_ref() {
            Term::Inl(val, _) => Some(substitute(u, x, val)),
            Term::Inr(val, _) => Some(substitute(v, y, val)),
            _ => beta_step(scrutinee).map(|s_reduced| {
                Term::Case(
                    Box::new(s_reduced),
                    x.clone(),
                    u.clone(),
                    y.clone(),
                    v.clone(),
                )
            }),
        },
        Term::Abs(x, ty, body) => {
            beta_step(body).map(|b_reduced| Term::Abs(x.clone(), ty.clone(), Box::new(b_reduced)))
        }
        Term::Pair(t1, t2) => beta_step(t1)
            .map(|t1_reduced| Term::Pair(Box::new(t1_reduced), t2.clone()))
            .or_else(|| {
                beta_step(t2).map(|t2_reduced| Term::Pair(t1.clone(), Box::new(t2_reduced)))
            }),
        Term::Inl(t1, ty) => {
            beta_step(t1).map(|t1_reduced| Term::Inl(Box::new(t1_reduced), ty.clone()))
        }
        Term::Inr(t1, ty) => {
            beta_step(t1).map(|t1_reduced| Term::Inr(Box::new(t1_reduced), ty.clone()))
        }
        Term::Var(_) | Term::UnitVal | Term::Absurd(_, _) => None,
    }
}

pub fn normalize(t: &Term, max_steps: usize) -> (Term, usize) {
    (0..max_steps)
        .try_fold((t.clone(), 0usize), |(current, steps), _| {
            beta_step(&current)
                .map(|reduced| (reduced, steps + 1))
                .ok_or((current, steps))
        })
        .unwrap_or_else(|result| result)
}

pub fn is_normal_form(t: &Term) -> bool {
    beta_step(t).is_none()
}

pub type Context = HashMap<String, SimpleType>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeError {
    UnboundVariable(String),
    NotAFunction(SimpleType),
    TypeMismatch {
        expected: SimpleType,
        actual: SimpleType,
    },
    NotAProduct(SimpleType),
    NotASum(SimpleType),
    NotEmpty(SimpleType),
}

pub fn type_check(ctx: &Context, t: &Term) -> Result<SimpleType, TypeError> {
    match t {
        Term::Var(x) => ctx
            .get(x)
            .cloned()
            .ok_or_else(|| TypeError::UnboundVariable(x.clone())),

        Term::Abs(x, ty_x, body) => {
            let mut extended_ctx = ctx.clone();
            extended_ctx.insert(x.clone(), ty_x.clone());
            type_check(&extended_ctx, body).map(|ty_body| SimpleType::arrow(ty_x.clone(), ty_body))
        }

        Term::App(func, arg) => {
            let ty_func = type_check(ctx, func)?;
            let ty_arg = type_check(ctx, arg)?;
            match ty_func {
                SimpleType::Arrow(ty_dom, ty_cod) => (ty_dom.as_ref() == &ty_arg)
                    .then(|| ty_cod.as_ref().clone())
                    .ok_or(TypeError::TypeMismatch {
                        expected: ty_dom.as_ref().clone(),
                        actual: ty_arg,
                    }),
                other => Err(TypeError::NotAFunction(other)),
            }
        }

        Term::Pair(t1, t2) => {
            let ty1 = type_check(ctx, t1)?;
            let ty2 = type_check(ctx, t2)?;
            Ok(SimpleType::product(ty1, ty2))
        }

        Term::Fst(p) => {
            let ty_p = type_check(ctx, p)?;
            match ty_p {
                SimpleType::Product(ty1, _) => Ok(ty1.as_ref().clone()),
                other => Err(TypeError::NotAProduct(other)),
            }
        }

        Term::Snd(p) => {
            let ty_p = type_check(ctx, p)?;
            match ty_p {
                SimpleType::Product(_, ty2) => Ok(ty2.as_ref().clone()),
                other => Err(TypeError::NotAProduct(other)),
            }
        }

        Term::Inl(val, ty_sum) => {
            let ty_val = type_check(ctx, val)?;
            match ty_sum {
                SimpleType::Sum(ty_left, _) => (ty_left.as_ref() == &ty_val)
                    .then(|| ty_sum.clone())
                    .ok_or(TypeError::TypeMismatch {
                        expected: ty_left.as_ref().clone(),
                        actual: ty_val,
                    }),
                other => Err(TypeError::NotASum(other.clone())),
            }
        }

        Term::Inr(val, ty_sum) => {
            let ty_val = type_check(ctx, val)?;
            match ty_sum {
                SimpleType::Sum(_, ty_right) => (ty_right.as_ref() == &ty_val)
                    .then(|| ty_sum.clone())
                    .ok_or(TypeError::TypeMismatch {
                        expected: ty_right.as_ref().clone(),
                        actual: ty_val,
                    }),
                other => Err(TypeError::NotASum(other.clone())),
            }
        }

        Term::Case(scrutinee, x, u, y, v) => {
            let ty_scrut = type_check(ctx, scrutinee)?;
            match ty_scrut {
                SimpleType::Sum(ty_left, ty_right) => {
                    let mut ctx_left = ctx.clone();
                    ctx_left.insert(x.clone(), ty_left.as_ref().clone());
                    let ty_u = type_check(&ctx_left, u)?;

                    let mut ctx_right = ctx.clone();
                    ctx_right.insert(y.clone(), ty_right.as_ref().clone());
                    let ty_v = type_check(&ctx_right, v)?;

                    (ty_u == ty_v)
                        .then(|| ty_u.clone())
                        .ok_or(TypeError::TypeMismatch {
                            expected: ty_u,
                            actual: ty_v,
                        })
                }
                other => Err(TypeError::NotASum(other)),
            }
        }

        Term::UnitVal => Ok(SimpleType::Unit),

        Term::Absurd(proof_of_false, result_ty) => {
            let ty_proof = type_check(ctx, proof_of_false)?;
            match ty_proof {
                SimpleType::Empty => Ok(result_ty.clone()),
                other => Err(TypeError::NotEmpty(other)),
            }
        }
    }
}

pub fn verify_subject_reduction(ctx: &Context, t: &Term) -> Result<(), String> {
    let ty = type_check(ctx, t).map_err(|e| format!("Initial term ill-typed: {:?}", e))?;

    beta_step(t)
        .map(|t_reduced| {
            type_check(ctx, &t_reduced)
                .map_err(|e| format!("Reduced term ill-typed: {:?}", e))
                .and_then(|ty_reduced| {
                    (ty == ty_reduced)
                        .then(|| ())
                        .ok_or_else(|| format!("Type changed: {:?} --> {:?}", ty, ty_reduced))
                })
        })
        .unwrap_or(Ok(())) // No reduction possible, trivially holds
}

pub fn verify_progress(t: &Term) -> Result<bool, String> {
    let ctx: Context = HashMap::new();
    type_check(&ctx, t).map_err(|e| format!("Term not well-typed: {:?}", e))?;

    let fv = t.free_vars();
    (!fv.is_empty())
        .then(|| Err(format!("Term has free variables: {:?}", fv)))
        .unwrap_or_else(|| Ok(t.is_value() || beta_step(t).is_some()))
}

pub fn check_normalization(t: &Term, max_steps: usize) -> NormalizationResult {
    let (normal, steps) = normalize(t, max_steps);
    let reached_normal_form = is_normal_form(&normal);

    NormalizationResult {
        normal_form: reached_normal_form.then(|| normal.clone()),
        steps_taken: steps,
        final_term: normal,
        terminated: reached_normal_form,
    }
}

#[derive(Debug, Clone)]
pub struct NormalizationResult {
    pub normal_form: Option<Term>,
    pub steps_taken: usize,
    pub final_term: Term,
    pub terminated: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Proposition {
    Atom(String),
    Implies(Box<Proposition>, Box<Proposition>),
    And(Box<Proposition>, Box<Proposition>),
    Or(Box<Proposition>, Box<Proposition>),
    True,
    False,
}

pub fn proposition_to_type(prop: &Proposition) -> SimpleType {
    match prop {
        Proposition::Atom(a) => SimpleType::Base(a.clone()),
        Proposition::Implies(p, q) => {
            SimpleType::arrow(proposition_to_type(p), proposition_to_type(q))
        }
        Proposition::And(p, q) => {
            SimpleType::product(proposition_to_type(p), proposition_to_type(q))
        }
        Proposition::Or(p, q) => SimpleType::sum(proposition_to_type(p), proposition_to_type(q)),
        Proposition::True => SimpleType::Unit,
        Proposition::False => SimpleType::Empty,
    }
}

pub fn type_to_proposition(ty: &SimpleType) -> Proposition {
    match ty {
        SimpleType::Base(a) => Proposition::Atom(a.clone()),
        SimpleType::Arrow(a, b) => Proposition::Implies(
            Box::new(type_to_proposition(a)),
            Box::new(type_to_proposition(b)),
        ),
        SimpleType::Product(a, b) => Proposition::And(
            Box::new(type_to_proposition(a)),
            Box::new(type_to_proposition(b)),
        ),
        SimpleType::Sum(a, b) => Proposition::Or(
            Box::new(type_to_proposition(a)),
            Box::new(type_to_proposition(b)),
        ),
        SimpleType::Unit => Proposition::True,
        SimpleType::Empty => Proposition::False,
    }
}

#[derive(Debug, Clone)]
pub struct CurryHowardWitness {
    pub proposition: Proposition,
    pub proof_type: SimpleType,
    pub proof_term: Term,
}

impl CurryHowardWitness {
    pub fn verify(&self) -> Result<(), String> {
        let expected_ty = proposition_to_type(&self.proposition);
        let ctx: Context = HashMap::new();
        type_check(&ctx, &self.proof_term)
            .map_err(|e| format!("Proof term ill-typed: {:?}", e))
            .and_then(|actual_ty| {
                (expected_ty == actual_ty).then(|| ()).ok_or_else(|| {
                    format!(
                        "Type mismatch: expected {:?}, got {:?}",
                        expected_ty, actual_ty
                    )
                })
            })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PolyType {
    TyVar(String),
    Arrow(Box<PolyType>, Box<PolyType>),
    Forall(String, Box<PolyType>),
    Product(Box<PolyType>, Box<PolyType>),
    Sum(Box<PolyType>, Box<PolyType>),
    Unit,
    Empty,
}

impl PolyType {
    pub fn free_type_vars(&self) -> Vec<String> {
        match self {
            PolyType::TyVar(a) => vec![a.clone()],
            PolyType::Arrow(a, b) | PolyType::Product(a, b) | PolyType::Sum(a, b) => {
                let mut fv = a.free_type_vars();
                fv.extend(b.free_type_vars());
                fv.sort();
                fv.dedup();
                fv
            }
            PolyType::Forall(a, body) => body
                .free_type_vars()
                .into_iter()
                .filter(|v| v != a)
                .collect(),
            PolyType::Unit | PolyType::Empty => vec![],
        }
    }

    pub fn type_subst(&self, var: &str, replacement: &PolyType) -> PolyType {
        match self {
            PolyType::TyVar(a) => (a == var)
                .then(|| replacement.clone())
                .unwrap_or_else(|| self.clone()),
            PolyType::Arrow(a, b) => PolyType::Arrow(
                Box::new(a.type_subst(var, replacement)),
                Box::new(b.type_subst(var, replacement)),
            ),
            PolyType::Forall(a, body) => (a == var).then(|| self.clone()).unwrap_or_else(|| {
                PolyType::Forall(a.clone(), Box::new(body.type_subst(var, replacement)))
            }),
            PolyType::Product(a, b) => PolyType::Product(
                Box::new(a.type_subst(var, replacement)),
                Box::new(b.type_subst(var, replacement)),
            ),
            PolyType::Sum(a, b) => PolyType::Sum(
                Box::new(a.type_subst(var, replacement)),
                Box::new(b.type_subst(var, replacement)),
            ),
            PolyType::Unit | PolyType::Empty => self.clone(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SystemFTerm {
    Var(String),
    Abs(String, PolyType, Box<SystemFTerm>),
    App(Box<SystemFTerm>, Box<SystemFTerm>),
    TyAbs(String, Box<SystemFTerm>),
    TyApp(Box<SystemFTerm>, PolyType),
}

pub type Level = usize;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DependentType {
    Universe(Level),
    Var(usize),
    Pi(Box<DependentType>, Box<DependentType>),
    Sigma(Box<DependentType>, Box<DependentType>),
    Arrow(Box<DependentType>, Box<DependentType>),
    Product(Box<DependentType>, Box<DependentType>),
    Unit,
    Empty,
    Nat,
}

impl DependentType {
    pub fn universe_level(&self) -> Option<Level> {
        match self {
            DependentType::Universe(n) => Some(*n),
            _ => None,
        }
    }

    pub fn max_universe(&self) -> Level {
        match self {
            DependentType::Universe(n) => *n + 1,
            DependentType::Pi(a, b)
            | DependentType::Sigma(a, b)
            | DependentType::Arrow(a, b)
            | DependentType::Product(a, b) => a.max_universe().max(b.max_universe()),
            DependentType::Var(_)
            | DependentType::Unit
            | DependentType::Empty
            | DependentType::Nat => 0,
        }
    }

    pub fn inhabits_universe(&self, level: Level) -> bool {
        self.max_universe() <= level
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DependentTerm {
    Var(usize),
    Lam(Box<DependentType>, Box<DependentTerm>),
    App(Box<DependentTerm>, Box<DependentTerm>),
    Pair(Box<DependentTerm>, Box<DependentTerm>),
    Fst(Box<DependentTerm>),
    Snd(Box<DependentTerm>),
    Ann(Box<DependentTerm>, Box<DependentType>),
    Unit,
    Zero,
    Succ(Box<DependentTerm>),
    NatRec {
        motive: Box<DependentType>,
        base: Box<DependentTerm>,
        step: Box<DependentTerm>,
        scrutinee: Box<DependentTerm>,
    },
}

pub fn proof_search(ctx: &Context, goal: &SimpleType, depth: usize) -> Option<Term> {
    (depth == 0).then(|| None).unwrap_or_else(|| {
        let from_ctx = ctx
            .iter()
            .find(|(_, ty)| *ty == goal)
            .map(|(name, _)| Term::Var(name.clone()));

        from_ctx.or_else(|| {
            match goal {
                SimpleType::Arrow(dom, cod) => {
                    let fresh_name = fresh_var("x", &ctx.keys().cloned().collect::<Vec<_>>());
                    let mut extended = ctx.clone();
                    extended.insert(fresh_name.clone(), dom.as_ref().clone());
                    proof_search(&extended, cod, depth - 1)
                        .map(|body| Term::Abs(fresh_name, dom.as_ref().clone(), Box::new(body)))
                }
                SimpleType::Product(a, b) => {
                    proof_search(ctx, a, depth - 1).and_then(|proof_a| {
                        proof_search(ctx, b, depth - 1)
                            .map(|proof_b| Term::Pair(Box::new(proof_a), Box::new(proof_b)))
                    })
                }
                SimpleType::Unit => Some(Term::UnitVal),
                SimpleType::Sum(a, _b) => {
                    proof_search(ctx, a, depth - 1)
                        .map(|proof_a| Term::Inl(Box::new(proof_a), goal.clone()))
                }
                _ => {
                    ctx.iter()
                        .filter_map(|(name, ty)| match ty {
                            SimpleType::Arrow(dom, cod) if cod.as_ref() == goal => {
                                proof_search(ctx, dom, depth - 1).map(|arg| {
                                    Term::App(Box::new(Term::Var(name.clone())), Box::new(arg))
                                })
                            }
                            _ => None,
                        })
                        .next()
                }
            }
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nat_ty() -> SimpleType {
        SimpleType::base("Nat")
    }

    fn bool_ty() -> SimpleType {
        SimpleType::base("Bool")
    }

    #[test]
    fn test_simple_type_depth() {
        let t1 = nat_ty();
        assert_eq!(t1.depth(), 0);

        let t2 = SimpleType::arrow(nat_ty(), bool_ty());
        assert_eq!(t2.depth(), 1);

        let t3 = SimpleType::arrow(
            SimpleType::arrow(nat_ty(), nat_ty()),
            SimpleType::arrow(nat_ty(), bool_ty()),
        );
        assert_eq!(t3.depth(), 2);
    }

    #[test]
    fn test_free_vars() {
        let x = Term::var("x");
        assert_eq!(x.free_vars(), vec!["x".to_string()]);

        let lam = Term::abs("x", nat_ty(), Term::var("x"));
        assert!(lam.free_vars().is_empty());

        let lam_y = Term::abs("x", nat_ty(), Term::var("y"));
        assert_eq!(lam_y.free_vars(), vec!["y".to_string()]);
    }

    #[test]
    fn test_substitution_simple() {
        let lam_x = Term::abs("x", nat_ty(), Term::var("x"));
        let result = substitute(&lam_x, "z", &Term::var("y"));
        assert_eq!(result, lam_x);
    }

    #[test]
    fn test_substitution_in_free_var() {
        let lam = Term::abs("x", nat_ty(), Term::var("y"));
        let result = substitute(&lam, "y", &Term::var("z"));
        match result {
            Term::Abs(_, _, body) => {
                assert_eq!(*body, Term::var("z"));
            }
            _ => panic!("Expected abstraction"),
        }
    }

    #[test]
    fn test_beta_reduction() {
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        let app = Term::app(id, Term::var("y"));
        let reduced = beta_step(&app).unwrap();
        assert_eq!(reduced, Term::var("y"));
    }

    #[test]
    fn test_normalization() {
        let k = Term::abs("x", nat_ty(), Term::abs("y", nat_ty(), Term::var("x")));
        let app = Term::app(Term::app(k, Term::var("a")), Term::var("b"));
        let (normal, steps) = normalize(&app, 100);
        assert_eq!(normal, Term::var("a"));
        assert!(steps >= 2);
    }

    #[test]
    fn test_type_check_identity() {
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        let ctx = HashMap::new();
        let ty = type_check(&ctx, &id).unwrap();
        assert_eq!(ty, SimpleType::arrow(nat_ty(), nat_ty()));
    }

    #[test]
    fn test_type_check_application() {
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        let app = Term::app(id, Term::var("y"));
        let mut ctx = HashMap::new();
        ctx.insert("y".to_string(), nat_ty());
        let ty = type_check(&ctx, &app).unwrap();
        assert_eq!(ty, nat_ty());
    }

    #[test]
    fn test_type_error_unbound() {
        let x = Term::var("x");
        let ctx = HashMap::new();
        let result = type_check(&ctx, &x);
        assert!(matches!(result, Err(TypeError::UnboundVariable(_))));
    }

    #[test]
    fn test_type_error_mismatch() {
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        let app = Term::app(id, Term::var("y"));
        let mut ctx = HashMap::new();
        ctx.insert("y".to_string(), bool_ty());
        let result = type_check(&ctx, &app);
        assert!(matches!(result, Err(TypeError::TypeMismatch { .. })));
    }

    #[test]
    fn test_subject_reduction() {
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        let app = Term::app(id, Term::var("y"));
        let mut ctx = HashMap::new();
        ctx.insert("y".to_string(), nat_ty());
        assert!(verify_subject_reduction(&ctx, &app).is_ok());
    }

    #[test]
    fn test_pair_type_check() {
        let pair = Term::pair(Term::var("x"), Term::var("y"));
        let mut ctx = HashMap::new();
        ctx.insert("x".to_string(), nat_ty());
        ctx.insert("y".to_string(), bool_ty());
        let ty = type_check(&ctx, &pair).unwrap();
        assert_eq!(ty, SimpleType::product(nat_ty(), bool_ty()));
    }

    #[test]
    fn test_fst_snd_reduction() {
        let pair = Term::pair(Term::var("a"), Term::var("b"));
        let fst = Term::Fst(Box::new(pair));
        let reduced = beta_step(&fst).unwrap();
        assert_eq!(reduced, Term::var("a"));
    }

    #[test]
    fn test_curry_howard_implication() {
        let prop = Proposition::Implies(
            Box::new(Proposition::Atom("P".to_string())),
            Box::new(Proposition::Atom("P".to_string())),
        );
        let ty = proposition_to_type(&prop);
        assert_eq!(
            ty,
            SimpleType::arrow(SimpleType::base("P"), SimpleType::base("P"))
        );
    }

    #[test]
    fn test_curry_howard_witness() {
        let prop = Proposition::Implies(
            Box::new(Proposition::Atom("P".to_string())),
            Box::new(Proposition::Atom("P".to_string())),
        );
        let proof = Term::abs("x", SimpleType::base("P"), Term::var("x"));
        let witness = CurryHowardWitness {
            proposition: prop,
            proof_type: SimpleType::arrow(SimpleType::base("P"), SimpleType::base("P")),
            proof_term: proof,
        };
        assert!(witness.verify().is_ok());
    }

    #[test]
    fn test_system_f_type_subst() {
        let ty = PolyType::Arrow(
            Box::new(PolyType::TyVar("a".to_string())),
            Box::new(PolyType::TyVar("a".to_string())),
        );
        let subst = ty.type_subst("a", &PolyType::TyVar("Nat".to_string()));
        assert_eq!(
            subst,
            PolyType::Arrow(
                Box::new(PolyType::TyVar("Nat".to_string())),
                Box::new(PolyType::TyVar("Nat".to_string())),
            )
        );
    }

    #[test]
    fn test_dependent_type_universe() {
        let u0 = DependentType::Universe(0);
        let u1 = DependentType::Universe(1);
        assert_eq!(u0.max_universe(), 1);
        assert_eq!(u1.max_universe(), 2);
        assert!(u0.inhabits_universe(1));
        assert!(!u1.inhabits_universe(1));
    }

    #[test]
    fn test_proof_search_identity() {
        let goal = SimpleType::arrow(SimpleType::base("A"), SimpleType::base("A"));
        let ctx = HashMap::new();
        let proof = proof_search(&ctx, &goal, 5);
        assert!(proof.is_some());
        let p = proof.unwrap();
        assert!(matches!(p, Term::Abs(_, _, _)));
    }

    #[test]
    fn test_proof_search_from_context() {
        let mut ctx = HashMap::new();
        ctx.insert("assumption".to_string(), SimpleType::base("A"));
        let proof = proof_search(&ctx, &SimpleType::base("A"), 5);
        assert!(proof.is_some());
        assert_eq!(proof.unwrap(), Term::var("assumption"));
    }

    #[test]
    fn test_unit_inhabitant() {
        let ctx = HashMap::new();
        let proof = proof_search(&ctx, &SimpleType::Unit, 5);
        assert!(proof.is_some());
        assert_eq!(proof.unwrap(), Term::UnitVal);
    }

    #[test]
    fn test_is_normal_form() {
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        assert!(is_normal_form(&id));

        let app = Term::app(id.clone(), Term::var("y"));
        assert!(!is_normal_form(&app));
    }

    #[test]
    fn test_progress_closed_term() {
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        assert!(verify_progress(&id).unwrap());
    }

    #[test]
    fn test_normalization_result() {
        let id = Term::abs("x", nat_ty(), Term::var("x"));
        let app = Term::app(id, Term::var("y"));
        let result = check_normalization(&app, 10);
        assert!(result.terminated);
        assert_eq!(result.steps_taken, 1);
        assert_eq!(result.final_term, Term::var("y"));
    }

    #[test]
    fn test_case_analysis_reduction() {
        let scrutinee = Term::Inl(
            Box::new(Term::var("a")),
            SimpleType::sum(nat_ty(), bool_ty()),
        );
        let case_term = Term::Case(
            Box::new(scrutinee),
            "x".to_string(),
            Box::new(Term::var("x")),
            "y".to_string(),
            Box::new(Term::var("y")),
        );
        let reduced = beta_step(&case_term).unwrap();
        assert_eq!(reduced, Term::var("a"));
    }

    #[test]
    fn test_type_to_proposition_roundtrip() {
        let prop = Proposition::Implies(
            Box::new(Proposition::And(
                Box::new(Proposition::Atom("A".to_string())),
                Box::new(Proposition::Atom("B".to_string())),
            )),
            Box::new(Proposition::Atom("A".to_string())),
        );
        let ty = proposition_to_type(&prop);
        let prop_back = type_to_proposition(&ty);
        assert_eq!(prop, prop_back);
    }

    #[test]
    fn test_poly_type_free_vars() {
        let ty = PolyType::Forall(
            "a".to_string(),
            Box::new(PolyType::Arrow(
                Box::new(PolyType::TyVar("a".to_string())),
                Box::new(PolyType::TyVar("b".to_string())),
            )),
        );
        let fv = ty.free_type_vars();
        assert_eq!(fv, vec!["b".to_string()]);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__type_theory.rs
