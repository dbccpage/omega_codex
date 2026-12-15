//! Meta-10: universal typed morphism interface.
//!
//! Meta-10 is pure infrastructure for tower objects. It does not select
//! operators, compute Phi, apply lifts, mutate carriers, or run repair loops.
//! Those responsibilities belong to Meta-00, Meta-01, solvers, engines, or
//! evaluators.

use serde::{Deserialize, Serialize};
use std::any::Any;
use std::collections::hash_map::DefaultHasher;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;

/// Symbolic reflection of a typed morphism.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Term {
    Id,
    Prim {
        name: String,
        registry_id: Option<String>,
    },
    App(Box<Term>, Box<Term>),
    Compose(Box<Term>, Box<Term>),
    Dimap {
        pre: Box<Term>,
        core: Box<Term>,
        post: Box<Term>,
    },
    Lit(String),
    Product(Box<Term>, Box<Term>),
    Verified(Box<Term>),
    Possible(Box<Term>),
    Inverse(Box<Term>),
    Hardened {
        inner: Box<Term>,
        hash: u64,
    },
}

impl Term {
    pub fn structural_hash(&self) -> u64 {
        let mut hasher = DefaultHasher::new();
        self.hash(&mut hasher);
        hasher.finish()
    }

    pub fn compose(self, other: Term) -> Term {
        Term::Compose(Box::new(self), Box::new(other))
    }

    pub fn dimap(self, pre: Term, post: Term) -> Term {
        Term::Dimap {
            pre: Box::new(pre),
            core: Box::new(self),
            post: Box::new(post),
        }
    }

    pub fn depth(&self) -> usize {
        match self {
            Term::Id | Term::Prim { .. } | Term::Lit(_) => 1,
            Term::App(f, x) | Term::Compose(f, x) | Term::Product(f, x) => {
                1 + f.depth().max(x.depth())
            }
            Term::Dimap { pre, core, post } => 1 + pre.depth().max(core.depth()).max(post.depth()),
            Term::Verified(inner)
            | Term::Possible(inner)
            | Term::Inverse(inner)
            | Term::Hardened { inner, .. } => 1 + inner.depth(),
        }
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Id => write!(f, "id"),
            Term::Prim { name, .. } => write!(f, "prim:{name}"),
            Term::App(func, arg) => write!(f, "({func})({arg})"),
            Term::Compose(g, ff) => write!(f, "{g} o {ff}"),
            Term::Dimap { pre, core, post } => write!(f, "dimap({pre}, {core}, {post})"),
            Term::Lit(s) => write!(f, "\"{s}\""),
            Term::Product(a, b) => write!(f, "({a}, {b})"),
            Term::Verified(inner) => write!(f, "verified({inner})"),
            Term::Possible(inner) => write!(f, "possible({inner})"),
            Term::Inverse(inner) => write!(f, "inverse({inner})"),
            Term::Hardened { inner, hash } => write!(f, "hardened({inner})#{hash:016x}"),
        }
    }
}

/// Four-valued verifier classification for morphism metadata.
///
/// This is not a proof of semantic correctness. It is a typed status returned by
/// `Anomalon::verify` so pipeline layers can decide how to handle the object.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum OmegaVerdict {
    Diamond,
    Goo,
    Coal,
    Void,
}

impl OmegaVerdict {
    pub fn top() -> Self {
        Self::Diamond
    }

    pub fn bottom() -> Self {
        Self::Void
    }

    pub fn meet(self, other: Self) -> Self {
        self.min(other)
    }

    pub fn join(self, other: Self) -> Self {
        self.max(other)
    }

    pub fn imp(self, other: Self) -> Self {
        if self <= other {
            Self::Diamond
        } else {
            other
        }
    }

    pub fn pipeline_action(self) -> PipelineAction {
        match self {
            Self::Diamond => PipelineAction::Execute,
            Self::Goo => PipelineAction::Retry,
            Self::Coal => PipelineAction::Reject,
            Self::Void => PipelineAction::Abort,
        }
    }
}

impl PartialOrd for OmegaVerdict {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OmegaVerdict {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        let rank = |v: &OmegaVerdict| match v {
            OmegaVerdict::Void => 0,
            OmegaVerdict::Coal => 1,
            OmegaVerdict::Goo => 2,
            OmegaVerdict::Diamond => 3,
        };
        rank(self).cmp(&rank(other))
    }
}

impl fmt::Display for OmegaVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OmegaVerdict::Diamond => write!(f, "Diamond"),
            OmegaVerdict::Goo => write!(f, "Goo"),
            OmegaVerdict::Coal => write!(f, "Coal"),
            OmegaVerdict::Void => write!(f, "Void"),
        }
    }
}

/// Concrete pipeline action derived from `OmegaVerdict`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum PipelineAction {
    Execute,
    Degrade,
    Retry,
    Reject,
    Abort,
}

impl fmt::Display for PipelineAction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PipelineAction::Execute => write!(f, "Execute"),
            PipelineAction::Degrade => write!(f, "Degrade"),
            PipelineAction::Retry => write!(f, "Retry"),
            PipelineAction::Reject => write!(f, "Reject"),
            PipelineAction::Abort => write!(f, "Abort"),
        }
    }
}

/// Structural generator tags carried by morphisms for reflection.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum StructuralGenerator {
    Core(CoreOperator),
    Domain(DomainEvaluator),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CoreOperator {
    Encode,
    Decode,
    Transform,
    Project,
    Embed,
    Compose,
    Decompose,
    Generalize,
    Specialize,
    Analogize,
    Branch,
    Merge,
    Iterate,
    Terminate,
    Validate,
    Constrain,
    Measure,
    Normalize,
    Align,
    Map,
    Lift,
    Restrict,
    Reset,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum DomainEvaluator {
    LocalOperator,
    ConvergenceTest,
    AnalyticContinuation,
    TopologicalConstruction,
    SpectralDecomposition,
    VariationalPrinciple,
}

/// Hardened reflected artifact. It is a hash-checked snapshot, not an evaluator.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HardenedLambda {
    pub lambda_id: String,
    pub term_hash: u64,
    pub term: Term,
    pub tier: u8,
}

impl HardenedLambda {
    pub fn verify_integrity(&self) -> bool {
        match &self.term {
            Term::Hardened { inner, hash } => {
                *hash == self.term_hash && inner.structural_hash() == self.term_hash
            }
            term => term.structural_hash() == self.term_hash,
        }
    }
}

/// Universal typed morphism interface for tower objects.
///
/// Any implementer must be executable, reflectable, classifiable by Omega,
/// composable, and optionally hardenable. This trait does not define
/// correctness, search policy, lift execution, or descent evaluation.
pub trait Anomalon {
    type Input;
    type Output;

    fn call(&self, input: Self::Input) -> Result<Self::Output, MorphismError>;
    fn to_term(&self) -> Term;
    fn generators(&self) -> Vec<StructuralGenerator>;
    fn verify(&self) -> OmegaVerdict;
    fn harden(&self) -> Result<HardenedLambda, MorphismError>;
    fn name(&self) -> &str;

    fn registry_id(&self) -> Option<&str> {
        None
    }
}

/// Concrete function-backed morphism.
pub struct Morphism<I, O, F>
where
    F: Fn(I) -> Result<O, MorphismError>,
{
    func: F,
    term: Term,
    morph_name: String,
    registry_id: Option<String>,
    invariant_hash: Option<u64>,
    generator_sequence: Vec<StructuralGenerator>,
    _marker: PhantomData<(I, O)>,
}

impl<I, O, F> Morphism<I, O, F>
where
    F: Fn(I) -> Result<O, MorphismError>,
{
    pub fn new(name: impl Into<String>, func: F, term: Term) -> Self {
        Self {
            func,
            term,
            morph_name: name.into(),
            registry_id: None,
            invariant_hash: None,
            generator_sequence: Vec::new(),
            _marker: PhantomData,
        }
    }

    pub fn with_registry_id(mut self, id: impl Into<String>) -> Self {
        self.registry_id = Some(id.into());
        self
    }

    pub fn with_invariant_hash(mut self, hash: u64) -> Self {
        self.invariant_hash = Some(hash);
        self
    }

    pub fn with_generators(mut self, generators: Vec<StructuralGenerator>) -> Self {
        self.generator_sequence = generators;
        self
    }

    pub fn dimap<C, D, Pre, Post>(
        self,
        pre: Pre,
        post: Post,
    ) -> Morphism<C, D, impl Fn(C) -> Result<D, MorphismError>>
    where
        Pre: Fn(C) -> I + 'static,
        Post: Fn(O) -> D + 'static,
        F: 'static,
        I: 'static,
        O: 'static,
    {
        let old_func = self.func;
        let old_generators = self.generator_sequence;

        Morphism {
            func: move |input: C| {
                let adapted_input = pre(input);
                let output = old_func(adapted_input)?;
                Ok(post(output))
            },
            term: self.term.dimap(
                Term::Prim {
                    name: "pre".to_string(),
                    registry_id: None,
                },
                Term::Prim {
                    name: "post".to_string(),
                    registry_id: None,
                },
            ),
            morph_name: self.morph_name,
            registry_id: self.registry_id,
            invariant_hash: self.invariant_hash,
            generator_sequence: old_generators,
            _marker: PhantomData,
        }
    }
}

impl<I, O, F> Anomalon for Morphism<I, O, F>
where
    F: Fn(I) -> Result<O, MorphismError>,
{
    type Input = I;
    type Output = O;

    fn call(&self, input: I) -> Result<O, MorphismError> {
        (self.func)(input)
    }

    fn to_term(&self) -> Term {
        self.term.clone()
    }

    fn generators(&self) -> Vec<StructuralGenerator> {
        self.generator_sequence.clone()
    }

    fn verify(&self) -> OmegaVerdict {
        match self.invariant_hash {
            Some(expected) if self.term.structural_hash() == expected => OmegaVerdict::Diamond,
            Some(_) => OmegaVerdict::Coal,
            None => OmegaVerdict::Goo,
        }
    }

    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        let term = self.to_term();
        let hash = term.structural_hash();
        Ok(HardenedLambda {
            lambda_id: self
                .registry_id
                .clone()
                .unwrap_or_else(|| self.morph_name.clone()),
            term_hash: hash,
            term: Term::Hardened {
                inner: Box::new(term),
                hash,
            },
            tier: 0,
        })
    }

    fn name(&self) -> &str {
        &self.morph_name
    }

    fn registry_id(&self) -> Option<&str> {
        self.registry_id.as_deref()
    }
}

/// The composition of two morphisms: g after f.
pub struct Composed<A, B, C, MF, MG>
where
    MF: Anomalon<Input = A, Output = B>,
    MG: Anomalon<Input = B, Output = C>,
{
    f: MF,
    g: MG,
    _marker: PhantomData<(A, B, C)>,
}

impl<A, B, C, MF, MG> Composed<A, B, C, MF, MG>
where
    MF: Anomalon<Input = A, Output = B>,
    MG: Anomalon<Input = B, Output = C>,
{
    pub fn new(f: MF, g: MG) -> Self {
        Self {
            f,
            g,
            _marker: PhantomData,
        }
    }
}

impl<A, B, C, MF, MG> Anomalon for Composed<A, B, C, MF, MG>
where
    MF: Anomalon<Input = A, Output = B>,
    MG: Anomalon<Input = B, Output = C>,
{
    type Input = A;
    type Output = C;

    fn call(&self, input: A) -> Result<C, MorphismError> {
        let intermediate = self.f.call(input)?;
        self.g.call(intermediate)
    }

    fn to_term(&self) -> Term {
        Term::Compose(Box::new(self.g.to_term()), Box::new(self.f.to_term()))
    }

    fn generators(&self) -> Vec<StructuralGenerator> {
        let mut generators = self.f.generators();
        generators.extend(self.g.generators());
        generators.push(StructuralGenerator::Core(CoreOperator::Compose));
        generators
    }

    fn verify(&self) -> OmegaVerdict {
        self.f.verify().meet(self.g.verify())
    }

    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        let term = self.to_term();
        let hash = term.structural_hash();
        Ok(HardenedLambda {
            lambda_id: format!("{} after {}", self.g.name(), self.f.name()),
            term_hash: hash,
            term: Term::Hardened {
                inner: Box::new(term),
                hash,
            },
            tier: 0,
        })
    }

    fn name(&self) -> &str {
        "composed"
    }
}

pub fn compose<A, B, C, MF, MG>(f: MF, g: MG) -> Composed<A, B, C, MF, MG>
where
    MF: Anomalon<Input = A, Output = B>,
    MG: Anomalon<Input = B, Output = C>,
{
    Composed::new(f, g)
}

/// Identity morphism.
pub struct Identity<A> {
    _marker: PhantomData<A>,
}

impl<A> Identity<A> {
    pub fn new() -> Self {
        Self {
            _marker: PhantomData,
        }
    }
}

impl<A> Default for Identity<A> {
    fn default() -> Self {
        Self::new()
    }
}

impl<A> Anomalon for Identity<A> {
    type Input = A;
    type Output = A;

    fn call(&self, input: A) -> Result<A, MorphismError> {
        Ok(input)
    }

    fn to_term(&self) -> Term {
        Term::Id
    }

    fn generators(&self) -> Vec<StructuralGenerator> {
        Vec::new()
    }

    fn verify(&self) -> OmegaVerdict {
        OmegaVerdict::Diamond
    }

    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        let term = Term::Id;
        let hash = term.structural_hash();
        Ok(HardenedLambda {
            lambda_id: "id".to_string(),
            term_hash: hash,
            term: Term::Hardened {
                inner: Box::new(term),
                hash,
            },
            tier: 0,
        })
    }

    fn name(&self) -> &str {
        "id"
    }
}

/// Check that two typed paths return equal outputs for a supplied witness input.
pub fn check_commutative<A, C>(
    path1: &dyn Anomalon<Input = A, Output = C>,
    path2: &dyn Anomalon<Input = A, Output = C>,
    test_input: A,
) -> Result<OmegaVerdict, MorphismError>
where
    A: Clone,
    C: PartialEq + fmt::Debug,
{
    let result1 = path1.call(test_input.clone())?;
    let result2 = path2.call(test_input)?;
    Ok(if result1 == result2 {
        OmegaVerdict::Diamond
    } else {
        OmegaVerdict::Coal
    })
}

/// Equality-loop checker for a closed typed path.
pub fn compute_holonomy<A>(
    loop_path: &dyn Anomalon<Input = A, Output = A>,
    test_input: A,
) -> Result<OmegaVerdict, MorphismError>
where
    A: Clone + PartialEq + fmt::Debug,
{
    let result = loop_path.call(test_input.clone())?;
    Ok(if result == test_input {
        OmegaVerdict::Diamond
    } else {
        OmegaVerdict::Coal
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MorphismError {
    ExecutionFailed(String),
    VerificationFailed(OmegaVerdict),
    HardeningFailed(String),
    CompositionError(String),
}

impl fmt::Display for MorphismError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MorphismError::ExecutionFailed(msg) => write!(f, "execution failed: {msg}"),
            MorphismError::VerificationFailed(verdict) => {
                write!(f, "verification failed: {verdict}")
            }
            MorphismError::HardeningFailed(msg) => write!(f, "hardening failed: {msg}"),
            MorphismError::CompositionError(msg) => write!(f, "composition error: {msg}"),
        }
    }
}

impl std::error::Error for MorphismError {}

pub struct AnomalonReset<S> {
    _marker: std::marker::PhantomData<S>,
}

impl<S: Default> AnomalonReset<S> {
    pub fn new() -> Self {
        Self {
            _marker: std::marker::PhantomData,
        }
    }
}

impl<S: Default> Default for AnomalonReset<S> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S: Default> Anomalon for AnomalonReset<S> {
    type Input = S;
    type Output = S;

    fn call(&self, _input: S) -> Result<S, MorphismError> {
        Ok(S::default())
    }

    fn to_term(&self) -> Term {
        Term::Prim {
            name: "anomalon_reset".into(),
            registry_id: Some("Ω:reset".into()),
        }
    }

    fn generators(&self) -> Vec<StructuralGenerator> {
        vec![StructuralGenerator::Core(CoreOperator::Reset)]
    }

    fn verify(&self) -> OmegaVerdict {
        OmegaVerdict::Diamond
    }

    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        let term = self.to_term();
        let hash = term.structural_hash();
        Ok(HardenedLambda {
            lambda_id: "Ω:reset".into(),
            term_hash: hash,
            term: Term::Hardened {
                inner: Box::new(term),
                hash,
            },
            tier: 0,
        })
    }

    fn name(&self) -> &str {
        "anomalon_reset"
    }
}

pub struct Fix<F>(pub F);

impl<F> Anomalon for Fix<F>
where
    F: Anomalon<Input = Box<dyn Any>, Output = Box<dyn Any>>,
{
    type Input = Box<dyn Any>;
    type Output = Box<dyn Any>;

    fn call(&self, input: Self::Input) -> Result<Self::Output, MorphismError> {
        self.0.call(input) // this is just one iteration/evaluation pass
    }

    fn to_term(&self) -> Term {
        Term::Prim {
            name: "fix".into(),
            registry_id: Some("Ω:fix".into()),
        }
    }

    fn generators(&self) -> Vec<StructuralGenerator> {
        vec![StructuralGenerator::Core(CoreOperator::Iterate)]
    }

    fn verify(&self) -> OmegaVerdict {
        OmegaVerdict::Goo // self-reference = not statically safe
    }

    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        Err(MorphismError::HardeningFailed("non-terminating".into()))
    }

    fn name(&self) -> &str {
        "fix"
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prim(name: &str) -> Term {
        Term::Prim {
            name: name.to_string(),
            registry_id: None,
        }
    }

    fn add_one() -> Morphism<i64, i64, impl Fn(i64) -> Result<i64, MorphismError>> {
        Morphism::new("add_one", |x| Ok(x + 1), prim("add_one"))
    }

    fn double() -> Morphism<i64, i64, impl Fn(i64) -> Result<i64, MorphismError>> {
        Morphism::new("double", |x| Ok(x * 2), prim("double"))
    }

    fn to_string_morph() -> Morphism<i64, String, impl Fn(i64) -> Result<String, MorphismError>> {
        Morphism::new("to_string", |x: i64| Ok(x.to_string()), prim("to_string"))
    }

    #[test]
    fn identity_law_left() {
        let f = add_one();
        let composed = compose(Identity::<i64>::new(), add_one());
        assert_eq!(f.call(5), composed.call(5));
    }

    #[test]
    fn identity_law_right() {
        let f = add_one();
        let composed = compose(add_one(), Identity::<i64>::new());
        assert_eq!(f.call(5), composed.call(5));
    }

    #[test]
    fn composition_associates_by_output() {
        let path1 = compose(compose(add_one(), double()), add_one());
        let path2 = compose(add_one(), compose(double(), add_one()));
        for x in [-3, 0, 8] {
            assert_eq!(path1.call(x), path2.call(x));
        }
    }

    #[test]
    fn composition_can_change_type() {
        let composed = compose(add_one(), to_string_morph());
        assert_eq!(composed.call(5), Ok("6".to_string()));
    }

    #[test]
    fn dimap_adapts_input_and_output() {
        let adapted = add_one().dimap(
            |s: String| s.parse::<i64>().unwrap_or(0),
            |n| format!("result:{n}"),
        );
        assert_eq!(adapted.call("5".to_string()), Ok("result:6".to_string()));
        assert_eq!(adapted.call("bad".to_string()), Ok("result:1".to_string()));
    }

    #[test]
    fn verify_uses_hash_integrity_only() {
        let hash = add_one().to_term().structural_hash();
        assert_eq!(
            add_one().with_invariant_hash(hash).verify(),
            OmegaVerdict::Diamond
        );
        assert_eq!(
            add_one().with_invariant_hash(999).verify(),
            OmegaVerdict::Coal
        );
        assert_eq!(add_one().verify(), OmegaVerdict::Goo);
    }

    #[test]
    fn harden_produces_integrity_checked_snapshot() {
        let hardened = add_one().with_registry_id("add-one").harden().unwrap();
        assert_eq!(hardened.lambda_id, "add-one");
        assert_eq!(hardened.tier, 0);
        assert!(hardened.verify_integrity());
    }

    #[test]
    fn commutative_checker_compares_outputs_only() {
        let path1 = compose(double(), add_one());
        let path2 = Morphism::new("double_then_add_one", |x| Ok(x * 2 + 1), prim("direct"));
        assert_eq!(
            check_commutative(&path1, &path2, 5),
            Ok(OmegaVerdict::Diamond)
        );
    }

    #[test]
    fn commutative_checker_reports_mismatch() {
        let path1 = compose(double(), add_one());
        let path2 = compose(add_one(), double());
        assert_eq!(check_commutative(&path1, &path2, 5), Ok(OmegaVerdict::Coal));
    }

    #[test]
    fn holonomy_checker_reports_identity_loop() {
        assert_eq!(
            compute_holonomy(&Identity::<i64>::new(), 11),
            Ok(OmegaVerdict::Diamond)
        );
    }

    #[test]
    fn verdict_lattice_and_action_mapping() {
        assert!(OmegaVerdict::Void < OmegaVerdict::Coal);
        assert!(OmegaVerdict::Coal < OmegaVerdict::Goo);
        assert!(OmegaVerdict::Goo < OmegaVerdict::Diamond);
        assert_eq!(
            OmegaVerdict::Diamond.meet(OmegaVerdict::Coal),
            OmegaVerdict::Coal
        );
        assert_eq!(
            OmegaVerdict::Coal.join(OmegaVerdict::Goo),
            OmegaVerdict::Goo
        );
        assert_eq!(
            OmegaVerdict::Void.imp(OmegaVerdict::Coal),
            OmegaVerdict::Diamond
        );
        assert_eq!(
            OmegaVerdict::Diamond.imp(OmegaVerdict::Coal),
            OmegaVerdict::Coal
        );
        assert_eq!(
            OmegaVerdict::Diamond.pipeline_action(),
            PipelineAction::Execute
        );
        assert_eq!(OmegaVerdict::Goo.pipeline_action(), PipelineAction::Retry);
        assert_eq!(OmegaVerdict::Coal.pipeline_action(), PipelineAction::Reject);
        assert_eq!(OmegaVerdict::Void.pipeline_action(), PipelineAction::Abort);
    }
}
