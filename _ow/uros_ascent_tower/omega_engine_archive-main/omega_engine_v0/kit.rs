//! --- yaml
//! title: kit
//! file_name: kit.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/arrows/kit.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
use std::sync::Arc;

// Ctx: Configuration / Global Constants (Reader)
#[derive(Clone, Debug)]
pub struct Ctx {
    pub common_constants: Vec<f64>,
    pub threshold: f64,
}

// St: State (Accumulated suggestions, local symbol table)
#[derive(Clone, Debug, Default)]
pub struct St {
    pub suggestions: Vec<String>,
}

// Writer: Accumulated Violations
#[derive(Clone, Debug)]
pub struct Violation {
    pub rule_id: String,
    pub msg: String,
    pub severity: String,
}

// The Monad M = Reader<Ctx> + State<St> + Writer<Vec<Violation>> + Either<Error>
// Arrow A -> B = Fn(Ctx, St, A) -> Result<(Vec<Violation>, St, B)>

pub type Writer = Vec<Violation>;
pub type ArrowResult<B> = Result<(Writer, St, B), anyhow::Error>;

// We use Arc<dyn Fn> to allow cloning and passing arrows around easily
pub type Arrow<A, B> = Arc<dyn Fn(&Ctx, St, A) -> ArrowResult<B> + Send + Sync>;

pub fn arr<A, B, F>(f: F) -> Arrow<A, B>
where
    A: 'static + Send + Sync,
    B: 'static + Send + Sync,
    F: Fn(A) -> B + Send + Sync + 'static,
{
    Arc::new(move |_ctx, st, a| Ok((vec![], st, f(a))))
}

pub fn compose<A, B, C>(k1: Arrow<A, B>, k2: Arrow<B, C>) -> Arrow<A, C>
where
    A: 'static + Send + Sync,
    B: 'static + Send + Sync,
    C: 'static + Send + Sync,
{
    Arc::new(move |ctx, st, a| {
        let (mut w1, st1, b) = k1(ctx, st, a)?;
        let (w2, st2, c) = k2(ctx, st1, b)?;
        w1.extend(w2);
        Ok((w1, st2, c))
    })
}

pub fn tell<A>(v: Violation) -> Arrow<A, A>
where
    A: 'static + Clone + Send + Sync,
{
    Arc::new(move |_ctx, st, a| Ok((vec![v.clone()], st, a)))
}
