use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::trace::TraceArtifact;

/// Engine: stateful single-step execution over obstruction-bearing state.
///
/// An Engine owns runtime state and applies one operator per `step()` call.
/// It measures, selects, applies, and re-evaluates locally.
///
/// ## Distinction from Pipeline
/// - Engine = **one step** of the execution trajectory
/// - Pipeline = **multi-step orchestration** composing Engine steps
///
/// An Engine may iterate internally within a single step (e.g., MCTS rollout),
/// but the external interface is one-step-at-a-time.
pub trait Engine<S>
where
    S: BaseType,
{
    type RuntimeState: BaseType;
    type Output: BaseType;
    type Trace: TraceArtifact;
    type Error;

    fn step(
        &mut self,
        state: S,
    ) -> Result<(Self::RuntimeState, Self::Output, Self::Trace), Self::Error>;
}

/// Pipeline: multi-step orchestration composing Engine steps.
///
/// A Pipeline owns the trajectory lifecycle: it calls `Engine::step()`
/// in a loop, accumulates traces, manages budgets, and decides
/// continuation / rollback / lift.
///
/// ## Distinction from Engine
/// - Pipeline = **whole-run orchestration** (calls Engine.step() N times)
/// - Engine = **local step** (one operator application + re-evaluation)
///
/// A Pipeline must not bypass the Engine to apply operators directly.
pub trait Pipeline<S>
where
    S: BaseType,
{
    type PipelineState: BaseType;
    type Output: BaseType;
    type Trace: TraceArtifact;
    type Error;

    fn run(
        &mut self,
        input: S,
    ) -> Result<(Self::PipelineState, Self::Output, Self::Trace), Self::Error>;
}

/// Runtime: system boundary entrypoint.
///
/// The Runtime is the outermost execution surface. It accepts external
/// input (which may not be a BaseType — e.g., raw bytes, CLI args,
/// HTTP payloads) and produces external output.
///
/// ## Why Input/Output are not BaseType-bounded
/// The Runtime sits at the system boundary where external representations
/// enter the kernel. The Adapter layer between Runtime and Pipeline is
/// responsible for converting external input into BaseType. This is
/// intentional, not accidental — tightening Input to BaseType would push
/// parsing/validation logic into the wrong layer.
///
/// RuntimeState remains BaseType-bounded because it IS internal state.
pub trait Runtime {
    type Input;
    type RuntimeState: BaseType;
    type Output;
    type Trace: TraceArtifact;
    type Error;

    fn start(
        &mut self,
        input: Self::Input,
    ) -> Result<(Self::RuntimeState, Self::Output, Self::Trace), Self::Error>;
}
