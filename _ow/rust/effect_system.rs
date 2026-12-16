// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l098_1__effect_system.rs bytes=8277 sha256=1b9b86ccf97855ced1dd7869d1eceb8cd9152d6c052abd2f0a324824a8b4d098
//! Effect System for Computational Side-Effect Tracking
//!
//! Tracks computational effects (IO, State, Exceptions, Sign accumulation)
//! at the type level, enabling the type system to reason about side effects.
//!
//! # Categorical Semantics
//!
//! Effects are modeled as monads. An effectful computation A ! E is a
//! morphism in the Kleisli category of the effect monad E.
//!
//! # FSP Integration
//!
//! Sign accumulation in the Fermion Sign Problem is tracked as an effect:
//! - `Pure`: No sign contribution
//! - `Sign(Parity)`: Contributes a sign factor
//!
//! # Tower Bridges
//!   down → l097/linear (Parity, Z₂ grading)
//!   down → l098_2 (graded comonad, Grade)
//!   up   → l096 (Dependent Types, EffectRow in type annotations)

use serde::{Deserialize, Serialize};

// Canonical Parity from l097::linear via l098_2 re-export.
use crate::ascent::lambdas::l098_2::graded_modal::Parity;

/// Individual computational effects
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Effect {
    /// Pure computation (no effects)
    Pure,

    /// Console/file IO
    IO,

    /// Mutable state with given type
    State(String),

    /// May throw exception of given type
    Exception(String),

    /// Non-determinism (multiple results)
    NonDet,

    /// May diverge (non-termination)
    Diverge,

    /// Async/concurrent execution
    Async,

    /// Sign accumulation (FSP-specific)
    /// Tracks whether computation contributes (-1) factor
    Sign(Parity),

    /// Grassmann parity tracking (FSP-specific)
    Grassmann(u32), // Number of Grassmann generators involved

    /// Custom named effect
    Custom(String),
}

impl Effect {
    /// Check if this effect is pure
    pub fn is_pure(&self) -> bool {
        matches!(self, Effect::Pure)
    }

    /// Check if this is an FSP-related effect
    pub fn is_fsp_effect(&self) -> bool {
        matches!(self, Effect::Sign(_) | Effect::Grassmann(_))
    }

    /// Combine two effects (for sequential composition)
    pub fn compose(&self, other: &Effect) -> Effect {
        match (self, other) {
            (Effect::Pure, e) | (e, Effect::Pure) => e.clone(),
            (Effect::Sign(p1), Effect::Sign(p2)) => Effect::Sign(p1.compose(*p2)),
            (Effect::Grassmann(n1), Effect::Grassmann(n2)) => Effect::Grassmann(n1 + n2),
            // For other effects, we'd need a more sophisticated effect algebra
            (e1, _e2) => e1.clone(), // Simplified: take first effect
        }
    }
}

/// Effect rows: collections of effects
///
/// Effect rows enable row polymorphism over effects, allowing functions
/// to be polymorphic in the effects they don't care about.
///
/// Example: `∀ε. (A → B ! {IO, ε}) → C ! {IO, ε}`
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum EffectRow {
    /// Empty row (pure)
    Empty,

    /// Single effect
    Single(Effect),

    /// Effect cons: E | ρ (effect E extended with row ρ)
    Cons(Effect, Box<EffectRow>),

    /// Row variable (for row polymorphism)
    Var(String),

    /// Closed row (no extension)
    Closed(Vec<Effect>),
}

impl EffectRow {
    /// Create an empty (pure) effect row
    pub fn pure() -> EffectRow {
        EffectRow::Empty
    }

    /// Create a single-effect row
    pub fn single(effect: Effect) -> EffectRow {
        EffectRow::Single(effect)
    }

    /// Extend a row with an effect
    pub fn extend(effect: Effect, row: EffectRow) -> EffectRow {
        EffectRow::Cons(effect, Box::new(row))
    }

    /// Create a closed row from a list of effects
    pub fn closed(effects: Vec<Effect>) -> EffectRow {
        EffectRow::Closed(effects)
    }

    /// Check if the row is definitely pure (no effects)
    pub fn is_pure(&self) -> bool {
        match self {
            EffectRow::Empty => true,
            EffectRow::Single(e) => e.is_pure(),
            EffectRow::Closed(es) => es.iter().all(|e| e.is_pure()),
            EffectRow::Cons(e, rest) => e.is_pure() && rest.is_pure(),
            EffectRow::Var(_) => false, // Unknown, assume effectful
        }
    }

    /// Check if the row contains FSP effects
    pub fn has_fsp_effects(&self) -> bool {
        match self {
            EffectRow::Empty => false,
            EffectRow::Single(e) => e.is_fsp_effect(),
            EffectRow::Closed(es) => es.iter().any(|e| e.is_fsp_effect()),
            EffectRow::Cons(e, rest) => e.is_fsp_effect() || rest.has_fsp_effects(),
            EffectRow::Var(_) => false,
        }
    }

    /// Collect all effects in the row
    pub fn effects(&self) -> Vec<&Effect> {
        match self {
            EffectRow::Empty => vec![],
            EffectRow::Single(e) => vec![e],
            EffectRow::Closed(es) => es.iter().collect(),
            EffectRow::Cons(e, rest) => {
                let mut effs = vec![e];
                effs.extend(rest.effects());
                effs
            }
            EffectRow::Var(_) => vec![],
        }
    }

    /// Get the accumulated sign parity (for FSP)
    pub fn sign_parity(&self) -> Parity {
        self.effects()
            .into_iter()
            .fold(Parity::Even, |parity, effect| {
                if let Effect::Sign(p) = effect {
                    parity.compose(*p)
                } else {
                    parity
                }
            })
    }
}

/// Effect handler: transforms effectful computation into pure computation
///
/// In categorical terms, an effect handler is an algebra for the effect monad.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EffectHandler {
    /// Name of the handler
    pub name: String,

    /// Effect being handled
    pub effect: Effect,

    /// Return clause: how to handle pure values
    pub return_clause: String, // Placeholder for actual implementation

    /// Operation clauses: how to handle each effect operation
    pub operation_clauses: Vec<(String, String)>, // (op_name, handler_code)
}

impl EffectHandler {
    /// Create a new effect handler
    pub fn new(name: &str, effect: Effect) -> Self {
        EffectHandler {
            name: name.to_string(),
            effect,
            return_clause: "return x".to_string(),
            operation_clauses: vec![],
        }
    }

    /// Add an operation clause
    pub fn with_operation(mut self, op_name: &str, handler: &str) -> Self {
        self.operation_clauses
            .push((op_name.to_string(), handler.to_string()));
        self
    }
}

/// Sign effect handler for FSP computations
///
/// Accumulates sign factors through a computation.
pub struct SignEffectHandler {
    accumulated: Parity,
}

impl SignEffectHandler {
    pub fn new() -> Self {
        SignEffectHandler {
            accumulated: Parity::Even,
        }
    }

    pub fn handle_sign(&mut self, parity: Parity) {
        self.accumulated = self.accumulated.compose(parity);
    }

    pub fn result(&self) -> Parity {
        self.accumulated
    }

    pub fn sign_factor(&self) -> i8 {
        match self.accumulated {
            Parity::Even => 1,
            Parity::Odd => -1,
        }
    }
}

impl Default for SignEffectHandler {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_effect_composition() {
        let e1 = Effect::Sign(Parity::Odd);
        let e2 = Effect::Sign(Parity::Odd);
        let composed = e1.compose(&e2);
        assert_eq!(composed, Effect::Sign(Parity::Even)); // (-1) * (-1) = 1
    }

    #[test]
    fn test_effect_row_purity() {
        assert!(EffectRow::pure().is_pure());
        assert!(!EffectRow::single(Effect::IO).is_pure());
    }

    #[test]
    fn test_sign_handler() {
        let mut handler = SignEffectHandler::new();
        handler.handle_sign(Parity::Odd);
        handler.handle_sign(Parity::Odd);
        handler.handle_sign(Parity::Odd);
        assert_eq!(handler.sign_factor(), -1); // Three sign flips = -1
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l098_1__effect_system.rs
// --- begin source: omega_engine_v0/effect_system.rs bytes=8162 sha256=987bf7f212b0b873fda1991dd406d929333ba7957ea5d1f0dae489f46847dd0c
//! Effect System for Computational Side-Effect Tracking
//!
//! Tracks computational effects (IO, State, Exceptions, Sign accumulation)
//! at the type level, enabling the type system to reason about side effects.
//!
//! # Categorical Semantics
//!
//! Effects are modeled as monads. An effectful computation A ! E is a
//! morphism in the Kleisli category of the effect monad E.
//!
//! # FSP Integration
//!
//! Sign accumulation in the Fermion Sign Problem is tracked as an effect:
//! - `Pure`: No sign contribution
//! - `Sign(Parity)`: Contributes a sign factor

use serde::{Deserialize, Serialize};

/// Individual computational effects
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Effect {
    /// Pure computation (no effects)
    Pure,

    /// Console/file IO
    IO,

    /// Mutable state with given type
    State(String),

    /// May throw exception of given type
    Exception(String),

    /// Non-determinism (multiple results)
    NonDet,

    /// May diverge (non-termination)
    Diverge,

    /// Async/concurrent execution
    Async,

    /// Sign accumulation (FSP-specific)
    /// Tracks whether computation contributes (-1) factor
    Sign(super::graded_modal::Parity),

    /// Grassmann parity tracking (FSP-specific)
    Grassmann(u32), // Number of Grassmann generators involved

    /// Custom named effect
    Custom(String),
}

impl Effect {
    /// Check if this effect is pure
    pub fn is_pure(&self) -> bool {
        matches!(self, Effect::Pure)
    }

    /// Check if this is an FSP-related effect
    pub fn is_fsp_effect(&self) -> bool {
        matches!(self, Effect::Sign(_) | Effect::Grassmann(_))
    }

    /// Combine two effects (for sequential composition)
    pub fn compose(&self, other: &Effect) -> Effect {
        match (self, other) {
            (Effect::Pure, e) | (e, Effect::Pure) => e.clone(),
            (Effect::Sign(p1), Effect::Sign(p2)) => Effect::Sign(p1.compose(p2)),
            (Effect::Grassmann(n1), Effect::Grassmann(n2)) => Effect::Grassmann(n1 + n2),
            // For other effects, we'd need a more sophisticated effect algebra
            (e1, _e2) => e1.clone(), // Simplified: take first effect
        }
    }
}

/// Effect rows: collections of effects
///
/// Effect rows enable row polymorphism over effects, allowing functions
/// to be polymorphic in the effects they don't care about.
///
/// Example: `∀ε. (A → B ! {IO, ε}) → C ! {IO, ε}`
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum EffectRow {
    /// Empty row (pure)
    Empty,

    /// Single effect
    Single(Effect),

    /// Effect cons: E | ρ (effect E extended with row ρ)
    Cons(Effect, Box<EffectRow>),

    /// Row variable (for row polymorphism)
    Var(String),

    /// Closed row (no extension)
    Closed(Vec<Effect>),
}

impl EffectRow {
    /// Create an empty (pure) effect row
    pub fn pure() -> EffectRow {
        EffectRow::Empty
    }

    /// Create a single-effect row
    pub fn single(effect: Effect) -> EffectRow {
        EffectRow::Single(effect)
    }

    /// Extend a row with an effect
    pub fn extend(effect: Effect, row: EffectRow) -> EffectRow {
        EffectRow::Cons(effect, Box::new(row))
    }

    /// Create a closed row from a list of effects
    pub fn closed(effects: Vec<Effect>) -> EffectRow {
        EffectRow::Closed(effects)
    }

    /// Check if the row is definitely pure (no effects)
    pub fn is_pure(&self) -> bool {
        match self {
            EffectRow::Empty => true,
            EffectRow::Single(e) => e.is_pure(),
            EffectRow::Closed(es) => es.iter().all(|e| e.is_pure()),
            EffectRow::Cons(e, rest) => e.is_pure() && rest.is_pure(),
            EffectRow::Var(_) => false, // Unknown, assume effectful
        }
    }

    /// Check if the row contains FSP effects
    pub fn has_fsp_effects(&self) -> bool {
        match self {
            EffectRow::Empty => false,
            EffectRow::Single(e) => e.is_fsp_effect(),
            EffectRow::Closed(es) => es.iter().any(|e| e.is_fsp_effect()),
            EffectRow::Cons(e, rest) => e.is_fsp_effect() || rest.has_fsp_effects(),
            EffectRow::Var(_) => false,
        }
    }

    /// Collect all effects in the row
    pub fn effects(&self) -> Vec<&Effect> {
        match self {
            EffectRow::Empty => vec![],
            EffectRow::Single(e) => vec![e],
            EffectRow::Closed(es) => es.iter().collect(),
            EffectRow::Cons(e, rest) => {
                let mut effs = vec![e];
                effs.extend(rest.effects());
                effs
            }
            EffectRow::Var(_) => vec![],
        }
    }

    /// Get the accumulated sign parity (for FSP)
    pub fn sign_parity(&self) -> super::graded_modal::Parity {
        use super::graded_modal::Parity;

        let mut parity = Parity::Even;
        for effect in self.effects() {
            if let Effect::Sign(p) = effect {
                parity = parity.compose(p);
            }
        }
        parity
    }
}

/// Effect handler: transforms effectful computation into pure computation
///
/// In categorical terms, an effect handler is an algebra for the effect monad.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EffectHandler {
    /// Name of the handler
    pub name: String,

    /// Effect being handled
    pub effect: Effect,

    /// Return clause: how to handle pure values
    pub return_clause: String, // Placeholder for actual implementation

    /// Operation clauses: how to handle each effect operation
    pub operation_clauses: Vec<(String, String)>, // (op_name, handler_code)
}

impl EffectHandler {
    /// Create a new effect handler
    pub fn new(name: &str, effect: Effect) -> Self {
        EffectHandler {
            name: name.to_string(),
            effect,
            return_clause: "return x".to_string(),
            operation_clauses: vec![],
        }
    }

    /// Add an operation clause
    pub fn with_operation(mut self, op_name: &str, handler: &str) -> Self {
        self.operation_clauses
            .push((op_name.to_string(), handler.to_string()));
        self
    }
}

/// Sign effect handler for FSP computations
///
/// Accumulates sign factors through a computation.
pub struct SignEffectHandler {
    accumulated: super::graded_modal::Parity,
}

impl SignEffectHandler {
    pub fn new() -> Self {
        SignEffectHandler {
            accumulated: super::graded_modal::Parity::Even,
        }
    }

    pub fn handle_sign(&mut self, parity: super::graded_modal::Parity) {
        self.accumulated = self.accumulated.compose(&parity);
    }

    pub fn result(&self) -> super::graded_modal::Parity {
        self.accumulated
    }

    pub fn sign_factor(&self) -> i8 {
        match self.accumulated {
            super::graded_modal::Parity::Even => 1,
            super::graded_modal::Parity::Odd => -1,
        }
    }
}

impl Default for SignEffectHandler {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::catkit::substrate::graded_modal::Parity;

    #[test]
    fn test_effect_composition() {
        let e1 = Effect::Sign(Parity::Odd);
        let e2 = Effect::Sign(Parity::Odd);
        let composed = e1.compose(&e2);
        assert_eq!(composed, Effect::Sign(Parity::Even)); // (-1) * (-1) = 1
    }

    #[test]
    fn test_effect_row_purity() {
        assert!(EffectRow::pure().is_pure());
        assert!(!EffectRow::single(Effect::IO).is_pure());
    }

    #[test]
    fn test_sign_handler() {
        let mut handler = SignEffectHandler::new();
        handler.handle_sign(Parity::Odd);
        handler.handle_sign(Parity::Odd);
        handler.handle_sign(Parity::Odd);
        assert_eq!(handler.sign_factor(), -1); // Three sign flips = -1
    }
}
// --- end source: omega_engine_v0/effect_system.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__effect_system.rs bytes=5418 sha256=873903c45d6e7b15c8dae5b5d78e004d3624a6b44955a67599182442007199ce

use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l098_2::graded_modal::Parity;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Effect {
    Pure,

    IO,

    State(String),

    Exception(String),

    NonDet,

    Diverge,

    Async,

    Sign(Parity),

    Grassmann(u32), // Number of Grassmann generators involved

    Custom(String),
}

impl Effect {
    pub fn is_pure(&self) -> bool {
        matches!(self, Effect::Pure)
    }

    pub fn is_fsp_effect(&self) -> bool {
        matches!(self, Effect::Sign(_) | Effect::Grassmann(_))
    }

    pub fn compose(&self, other: &Effect) -> Effect {
        match (self, other) {
            (Effect::Pure, e) | (e, Effect::Pure) => e.clone(),
            (Effect::Sign(p1), Effect::Sign(p2)) => Effect::Sign(p1.compose(*p2)),
            (Effect::Grassmann(n1), Effect::Grassmann(n2)) => Effect::Grassmann(n1 + n2),
            (e1, _e2) => e1.clone(), // Simplified: take first effect
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum EffectRow {
    Empty,

    Single(Effect),

    Cons(Effect, Box<EffectRow>),

    Var(String),

    Closed(Vec<Effect>),
}

impl EffectRow {
    pub fn pure() -> EffectRow {
        EffectRow::Empty
    }

    pub fn single(effect: Effect) -> EffectRow {
        EffectRow::Single(effect)
    }

    pub fn extend(effect: Effect, row: EffectRow) -> EffectRow {
        EffectRow::Cons(effect, Box::new(row))
    }

    pub fn closed(effects: Vec<Effect>) -> EffectRow {
        EffectRow::Closed(effects)
    }

    pub fn is_pure(&self) -> bool {
        match self {
            EffectRow::Empty => true,
            EffectRow::Single(e) => e.is_pure(),
            EffectRow::Closed(es) => es.iter().all(|e| e.is_pure()),
            EffectRow::Cons(e, rest) => e.is_pure() && rest.is_pure(),
            EffectRow::Var(_) => false, // Unknown, assume effectful
        }
    }

    pub fn has_fsp_effects(&self) -> bool {
        match self {
            EffectRow::Empty => false,
            EffectRow::Single(e) => e.is_fsp_effect(),
            EffectRow::Closed(es) => es.iter().any(|e| e.is_fsp_effect()),
            EffectRow::Cons(e, rest) => e.is_fsp_effect() || rest.has_fsp_effects(),
            EffectRow::Var(_) => false,
        }
    }

    pub fn effects(&self) -> Vec<&Effect> {
        match self {
            EffectRow::Empty => vec![],
            EffectRow::Single(e) => vec![e],
            EffectRow::Closed(es) => es.iter().collect(),
            EffectRow::Cons(e, rest) => {
                let mut effs = vec![e];
                effs.extend(rest.effects());
                effs
            }
            EffectRow::Var(_) => vec![],
        }
    }

    pub fn sign_parity(&self) -> Parity {
        self.effects()
            .into_iter()
            .fold(Parity::Even, |parity, effect| {
                if let Effect::Sign(p) = effect {
                    parity.compose(*p)
                } else {
                    parity
                }
            })
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EffectHandler {
    pub name: String,

    pub effect: Effect,

    pub return_clause: String, // Placeholder for actual implementation

    pub operation_clauses: Vec<(String, String)>, // (op_name, handler_code)
}

impl EffectHandler {
    pub fn new(name: &str, effect: Effect) -> Self {
        EffectHandler {
            name: name.to_string(),
            effect,
            return_clause: "return x".to_string(),
            operation_clauses: vec![],
        }
    }

    pub fn with_operation(mut self, op_name: &str, handler: &str) -> Self {
        self.operation_clauses
            .push((op_name.to_string(), handler.to_string()));
        self
    }
}

pub struct SignEffectHandler {
    accumulated: Parity,
}

impl SignEffectHandler {
    pub fn new() -> Self {
        SignEffectHandler {
            accumulated: Parity::Even,
        }
    }

    pub fn handle_sign(&mut self, parity: Parity) {
        self.accumulated = self.accumulated.compose(parity);
    }

    pub fn result(&self) -> Parity {
        self.accumulated
    }

    pub fn sign_factor(&self) -> i8 {
        match self.accumulated {
            Parity::Even => 1,
            Parity::Odd => -1,
        }
    }
}

impl Default for SignEffectHandler {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_effect_composition() {
        let e1 = Effect::Sign(Parity::Odd);
        let e2 = Effect::Sign(Parity::Odd);
        let composed = e1.compose(&e2);
        assert_eq!(composed, Effect::Sign(Parity::Even)); // (-1) * (-1) = 1
    }

    #[test]
    fn test_effect_row_purity() {
        assert!(EffectRow::pure().is_pure());
        assert!(!EffectRow::single(Effect::IO).is_pure());
    }

    #[test]
    fn test_sign_handler() {
        let mut handler = SignEffectHandler::new();
        handler.handle_sign(Parity::Odd);
        handler.handle_sign(Parity::Odd);
        handler.handle_sign(Parity::Odd);
        assert_eq!(handler.sign_factor(), -1); // Three sign flips = -1
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__effect_system.rs
