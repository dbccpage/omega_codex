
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
