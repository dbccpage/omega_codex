use crate::obstruction_engine::algebra::heyting::HeytingAlgebra;
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
#[pyclass]
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum HeytingValue {
    Top,
    Bot,
    Many,
}
#[pymethods]
impl HeytingValue {
    fn __repr__(&self) -> &'static str {
        match self {
            HeytingValue::Top => "HeytingValue.Top",
            HeytingValue::Bot => "HeytingValue.Bot",
            HeytingValue::Many => "HeytingValue.Many",
        }
    }
}
impl PartialOrd for HeytingValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for HeytingValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        fn rank(v: &HeytingValue) -> u8 {
            match v {
                HeytingValue::Bot => 0,
                HeytingValue::Many => 1,
                HeytingValue::Top => 2,
            }
        }
        rank(self).cmp(&rank(other))
    }
}
impl crate::obstruction_engine::algebra::heyting::Lattice for HeytingValue {
    fn meet(&self, other: &Self) -> Self {
        use HeytingValue::{Bot, Many, Top};
        match (self, other) {
            (Bot, _) | (_, Bot) => Bot,
            (Many, _) | (_, Many) => Many,
            (Top, Top) => Top,
        }
    }
    fn join(&self, other: &Self) -> Self {
        use HeytingValue::{Bot, Many, Top};
        match (self, other) {
            (Top, _) | (_, Top) => Top,
            (Many, _) | (_, Many) => Many,
            (Bot, Bot) => Bot,
        }
    }
}
impl HeytingAlgebra for HeytingValue {
    fn top() -> Self {
        HeytingValue::Top
    }
    fn bot() -> Self {
        HeytingValue::Bot
    }
    fn implies(&self, other: &Self) -> Self {
        use HeytingValue::{Bot, Many, Top};
        match (self, other) {
            (_, Top) | (Bot, _) => Top,
            (Top, Bot) => Bot,
            (Top, Many) | (Many, Bot) => Many,
            (Many, Many) => Top,
        }
    }
}
pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<HeytingValue>()?;
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn heyting_value_meet_join() {
        use HeytingValue::{Bot, Many, Top};
        assert_eq!(Top.meet(&Many), Many);
        assert_eq!(Bot.join(&Many), Many);
        assert_eq!(Top.implies(&Bot), Bot);
        assert_eq!(Bot.implies(&Top), Top);
    }
}
