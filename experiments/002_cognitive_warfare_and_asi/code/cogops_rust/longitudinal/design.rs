use super::{Condition, Method, World, CONDITIONS, METHODS};
use crate::recorded_random::RecordedRandom;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DesignCase {
    pub episode: usize,
    pub scope: String,
    pub world: World,
    pub condition: Condition,
    pub budget: u8,
    pub method: Method,
}

/// Preserve the published factorial, group scopes, and rotating treatment order.
pub fn design() -> Vec<DesignCase> {
    let mut random = RecordedRandom::from_integer(&1907.into());
    let mut cases = Vec::new();
    for world in World::ALL {
        for condition in CONDITIONS {
            for budget in 0..=2 {
                let scope = format!("episode-{:032x}", random.bits128());
                let first = (cases.len() / METHODS.len()) % METHODS.len();
                for offset in 0..METHODS.len() {
                    cases.push(DesignCase {
                        episode: cases.len(),
                        scope: scope.clone(),
                        world,
                        condition,
                        budget,
                        method: METHODS[(first + offset) % METHODS.len()],
                    });
                }
            }
        }
    }
    cases
}
