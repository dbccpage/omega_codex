

use std::fmt;

pub trait Comonad: Clone {
    type Inner: Clone;
    type Wrapped<T: Clone>: Comonad<Inner = T> + Clone;

    fn extract(&self) -> Self::Inner;

    fn duplicate(&self) -> Self::Wrapped<Self::Wrapped<Self::Inner>>;

    fn extend<B: Clone, F>(&self, f: F) -> Self::Wrapped<B>
    where
        F: Fn(&Self) -> B;
}

#[derive(Clone)]
pub struct MarkovBlanket<T> {
    pub internal_state: T,
    pub sensory_states: Vec<f64>,
    pub active_states: Vec<f64>,
    pub free_energy_bound: f64,
}

impl<T: Clone> MarkovBlanket<T> {
    pub fn new(internal: T, sensory: Vec<f64>, active: Vec<f64>, bound: f64) -> Self {
        MarkovBlanket {
            internal_state: internal,
            sensory_states: sensory,
            active_states: active,
            free_energy_bound: bound,
        }
    }
}

impl<T: Clone> Comonad for MarkovBlanket<T> {
    type Inner = T;
    type Wrapped<U: Clone> = MarkovBlanket<U>;

    fn extract(&self) -> T {
        self.internal_state.clone()
    }

    fn duplicate(&self) -> MarkovBlanket<MarkovBlanket<T>> {
        MarkovBlanket {
            internal_state: self.clone(),
            sensory_states: self.sensory_states.clone(),
            active_states: self.active_states.clone(),
            free_energy_bound: self.free_energy_bound,
        }
    }

    fn extend<B: Clone, F>(&self, f: F) -> MarkovBlanket<B>
    where
        F: Fn(&Self) -> B,
    {
        let new_internal = f(self);
        MarkovBlanket {
            internal_state: new_internal,
            sensory_states: self.sensory_states.clone(),
            active_states: self.active_states.clone(), // This would transform structurally
            free_energy_bound: self.free_energy_bound, // FE is structurally preserved via Lens
        }
    }
}

impl<T: fmt::Debug> fmt::Debug for MarkovBlanket<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MarkovBlanket")
            .field("internal", &self.internal_state)
            .field("free_energy", &self.free_energy_bound)
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_markov_blanket_left_identity() {
        let blanket = MarkovBlanket::new("test", vec![0.1], vec![0.2], 1.5);
        let extracted = blanket.extend(|b| b.extract()).extract();
        assert_eq!(extracted, "test", "Comonad left identity failed");
    }

    #[test]
    fn test_markov_blanket_right_identity() {
        let blanket = MarkovBlanket::new("test", vec![0.1], vec![0.2], 1.5);
        let extended = blanket.extend(|b| b.extract());
        assert_eq!(
            extended.internal_state, "test",
            "Comonad right identity failed"
        );
    }

    #[test]
    fn test_markov_blanket_associativity() {
        let blanket = MarkovBlanket::new(5, vec![0.1], vec![0.2], 1.5);
        let f = |b: &MarkovBlanket<i32>| b.extract() + 1;
        let g = |b: &MarkovBlanket<i32>| b.extract() * 2;

        let left = blanket.extend(f).extend(g);
        let right = blanket.extend(|x| g(&x.extend(f)));

        assert_eq!(
            left.extract(),
            right.extract(),
            "Comonad associativity mapping failed"
        );
    }

    #[derive(Clone)]
    struct EvilBlanket<T> {
        val: T,
    }

    impl<T: Clone> Comonad for EvilBlanket<T> {
        type Inner = T;
        type Wrapped<U: Clone> = EvilBlanket<U>;

        fn extract(&self) -> T {
            self.val.clone()
        }

        fn duplicate(&self) -> EvilBlanket<EvilBlanket<T>> {
            EvilBlanket {
                val: EvilBlanket {
                    val: self.val.clone(),
                },
            }
        }

        fn extend<B: Clone, F>(&self, f: F) -> EvilBlanket<B>
        where
            F: Fn(&Self) -> B,
        {
            let corrupted_fake_reference = EvilBlanket {
                val: self.val.clone(),
            };
            EvilBlanket {
                val: f(&corrupted_fake_reference),
            }
        }
    }

    #[test]
    fn red_team_evil_comonad_identity_violation() {
        let blanket = EvilBlanket { val: 42 };

        let test_f = |b: &EvilBlanket<i32>| {
            if b.val != 42 {
                99
            } else {
                0
            }
        };

        let extended = blanket.extend(test_f);
        assert_eq!(
            extended.val, 0,
            "EvilBlanket::extend did not preserve context as expected"
        );
    }
}
