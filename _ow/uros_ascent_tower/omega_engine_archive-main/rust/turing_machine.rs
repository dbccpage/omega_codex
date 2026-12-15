// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l271__turing_machine.rs bytes=5480 sha256=1188970fbe6b64343af9c2659f1226d2d3f62606f67b76bc2ac48f3d8c6095e9
//! # L271 — Turing Machine
//!
//! The universal model of computation. A Turing machine consists of:
//! - Q: finite set of states
//! - Σ: tape alphabet (including blank symbol)
//! - δ: Q × Σ → Q × Σ × {L, R}: transition function
//! - q₀: initial state
//! - F ⊆ Q: accepting states
//!
//! ## Tower bridges
//! ```text
//! down → L262 (primitive recursive functions: weaker computation model)
//! up   → L272 (halting problem), L275 (Kolmogorov complexity)
//! ```

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

/// Tape head direction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Direction {
    Left,
    Right,
}

/// A transition: (new_state, write_symbol, direction).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Transition {
    pub new_state: usize,
    pub write: u8,
    pub direction: Direction,
}

/// A Turing machine.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TuringMachine {
    pub name: String,
    pub num_states: usize,
    pub alphabet_size: usize,
    pub blank: u8,
    pub initial_state: usize,
    pub accept_states: Vec<usize>,
    /// Transition table: (state, symbol) → Transition.
    pub transitions: HashMap<(usize, u8), Transition>,
}

/// A Turing machine configuration (snapshot).
#[derive(Debug, Clone)]
pub struct Configuration {
    pub state: usize,
    pub tape: Vec<u8>,
    pub head: usize,
    pub steps: usize,
}

impl TuringMachine {
    pub fn new(name: &str, num_states: usize, alphabet_size: usize) -> Self {
        Self {
            name: name.to_string(),
            num_states,
            alphabet_size,
            blank: 0,
            initial_state: 0,
            accept_states: vec![],
            transitions: HashMap::new(),
        }
    }

    /// Add a transition.
    pub fn add_transition(
        &mut self,
        state: usize,
        read: u8,
        new_state: usize,
        write: u8,
        dir: Direction,
    ) {
        self.transitions.insert(
            (state, read),
            Transition {
                new_state,
                write,
                direction: dir,
            },
        );
    }

    /// Run the machine on input for at most max_steps.
    pub fn run(&self, input: &[u8], max_steps: usize) -> Configuration {
        let mut tape = input.to_vec();
        if tape.is_empty() {
            tape.push(self.blank);
        }
        let mut state = self.initial_state;
        let mut head = 0usize;
        let mut steps = 0;

        while steps < max_steps {
            if self.accept_states.contains(&state) {
                break;
            }
            let symbol = if head < tape.len() {
                tape[head]
            } else {
                self.blank
            };
            match self.transitions.get(&(state, symbol)) {
                Some(t) => {
                    if head < tape.len() {
                        tape[head] = t.write;
                    }
                    state = t.new_state;
                    match t.direction {
                        Direction::Right => {
                            head += 1;
                            if head >= tape.len() {
                                tape.push(self.blank);
                            }
                        }
                        Direction::Left => {
                            if head == 0 {
                                tape.insert(0, self.blank);
                            } else {
                                head -= 1;
                            }
                        }
                    }
                }
                None => break, // Halt (no transition)
            }
            steps += 1;
        }

        Configuration {
            state,
            tape,
            head,
            steps,
        }
    }

    /// Check if the machine accepts the input (within max_steps).
    pub fn accepts(&self, input: &[u8], max_steps: usize) -> Option<bool> {
        let config = self.run(input, max_steps);
        if config.steps >= max_steps {
            None
        }
        // Timeout
        else {
            Some(self.accept_states.contains(&config.state))
        }
    }
}

/// The universal Turing machine: given a description of a TM and input,
/// simulate it. Returns the number of steps before halting (or None).
pub fn simulate(tm: &TuringMachine, input: &[u8], max_steps: usize) -> Option<usize> {
    let config = tm.run(input, max_steps);
    if config.steps < max_steps {
        Some(config.steps)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_simple_tm() {
        // A TM that writes 1 and halts
        let mut tm = TuringMachine::new("writer", 2, 2);
        tm.accept_states = vec![1];
        tm.add_transition(0, 0, 1, 1, Direction::Right);
        let config = tm.run(&[0], 10);
        assert_eq!(config.state, 1);
        assert_eq!(config.tape[0], 1);
    }

    #[test]
    fn test_tm_accepts() {
        let mut tm = TuringMachine::new("accept_blank", 2, 2);
        tm.accept_states = vec![1];
        tm.add_transition(0, 0, 1, 0, Direction::Right);
        assert_eq!(tm.accepts(&[0], 10), Some(true));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l271__turing_machine.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__turing_machine.rs bytes=4405 sha256=47dc61854350523faf3c98f4167bb01eee3b7cfdd9db5e0e349ba610f6f2708b

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Direction {
    Left,
    Right,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Transition {
    pub new_state: usize,
    pub write: u8,
    pub direction: Direction,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TuringMachine {
    pub name: String,
    pub num_states: usize,
    pub alphabet_size: usize,
    pub blank: u8,
    pub initial_state: usize,
    pub accept_states: Vec<usize>,
    pub transitions: HashMap<(usize, u8), Transition>,
}

#[derive(Debug, Clone)]
pub struct Configuration {
    pub state: usize,
    pub tape: Vec<u8>,
    pub head: usize,
    pub steps: usize,
}

impl TuringMachine {
    pub fn new(name: &str, num_states: usize, alphabet_size: usize) -> Self {
        Self {
            name: name.to_string(),
            num_states,
            alphabet_size,
            blank: 0,
            initial_state: 0,
            accept_states: vec![],
            transitions: HashMap::new(),
        }
    }

    pub fn add_transition(
        &mut self,
        state: usize,
        read: u8,
        new_state: usize,
        write: u8,
        dir: Direction,
    ) {
        self.transitions.insert(
            (state, read),
            Transition {
                new_state,
                write,
                direction: dir,
            },
        );
    }

    pub fn run(&self, input: &[u8], max_steps: usize) -> Configuration {
        let mut tape = input.to_vec();
        if tape.is_empty() {
            tape.push(self.blank);
        }
        let mut state = self.initial_state;
        let mut head = 0usize;
        let mut steps = 0;

        while steps < max_steps {
            if self.accept_states.contains(&state) {
                break;
            }
            let symbol = if head < tape.len() {
                tape[head]
            } else {
                self.blank
            };
            match self.transitions.get(&(state, symbol)) {
                Some(t) => {
                    if head < tape.len() {
                        tape[head] = t.write;
                    }
                    state = t.new_state;
                    match t.direction {
                        Direction::Right => {
                            head += 1;
                            if head >= tape.len() {
                                tape.push(self.blank);
                            }
                        }
                        Direction::Left => {
                            if head == 0 {
                                tape.insert(0, self.blank);
                            } else {
                                head -= 1;
                            }
                        }
                    }
                }
                None => break, // Halt (no transition)
            }
            steps += 1;
        }

        Configuration {
            state,
            tape,
            head,
            steps,
        }
    }

    pub fn accepts(&self, input: &[u8], max_steps: usize) -> Option<bool> {
        let config = self.run(input, max_steps);
        if config.steps >= max_steps {
            None
        }
        else {
            Some(self.accept_states.contains(&config.state))
        }
    }
}

pub fn simulate(tm: &TuringMachine, input: &[u8], max_steps: usize) -> Option<usize> {
    let config = tm.run(input, max_steps);
    if config.steps < max_steps {
        Some(config.steps)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_simple_tm() {
        let mut tm = TuringMachine::new("writer", 2, 2);
        tm.accept_states = vec![1];
        tm.add_transition(0, 0, 1, 1, Direction::Right);
        let config = tm.run(&[0], 10);
        assert_eq!(config.state, 1);
        assert_eq!(config.tape[0], 1);
    }

    #[test]
    fn test_tm_accepts() {
        let mut tm = TuringMachine::new("accept_blank", 2, 2);
        tm.accept_states = vec![1];
        tm.add_transition(0, 0, 1, 0, Direction::Right);
        assert_eq!(tm.accepts(&[0], 10), Some(true));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__turing_machine.rs
