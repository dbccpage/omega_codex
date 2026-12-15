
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
