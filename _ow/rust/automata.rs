// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l051__automata.rs bytes=15124 sha256=00655b17d9781bfd6be8f82e50e01bc19b354f91725d8dddd04677aba03a538d
//! # L051 — Formal Languages & Automata
//! status: Coal
//! DFA/NFA, regular expressions, context-free grammars, Turing machines.
//! The computational hierarchy: regular < context-free < recursive < recursively enumerable.
//! Tower: down → l048 (λ-calculus = Turing complete), l046 (types = grammar types)
//! up → l084 (compiler parser)

/// Deterministic Finite Automaton over alphabet Σ.
#[derive(Debug)]
pub struct DFA {
    pub states: usize,
    pub alphabet: Vec<char>,
    pub transitions: Vec<Vec<usize>>, // [state][char_idx] → next_state
    pub initial: usize,
    pub accepting: Vec<bool>,
}

impl DFA {
    pub fn accepts(&self, word: &[char]) -> bool {
        let mut state = self.initial;
        {
            let mut __iter = (word).into_iter();
            loop {
                match __iter.next() {
                    Some(c) => {
                        let idx = self.alphabet.iter().position(|a| a == c);
                        match idx {
                            Some(i) => state = self.transitions[state][i],
                            None => return false,
                        }
                    }
                    None => break,
                }
            }
        }
        self.accepting[state]
    }
}

/// Pumping lemma bound: for a regular language accepted by n-state DFA,
/// any word w with |w| ≥ n can be pumped.
pub fn pumping_lemma_length(n_states: usize) -> usize {
    n_states
}

/// CYK membership test: is a word in a CNF grammar?
/// Returns true if parseable. Grammar: rules as (A → BC) or (A → a).
pub struct CNFGrammar {
    pub nonterminals: usize,
    pub terminals: Vec<char>,
    pub binary_rules: Vec<(usize, usize, usize)>, // (A, B, C): A → BC
    pub unary_rules: Vec<(usize, char)>,          // (A, a): A → a
    pub start: usize,
}

impl CNFGrammar {
    pub fn cyk(&self, word: &[char]) -> bool {
        let n = word.len();
        if n == 0 {
            return false;
        }
        let nt = self.nonterminals;
        let mut table = vec![vec![vec![false; nt]; n]; n];
        // Fill diagonal (length 1)
        {
            let mut __iter = (word.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, &c)) => {
                        let mut __iter = (&self.unary_rules).into_iter();
                        loop {
                            match __iter.next() {
                                Some(&(a, tc)) => {
                                    if tc == c {
                                        table[i][i][a] = true;
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        // Fill remaining
        {
            let mut __iter1 = (2..=n).into_iter();
            loop {
                match __iter1.next() {
                    Some(len) => {
                        let mut __iter2 = (0..=(n - len)).into_iter();
                        loop {
                            match __iter2.next() {
                                Some(start) => {
                                    let end = start + len - 1;
                                    {
                                        let mut __iter3 = (start..end).into_iter();
                                        loop {
                                            match __iter3.next() {
                                                Some(split) => {
                                                    let mut __iter4 =
                                                        (&self.binary_rules).into_iter();
                                                    loop {
                                                        match __iter4.next() {
                                                            Some(&(a, b, c)) => {
                                                                if table[start][split][b]
                                                                    && table[split + 1][end][c]
                                                                {
                                                                    table[start][end][a] = true;
                                                                }
                                                            }
                                                            None => break,
                                                        }
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        table[0][n - 1][self.start]
    }
}

// ═══════════════════════════════════════════════════════════════════
// Pushdown Automaton (PDA)
// ═══════════════════════════════════════════════════════════════════

/// A Pushdown Automaton: DFA + stack for context-free language recognition.
#[derive(Debug, Clone)]
pub struct PDA {
    pub states: usize,
    pub alphabet: Vec<char>,
    pub stack_alphabet: Vec<char>,
    /// Transitions: (state, input_char, stack_top) -> Vec<(next_state, stack_ops)>
    /// stack_ops: None = pop, Some(chars) = push (rightmost pushed first)
    pub transitions: Vec<PDATransition>,
    pub initial: usize,
    pub initial_stack: char,
    pub accepting: Vec<bool>,
}

#[derive(Debug, Clone)]
pub struct PDATransition {
    pub from_state: usize,
    pub input: Option<char>, // None = epsilon transition
    pub stack_top: char,
    pub to_state: usize,
    pub stack_push: Vec<char>, // Empty = pop only, otherwise replace top with these
}

impl PDA {
    /// Check if PDA accepts word using non-deterministic exploration.
    /// Uses BFS over configurations (state, remaining_input, stack).
    pub fn accepts(&self, word: &[char]) -> bool {
        use std::collections::VecDeque;

        let mut queue: VecDeque<(usize, usize, Vec<char>)> = VecDeque::new();
        queue.push_back((self.initial, 0, vec![self.initial_stack]));

        let max_steps = word.len() * 100 + 100; // Prevent infinite loops
        let mut steps = 0;

        loop {
            if let Some((state, pos, stack)) = queue.pop_front() {
                steps += 1;
                if steps > max_steps {
                    break;
                }

                // Accept condition: read all input and in accepting state
                if pos == word.len() && self.accepting[state] {
                    return true;
                }

                let stack_top = stack.last().copied();

                {
                    let mut __iter = (&self.transitions).into_iter();
                    loop {
                        match __iter.next() {
                            Some(t) => {
                                if t.from_state != state {
                                    continue;
                                }
                                if let Some(top) = stack_top {
                                    if t.stack_top != top {
                                        continue;
                                    }
                                }

                                // Match input
                                let (new_pos, input_match) = match (t.input, word.get(pos)) {
                                    (None, _) => (pos, true), // epsilon
                                    (Some(c), Some(&w)) if c == w => (pos + 1, true),
                                    _ => (pos, false),
                                };

                                if input_match {
                                    // Build new stack
                                    let mut new_stack = stack.clone();
                                    if !new_stack.is_empty() {
                                        new_stack.pop(); // pop the matched top
                                    }
                                    {
                                        let mut __iter = (t.stack_push.iter().rev()).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(&c) => {
                                                    new_stack.push(c);
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                    queue.push_back((t.to_state, new_pos, new_stack));
                                }
                            }
                            None => break,
                        }
                    }
                }
            } else {
                break;
            }
        }
        false
    }
}

// ═══════════════════════════════════════════════════════════════════
// Russian Gender Agreement Grammar
// ═══════════════════════════════════════════════════════════════════

/// Russian grammatical gender
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RussianGender {
    Masculine,
    Feminine,
    Neuter,
}

/// Build a PDA that accepts Russian adjective-noun pairs with correct gender agreement.
/// Grammar: ADJ(g) NOUN(g) where g in {M, F, N} and both must agree.
pub fn russian_gender_agreement_pda() -> PDA {
    // States: 0 = start, 1 = read masculine adj, 2 = read feminine adj, 3 = read neuter adj, 4 = accept
    // Stack: Z = bottom, M/F/N = pushed gender marker
    //
    // Simple encoding for demo:
    // Input alphabet: 'm' = masc adj, 'f' = fem adj, 'n' = neut adj,
    //                 'M' = masc noun, 'F' = fem noun, 'N' = neut noun

    let transitions = vec![
        // From start, read adjective and push gender marker
        PDATransition {
            from_state: 0,
            input: Some('m'),
            stack_top: 'Z',
            to_state: 1,
            stack_push: vec!['M', 'Z'],
        },
        PDATransition {
            from_state: 0,
            input: Some('f'),
            stack_top: 'Z',
            to_state: 2,
            stack_push: vec!['F', 'Z'],
        },
        PDATransition {
            from_state: 0,
            input: Some('n'),
            stack_top: 'Z',
            to_state: 3,
            stack_push: vec!['N', 'Z'],
        },
        // From state 1 (masc adj), accept masc noun
        PDATransition {
            from_state: 1,
            input: Some('M'),
            stack_top: 'M',
            to_state: 4,
            stack_push: vec![],
        },
        // From state 2 (fem adj), accept fem noun
        PDATransition {
            from_state: 2,
            input: Some('F'),
            stack_top: 'F',
            to_state: 4,
            stack_push: vec![],
        },
        // From state 3 (neut adj), accept neut noun
        PDATransition {
            from_state: 3,
            input: Some('N'),
            stack_top: 'N',
            to_state: 4,
            stack_push: vec![],
        },
    ];

    PDA {
        states: 5,
        alphabet: vec!['m', 'f', 'n', 'M', 'F', 'N'],
        stack_alphabet: vec!['Z', 'M', 'F', 'N'],
        transitions,
        initial: 0,
        initial_stack: 'Z',
        accepting: vec![false, false, false, false, true],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_dfa_even_zeros() {
        // DFA accepting strings over {0,1} with even number of 0s
        let dfa = DFA {
            states: 2,
            alphabet: vec!['0', '1'],
            transitions: vec![vec![1, 0], vec![0, 1]],
            initial: 0,
            accepting: vec![true, false],
        };
        assert!(dfa.accepts(&['1', '0', '0']));
        assert!(!dfa.accepts(&['0']));
    }

    // ═══ Test 29: Russian Gender Agreement PDA ═══

    #[test]
    fn test_pda_russian_gender_masculine_agreement() {
        // "красный дом" = masculine adj + masculine noun
        // Encoded as: 'm' (masc adj) + 'M' (masc noun)
        let pda = russian_gender_agreement_pda();
        assert!(
            pda.accepts(&['m', 'M']),
            "красный дом should be accepted (masc-masc agreement)"
        );
    }

    #[test]
    fn test_pda_russian_gender_feminine_agreement() {
        // "красная машина" = feminine adj + feminine noun
        // Encoded as: 'f' (fem adj) + 'F' (fem noun)
        let pda = russian_gender_agreement_pda();
        assert!(
            pda.accepts(&['f', 'F']),
            "красная машина should be accepted (fem-fem agreement)"
        );
    }

    #[test]
    fn test_pda_russian_gender_neuter_agreement() {
        // "красное окно" = neuter adj + neuter noun
        // Encoded as: 'n' (neut adj) + 'N' (neut noun)
        let pda = russian_gender_agreement_pda();
        assert!(
            pda.accepts(&['n', 'N']),
            "красное окно should be accepted (neut-neut agreement)"
        );
    }

    #[test]
    fn test_pda_russian_gender_mismatch_rejected() {
        // "красный машина" = masculine adj + feminine noun (WRONG)
        let pda = russian_gender_agreement_pda();
        assert!(
            !pda.accepts(&['m', 'F']),
            "красный машина should be REJECTED (masc-fem mismatch)"
        );
        assert!(
            !pda.accepts(&['f', 'M']),
            "красная дом should be REJECTED (fem-masc mismatch)"
        );
        assert!(
            !pda.accepts(&['n', 'M']),
            "красное дом should be REJECTED (neut-masc mismatch)"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l051__automata.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__automata.rs bytes=8323 sha256=226d1751f7902e507075a9a3e608a9eb3c864d8a4396776b0080dd7148e6d49b
//! Automata and quantum: Rule 110, Wolfram hypergraph, quantum teleportation
//!
//! P-IV-089: Rule 110 cellular automaton
//! P-IV-091: Wolfram hypergraph rewriting
//! P-IV-095: Quantum teleportation protocol

/// Rule 110 elementary cellular automaton state.
#[derive(Debug, Clone)]
pub struct Rule110State {
    pub cells: Vec<bool>,
    pub generation: usize,
}

/// Wolfram hypergraph rewriting step.
#[derive(Debug, Clone)]
pub struct HypergraphState {
    pub edges: Vec<(usize, usize)>,
    pub generation: usize,
}

/// Quantum teleportation state.
#[derive(Debug, Clone)]
pub struct TeleportationStep {
    pub step_name: &'static str,
    pub state_description: String,
    pub classical_bits: Option<(bool, bool)>,
    pub bob_correction: Option<&'static str>,
}

// ============================================================================
// P-IV-089: Rule 110 Cellular Automaton
// ============================================================================

impl Rule110State {
    /// Apply Rule 110: lookup table for all 8 neighborhoods.
    /// Rule 110 in binary: 01101110, so outputs for (111..000) = (0,1,1,0,1,1,1,0).
    pub fn step(&self) -> Rule110State {
        let n = self.cells.len();
        let lookup = |l: bool, c: bool, r: bool| -> bool {
            match (l, c, r) {
                (true, true, true) => false,    // 111 -> 0
                (true, true, false) => true,    // 110 -> 1
                (true, false, true) => true,    // 101 -> 1
                (true, false, false) => false,  // 100 -> 0
                (false, true, true) => true,    // 011 -> 1
                (false, true, false) => true,   // 010 -> 1
                (false, false, true) => true,   // 001 -> 1
                (false, false, false) => false, // 000 -> 0
            }
        };
        let new_cells: Vec<bool> = (0..n)
            .map(|i| {
                let l = match i > 0 {
                    true => self.cells[i - 1],
                    false => false,
                };
                let c = self.cells[i];
                let r = match i + 1 < n {
                    true => self.cells[i + 1],
                    false => false,
                };
                lookup(l, c, r)
            })
            .collect();
        Rule110State {
            cells: new_cells,
            generation: self.generation + 1,
        }
    }

    pub fn population(&self) -> usize {
        self.cells.iter().filter(|&&c| c).count()
    }
}

/// Single-seed initial condition: ...0001000...
pub fn rule_110_single_seed(width: usize) -> Rule110State {
    let cells: Vec<bool> = (0..width).map(|i| i == width - 1).collect();
    Rule110State {
        cells,
        generation: 0,
    }
}

// ============================================================================
// P-IV-091: Wolfram Hypergraph Rewriting
// ============================================================================

/// Apply one step of hypergraph rewriting: {{x,y},{y,z}} -> {{w,y},{y,w},{w,x}}.
pub fn hypergraph_rewrite(state: &HypergraphState) -> HypergraphState {
    let next_node = state
        .edges
        .iter()
        .flat_map(|&(a, b)| vec![a, b])
        .max()
        .unwrap_or(0)
        + 1;

    // Find first matching pattern {{x,y},{y,z}} (share a middle node)
    let new_edges: Vec<(usize, usize)> = state
        .edges
        .iter()
        .enumerate()
        .flat_map(|(i, &(x, y))| {
            state
                .edges
                .iter()
                .enumerate()
                .filter(move |&(j, &(a, _))| j > i && a == y) // {y, z} where a=y
                .take(1)
                .flat_map(move |(_, &(_, _z))| {
                    let w = next_node;
                    vec![(w, y), (y, w), (w, x)]
                })
        })
        .collect();

    let remaining: Vec<(usize, usize)> = match new_edges.is_empty() {
        true => state.edges.clone(), // no match, keep as-is
        false => {
            // Remove first two used edges, add new ones
            let mut kept = state.edges[2..].to_vec();
            kept.extend(new_edges);
            kept
        }
    };

    HypergraphState {
        edges: remaining,
        generation: state.generation + 1,
    }
}

// ============================================================================
// P-IV-095: Quantum Teleportation Protocol
// ============================================================================

/// The full quantum teleportation protocol as a sequence of steps.
pub fn teleportation_protocol() -> Vec<TeleportationStep> {
    vec![
        TeleportationStep {
            step_name: "1. Initial State",
            state_description: "|psi>_A x |Phi+>_BC = (alpha|0>+beta|1>) x (|00>+|11>)/sqrt(2)".into(),
            classical_bits: None,
            bob_correction: None,
        },
        TeleportationStep {
            step_name: "2. Alice applies CNOT_{A->B}",
            state_description: "alpha|0>(|00>+|11>)/sqrt(2) + beta|1>(|10>+|01>)/sqrt(2)".into(),
            classical_bits: None,
            bob_correction: None,
        },
        TeleportationStep {
            step_name: "3. Alice applies H_A",
            state_description: "(1/2)[|00>(alpha|0>+beta|1>) + |01>(alpha|1>+beta|0>) + |10>(alpha|0>-beta|1>) + |11>(alpha|1>-beta|0>)]".into(),
            classical_bits: None,
            bob_correction: None,
        },
        TeleportationStep {
            step_name: "4a. Alice measures |00>",
            state_description: "Bob has alpha|0> + beta|1> = |psi>".into(),
            classical_bits: Some((false, false)),
            bob_correction: Some("I (no correction)"),
        },
        TeleportationStep {
            step_name: "4b. Alice measures |01>",
            state_description: "Bob has alpha|1> + beta|0>".into(),
            classical_bits: Some((false, true)),
            bob_correction: Some("X (bit flip)"),
        },
        TeleportationStep {
            step_name: "4c. Alice measures |10>",
            state_description: "Bob has alpha|0> - beta|1>".into(),
            classical_bits: Some((true, false)),
            bob_correction: Some("Z (phase flip)"),
        },
        TeleportationStep {
            step_name: "4d. Alice measures |11>",
            state_description: "Bob has alpha|1> - beta|0>".into(),
            classical_bits: Some((true, true)),
            bob_correction: Some("ZX (both)"),
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_rule_110_single_seed_grows() {
        let state = rule_110_single_seed(20);
        let after_5 = (0..5).fold(state.clone(), |s, _| s.step());
        assert!(
            after_5.population() > state.population(),
            "Rule 110 from single seed should grow in 5 steps"
        );
    }

    #[test]
    fn test_hypergraph_rewrite_produces_more_edges() {
        let initial = HypergraphState {
            edges: vec![(0, 1), (1, 2)],
            generation: 0,
        };
        let step1 = hypergraph_rewrite(&initial);
        assert!(
            step1.edges.len() >= 3,
            "Rewrite {{0,1},{1,2}} produces >=3 edges"
        );
        assert_eq!(step1.generation, 1);
    }

    #[test]
    fn test_teleportation_has_4_measurement_outcomes() {
        let protocol = teleportation_protocol();
        let measurement_steps: Vec<_> = protocol
            .iter()
            .filter(|s| s.classical_bits.is_some())
            .collect();
        assert_eq!(
            measurement_steps.len(),
            4,
            "4 possible measurement outcomes"
        );
    }

    #[test]
    fn test_teleportation_corrections_cover_all_paulis() {
        let protocol = teleportation_protocol();
        let corrections: Vec<_> = protocol.iter().filter_map(|s| s.bob_correction).collect();
        assert!(corrections.contains(&"I (no correction)"));
        assert!(corrections.contains(&"X (bit flip)"));
        assert!(corrections.contains(&"Z (phase flip)"));
        assert!(corrections.contains(&"ZX (both)"));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__automata.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__automata.rs bytes=6878 sha256=f67c7d67dc3c4f040f6ad8e02ab400d0f7e4e0e55a1baeb2caadd6de0cd7e2e8

#[derive(Debug, Clone)]
pub struct Rule110State {
    pub cells: Vec<bool>,
    pub generation: usize,
}

#[derive(Debug, Clone)]
pub struct HypergraphState {
    pub edges: Vec<(usize, usize)>,
    pub generation: usize,
}

#[derive(Debug, Clone)]
pub struct TeleportationStep {
    pub step_name: &'static str,
    pub state_description: String,
    pub classical_bits: Option<(bool, bool)>,
    pub bob_correction: Option<&'static str>,
}

impl Rule110State {
    pub fn step(&self) -> Rule110State {
        let n = self.cells.len();
        let lookup = |l: bool, c: bool, r: bool| -> bool {
            match (l, c, r) {
                (true, true, true) => false,    // 111 -> 0
                (true, true, false) => true,    // 110 -> 1
                (true, false, true) => true,    // 101 -> 1
                (true, false, false) => false,  // 100 -> 0
                (false, true, true) => true,    // 011 -> 1
                (false, true, false) => true,   // 010 -> 1
                (false, false, true) => true,   // 001 -> 1
                (false, false, false) => false, // 000 -> 0
            }
        };
        let new_cells: Vec<bool> = (0..n)
            .map(|i| {
                let l = match i > 0 {
                    true => self.cells[i - 1],
                    false => false,
                };
                let c = self.cells[i];
                let r = match i + 1 < n {
                    true => self.cells[i + 1],
                    false => false,
                };
                lookup(l, c, r)
            })
            .collect();
        Rule110State {
            cells: new_cells,
            generation: self.generation + 1,
        }
    }

    pub fn population(&self) -> usize {
        self.cells.iter().filter(|&&c| c).count()
    }
}

pub fn rule_110_single_seed(width: usize) -> Rule110State {
    let cells: Vec<bool> = (0..width).map(|i| i == width - 1).collect();
    Rule110State {
        cells,
        generation: 0,
    }
}

pub fn hypergraph_rewrite(state: &HypergraphState) -> HypergraphState {
    let next_node = state
        .edges
        .iter()
        .flat_map(|&(a, b)| vec![a, b])
        .max()
        .unwrap_or(0)
        + 1;

    let new_edges: Vec<(usize, usize)> = state
        .edges
        .iter()
        .enumerate()
        .flat_map(|(i, &(x, y))| {
            state
                .edges
                .iter()
                .enumerate()
                .filter(move |&(j, &(a, _))| j > i && a == y) // {y, z} where a=y
                .take(1)
                .flat_map(move |(_, &(_, _z))| {
                    let w = next_node;
                    vec![(w, y), (y, w), (w, x)]
                })
        })
        .collect();

    let remaining: Vec<(usize, usize)> = match new_edges.is_empty() {
        true => state.edges.clone(), // no match, keep as-is
        false => {
            let mut kept = state.edges[2..].to_vec();
            kept.extend(new_edges);
            kept
        }
    };

    HypergraphState {
        edges: remaining,
        generation: state.generation + 1,
    }
}

pub fn teleportation_protocol() -> Vec<TeleportationStep> {
    vec![
        TeleportationStep {
            step_name: "1. Initial State",
            state_description: "|psi>_A x |Phi+>_BC = (alpha|0>+beta|1>) x (|00>+|11>)/sqrt(2)".into(),
            classical_bits: None,
            bob_correction: None,
        },
        TeleportationStep {
            step_name: "2. Alice applies CNOT_{A->B}",
            state_description: "alpha|0>(|00>+|11>)/sqrt(2) + beta|1>(|10>+|01>)/sqrt(2)".into(),
            classical_bits: None,
            bob_correction: None,
        },
        TeleportationStep {
            step_name: "3. Alice applies H_A",
            state_description: "(1/2)[|00>(alpha|0>+beta|1>) + |01>(alpha|1>+beta|0>) + |10>(alpha|0>-beta|1>) + |11>(alpha|1>-beta|0>)]".into(),
            classical_bits: None,
            bob_correction: None,
        },
        TeleportationStep {
            step_name: "4a. Alice measures |00>",
            state_description: "Bob has alpha|0> + beta|1> = |psi>".into(),
            classical_bits: Some((false, false)),
            bob_correction: Some("I (no correction)"),
        },
        TeleportationStep {
            step_name: "4b. Alice measures |01>",
            state_description: "Bob has alpha|1> + beta|0>".into(),
            classical_bits: Some((false, true)),
            bob_correction: Some("X (bit flip)"),
        },
        TeleportationStep {
            step_name: "4c. Alice measures |10>",
            state_description: "Bob has alpha|0> - beta|1>".into(),
            classical_bits: Some((true, false)),
            bob_correction: Some("Z (phase flip)"),
        },
        TeleportationStep {
            step_name: "4d. Alice measures |11>",
            state_description: "Bob has alpha|1> - beta|0>".into(),
            classical_bits: Some((true, true)),
            bob_correction: Some("ZX (both)"),
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_rule_110_single_seed_grows() {
        let state = rule_110_single_seed(20);
        let after_5 = (0..5).fold(state.clone(), |s, _| s.step());
        assert!(
            after_5.population() > state.population(),
            "Rule 110 from single seed should grow in 5 steps"
        );
    }

    #[test]
    fn test_hypergraph_rewrite_produces_more_edges() {
        let initial = HypergraphState {
            edges: vec![(0, 1), (1, 2)],
            generation: 0,
        };
        let step1 = hypergraph_rewrite(&initial);
        assert!(
            step1.edges.len() >= 3,
            "Rewrite {{0,1},{1,2}} produces >=3 edges"
        );
        assert_eq!(step1.generation, 1);
    }

    #[test]
    fn test_teleportation_has_4_measurement_outcomes() {
        let protocol = teleportation_protocol();
        let measurement_steps: Vec<_> = protocol
            .iter()
            .filter(|s| s.classical_bits.is_some())
            .collect();
        assert_eq!(
            measurement_steps.len(),
            4,
            "4 possible measurement outcomes"
        );
    }

    #[test]
    fn test_teleportation_corrections_cover_all_paulis() {
        let protocol = teleportation_protocol();
        let corrections: Vec<_> = protocol.iter().filter_map(|s| s.bob_correction).collect();
        assert!(corrections.contains(&"I (no correction)"));
        assert!(corrections.contains(&"X (bit flip)"));
        assert!(corrections.contains(&"Z (phase flip)"));
        assert!(corrections.contains(&"ZX (both)"));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__automata.rs
