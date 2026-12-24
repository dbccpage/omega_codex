
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

pub type Symbol = u8;

pub const BLANK: Symbol = 0;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Direction {
    Left,
    Right,
    Stay,
}

impl Direction {
    pub fn apply(self, head: usize, tape_len: usize) -> (usize, bool) {
        match self {
            Direction::Left => (head.saturating_sub(1), head == 0),
            Direction::Right => (head + 1, head + 1 >= tape_len),
            Direction::Stay => (head, false),
        }
    }
}

pub type State = usize;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Transition {
    pub from_state: State,
    pub read_symbol: Symbol,
    pub to_state: State,
    pub write_symbol: Symbol,
    pub direction: Direction,
}

impl Transition {
    pub fn new(from: State, read: Symbol, to: State, write: Symbol, dir: Direction) -> Self {
        Self {
            from_state: from,
            read_symbol: read,
            to_state: to,
            write_symbol: write,
            direction: dir,
        }
    }

    pub fn key(&self) -> (State, Symbol) {
        (self.from_state, self.read_symbol)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TuringMachine {
    pub name: String,
    pub states: Vec<State>,
    pub alphabet: Vec<Symbol>,
    pub initial_state: State,
    pub accept_state: State,
    pub reject_state: State,
    pub transitions: HashMap<(State, Symbol), Transition>,
}

impl TuringMachine {
    pub fn new(name: &str, num_states: usize, alphabet_size: usize) -> Self {
        let states: Vec<State> = (0..num_states).collect();
        let alphabet: Vec<Symbol> = (0..alphabet_size as u8).collect();
        Self {
            name: name.to_string(),
            states,
            alphabet,
            initial_state: 0,
            accept_state: num_states.saturating_sub(2),
            reject_state: num_states.saturating_sub(1),
            transitions: HashMap::new(),
        }
    }

    pub fn add_transition(&self, t: Transition) -> Self {
        let mut new_transitions = self.transitions.clone();
        new_transitions.insert(t.key(), t);
        Self {
            transitions: new_transitions,
            ..self.clone()
        }
    }

    pub fn is_halting(&self, state: State) -> bool {
        state == self.accept_state || state == self.reject_state
    }

    pub fn get_transition(&self, state: State, symbol: Symbol) -> Option<&Transition> {
        self.transitions.get(&(state, symbol))
    }

    pub fn state_count(&self) -> usize {
        self.states.len()
    }

    pub fn alphabet_size(&self) -> usize {
        self.alphabet.len()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Configuration {
    pub state: State,
    pub tape: Vec<Symbol>,
    pub head: usize,
}

impl Configuration {
    pub fn new(state: State, tape: Vec<Symbol>, head: usize) -> Self {
        Self { state, tape, head }
    }

    pub fn initial(initial_state: State, input: &[Symbol]) -> Self {
        let tape = input
            .is_empty()
            .then(|| vec![BLANK])
            .unwrap_or_else(|| input.to_vec());
        Self {
            state: initial_state,
            tape,
            head: 0,
        }
    }

    pub fn read(&self) -> Symbol {
        self.tape.get(self.head).copied().unwrap_or(BLANK)
    }

    pub fn step(&self, t: &Transition) -> Self {
        let mut new_tape = self.tape.clone();

        (new_tape.len()..=self.head).for_each(|_| new_tape.push(BLANK));

        new_tape[self.head] = t.write_symbol;

        let (new_head, needs_extend) = t.direction.apply(self.head, new_tape.len());

        needs_extend.then(|| new_tape.push(BLANK));

        let (final_tape, final_head) = (t.direction == Direction::Left && self.head == 0)
            .then(|| {
                let mut extended = vec![BLANK];
                extended.extend(new_tape.iter());
                (extended, 0)
            })
            .unwrap_or((new_tape, new_head));

        Self {
            state: t.to_state,
            tape: final_tape,
            head: final_head,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ComputationResult {
    Accept {
        steps: usize,
        final_tape: Vec<Symbol>,
    },
    Reject {
        steps: usize,
        final_tape: Vec<Symbol>,
    },
    Timeout {
        steps: usize,
        config: Configuration,
    },
    Stuck {
        steps: usize,
        config: Configuration,
    },
}

impl ComputationResult {
    pub fn is_accept(&self) -> bool {
        matches!(self, ComputationResult::Accept { .. })
    }

    pub fn is_halted(&self) -> bool {
        matches!(
            self,
            ComputationResult::Accept { .. } | ComputationResult::Reject { .. }
        )
    }

    pub fn steps(&self) -> usize {
        match self {
            ComputationResult::Accept { steps, .. } => *steps,
            ComputationResult::Reject { steps, .. } => *steps,
            ComputationResult::Timeout { steps, .. } => *steps,
            ComputationResult::Stuck { steps, .. } => *steps,
        }
    }
}

pub fn run_tm(tm: &TuringMachine, input: &[Symbol], max_steps: usize) -> ComputationResult {
    let initial = Configuration::initial(tm.initial_state, input);

    (0..max_steps)
        .try_fold(initial, |config, step| {
            (config.state == tm.accept_state)
                .then(|| {
                    Err(ComputationResult::Accept {
                        steps: step,
                        final_tape: config.tape.clone(),
                    })
                })
                .or_else(|| {
                    (config.state == tm.reject_state).then(|| {
                        Err(ComputationResult::Reject {
                            steps: step,
                            final_tape: config.tape.clone(),
                        })
                    })
                })
                .unwrap_or_else(|| {
                    tm.get_transition(config.state, config.read())
                        .map(|t| Ok(config.step(t)))
                        .unwrap_or_else(|| {
                            Err(ComputationResult::Stuck {
                                steps: step,
                                config,
                            })
                        })
                })
        })
        .err()
        .unwrap_or_else(|| ComputationResult::Timeout {
            steps: max_steps,
            config: Configuration::initial(tm.initial_state, input),
        })
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TMEncoding {
    pub code: Vec<u8>,
    pub description: String,
}

impl TMEncoding {
    pub fn encode(tm: &TuringMachine) -> Self {
        let mut code = Vec::new();

        code.push(tm.state_count() as u8);
        code.push(tm.alphabet_size() as u8);
        code.push(tm.initial_state as u8);
        code.push(tm.accept_state as u8);
        code.push(tm.reject_state as u8);

        tm.transitions.values().for_each(|t| {
            code.push(t.from_state as u8);
            code.push(t.read_symbol);
            code.push(t.to_state as u8);
            code.push(t.write_symbol);
            code.push(match t.direction {
                Direction::Left => 0,
                Direction::Right => 1,
                Direction::Stay => 2,
            });
        });

        Self {
            code,
            description: tm.name.clone(),
        }
    }

    pub fn decode(&self) -> Option<TuringMachine> {
        (self.code.len() >= 5).then(|| {
            let num_states = self.code[0] as usize;
            let alphabet_size = self.code[1] as usize;
            let initial = self.code[2] as usize;
            let accept = self.code[3] as usize;
            let reject = self.code[4] as usize;

            let transitions: HashMap<(State, Symbol), Transition> = self.code[5..]
                .chunks_exact(5)
                .filter_map(|chunk| {
                    let t = Transition::new(
                        chunk[0] as usize,
                        chunk[1],
                        chunk[2] as usize,
                        chunk[3],
                        match chunk[4] {
                            0 => Direction::Left,
                            1 => Direction::Right,
                            _ => Direction::Stay,
                        },
                    );
                    Some((t.key(), t))
                })
                .collect();

            TuringMachine {
                name: self.description.clone(),
                states: (0..num_states).collect(),
                alphabet: (0..alphabet_size as u8).collect(),
                initial_state: initial,
                accept_state: accept,
                reject_state: reject,
                transitions,
            }
        })
    }

    pub fn godel_number(&self) -> u128 {
        self.code.iter().fold(0u128, |acc, &b| {
            acc.saturating_mul(256).saturating_add(b as u128)
        })
    }
}

pub fn universal_simulate(
    encoding: &TMEncoding,
    input: &[Symbol],
    max_steps: usize,
) -> Option<ComputationResult> {
    encoding.decode().map(|tm| run_tm(&tm, input, max_steps))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum HaltingStatus {
    Halts,
    Loops,
    Unknown,
}

pub fn bounded_halting_oracle(tm: &TuringMachine, input: &[Symbol], bound: usize) -> HaltingStatus {
    match run_tm(tm, input, bound) {
        ComputationResult::Accept { .. } | ComputationResult::Reject { .. } => HaltingStatus::Halts,
        ComputationResult::Stuck { .. } => HaltingStatus::Halts,
        ComputationResult::Timeout { .. } => HaltingStatus::Unknown,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DiagonalWitness {
    pub machine_index: usize,
    pub self_application: bool,
    pub contradiction: bool,
}

impl DiagonalWitness {
    pub fn construct(halting_matrix: &[Vec<bool>]) -> Self {
        let n = halting_matrix.len();
        let diagonal: Vec<bool> = halting_matrix
            .iter()
            .enumerate()
            .map(|(i, row)| row.get(i).map(|&b| !b).unwrap_or(true))
            .collect();

        let differs_from_all = halting_matrix
            .iter()
            .enumerate()
            .all(|(i, row)| row.get(i) != diagonal.get(i));

        Self {
            machine_index: n,
            self_application: true,
            contradiction: differs_from_all,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HaltingObstruction {
    pub dimension: usize,
    pub obstruction_class: String,
    pub witnesses: Vec<DiagonalWitness>,
}

impl HaltingObstruction {
    pub fn new() -> Self {
        Self {
            dimension: 1,
            obstruction_class: "diagonal".to_string(),
            witnesses: Vec::new(),
        }
    }

    pub fn add_witness(&self, w: DiagonalWitness) -> Self {
        let mut new_witnesses = self.witnesses.clone();
        new_witnesses.push(w);
        Self {
            witnesses: new_witnesses,
            ..self.clone()
        }
    }

    pub fn is_nontrivial(&self) -> bool {
        self.witnesses.iter().any(|w| w.contradiction)
    }
}

impl Default for HaltingObstruction {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SemanticProperty {
    pub name: String,
    pub description: String,
    pub is_trivial: bool,
}

impl SemanticProperty {
    pub fn new(name: &str, description: &str, is_trivial: bool) -> Self {
        Self {
            name: name.to_string(),
            description: description.to_string(),
            is_trivial,
        }
    }

    pub fn totality() -> Self {
        Self::new("totality", "function is total (halts on all inputs)", false)
    }

    pub fn emptiness() -> Self {
        Self::new("emptiness", "function never halts", false)
    }

    pub fn computes_zero() -> Self {
        Self::new("computes_zero", "function computes constant 0", false)
    }

    pub fn identity() -> Self {
        Self::new("identity", "function is the identity", false)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RiceVerdict {
    pub property: SemanticProperty,
    pub is_decidable: bool,
    pub reason: String,
}

impl RiceVerdict {
    pub fn judge(property: &SemanticProperty) -> Self {
        let is_decidable = property.is_trivial;
        let reason = is_decidable
            .then(|| "Trivial property (empty or universal) is decidable".to_string())
            .unwrap_or_else(|| "Non-trivial semantic property: Rice's theorem applies".to_string());

        Self {
            property: property.clone(),
            is_decidable,
            reason,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ComputabilityClass {
    Recursive, // Decidable: both L and complement are RE
    RE,        // Recursively enumerable: semidecidable
    CoRE,      // Complement is RE
    Neither,   // Not even RE
}

impl ComputabilityClass {
    pub fn union(self, other: Self) -> Self {
        match (self, other) {
            (ComputabilityClass::Recursive, ComputabilityClass::Recursive) => {
                ComputabilityClass::Recursive
            }
            (ComputabilityClass::RE, ComputabilityClass::RE) => ComputabilityClass::RE,
            (ComputabilityClass::CoRE, ComputabilityClass::CoRE) => ComputabilityClass::CoRE,
            _ => ComputabilityClass::Neither,
        }
    }

    pub fn intersection(self, other: Self) -> Self {
        match (self, other) {
            (ComputabilityClass::Recursive, ComputabilityClass::Recursive) => {
                ComputabilityClass::Recursive
            }
            (ComputabilityClass::RE, ComputabilityClass::RE) => ComputabilityClass::RE,
            (ComputabilityClass::CoRE, ComputabilityClass::CoRE) => ComputabilityClass::CoRE,
            _ => ComputabilityClass::Neither,
        }
    }

    pub fn complement(self) -> Self {
        match self {
            ComputabilityClass::Recursive => ComputabilityClass::Recursive,
            ComputabilityClass::RE => ComputabilityClass::CoRE,
            ComputabilityClass::CoRE => ComputabilityClass::RE,
            ComputabilityClass::Neither => ComputabilityClass::Neither,
        }
    }

    pub fn is_decidable(self) -> bool {
        self == ComputabilityClass::Recursive
    }

    pub fn is_semidecidable(self) -> bool {
        matches!(self, ComputabilityClass::Recursive | ComputabilityClass::RE)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ComputabilityLanguage {
    pub name: String,
    pub class: ComputabilityClass,
}

impl ComputabilityLanguage {
    pub fn new(name: &str, class: ComputabilityClass) -> Self {
        Self {
            name: name.to_string(),
            class,
        }
    }

    pub fn halting() -> Self {
        Self::new("K (halting)", ComputabilityClass::RE)
    }

    pub fn non_halting() -> Self {
        Self::new("~K (non-halting)", ComputabilityClass::CoRE)
    }

    pub fn totality() -> Self {
        Self::new("Tot (totality)", ComputabilityClass::CoRE)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ManyOneReduction {
    pub source: String,
    pub target: String,
    pub reduction_name: String,
}

impl ManyOneReduction {
    pub fn new(source: &str, target: &str, name: &str) -> Self {
        Self {
            source: source.to_string(),
            target: target.to_string(),
            reduction_name: name.to_string(),
        }
    }

    pub fn compose(&self, other: &Self) -> Option<Self> {
        (self.target == other.source).then(|| Self {
            source: self.source.clone(),
            target: other.target.clone(),
            reduction_name: format!("{};{}", self.reduction_name, other.reduction_name),
        })
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReducibilityCategory {
    pub objects: Vec<ComputabilityLanguage>,
    pub morphisms: Vec<ManyOneReduction>,
}

impl ReducibilityCategory {
    pub fn new() -> Self {
        Self {
            objects: Vec::new(),
            morphisms: Vec::new(),
        }
    }

    pub fn add_object(&self, lang: ComputabilityLanguage) -> Self {
        let mut new_objects = self.objects.clone();
        new_objects.push(lang);
        Self {
            objects: new_objects,
            ..self.clone()
        }
    }

    pub fn add_morphism(&self, reduction: ManyOneReduction) -> Self {
        let mut new_morphisms = self.morphisms.clone();
        new_morphisms.push(reduction);
        Self {
            morphisms: new_morphisms,
            ..self.clone()
        }
    }

    pub fn reduces_to(&self, source: &str, target: &str) -> bool {
        self.morphisms
            .iter()
            .any(|r| r.source == source && r.target == target)
    }

    pub fn is_hard_for(&self, candidate: &str, class: ComputabilityClass) -> bool {
        self.objects
            .iter()
            .filter(|o| o.class == class)
            .all(|o| self.reduces_to(&o.name, candidate))
    }
}

impl Default for ReducibilityCategory {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ArithmeticLevel {
    pub level: usize,
    pub is_sigma: bool, // true = Sigma_n, false = Pi_n
}

impl ArithmeticLevel {
    pub fn sigma(n: usize) -> Self {
        Self {
            level: n,
            is_sigma: true,
        }
    }

    pub fn pi(n: usize) -> Self {
        Self {
            level: n,
            is_sigma: false,
        }
    }

    pub fn delta(n: usize) -> Self {
        Self {
            level: n,
            is_sigma: true,
        }
    }

    pub fn complement(self) -> Self {
        Self {
            level: self.level,
            is_sigma: !self.is_sigma,
        }
    }

    pub fn union(self, other: Self) -> Self {
        match (self.is_sigma, other.is_sigma) {
            (true, true) => Self::sigma(self.level.max(other.level)),
            (false, false) => Self::pi(self.level.max(other.level) + 1),
            _ => Self::sigma(self.level.max(other.level) + 1),
        }
    }

    pub fn is_recursive(self) -> bool {
        self.level == 0
    }

    pub fn is_re(self) -> bool {
        self.is_sigma && self.level == 1
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArithmeticClassification {
    pub name: String,
    pub level: ArithmeticLevel,
    pub quantifier_prefix: String,
}

impl ArithmeticClassification {
    pub fn new(name: &str, level: ArithmeticLevel) -> Self {
        let prefix = (0..level.level)
            .map(|i| {
                let base_is_exists = level.is_sigma;
                let is_exists = (i % 2 == 0) == base_is_exists;
                is_exists.then(|| 'E').unwrap_or('A')
            })
            .collect();

        Self {
            name: name.to_string(),
            level,
            quantifier_prefix: prefix,
        }
    }

    pub fn halting_set() -> Self {
        Self::new("K", ArithmeticLevel::sigma(1))
    }

    pub fn totality_set() -> Self {
        Self::new("Tot", ArithmeticLevel::pi(2))
    }

    pub fn fin_set() -> Self {
        Self::new("Fin", ArithmeticLevel::sigma(2))
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RecursionFixedPoint {
    pub operator_description: String,
    pub fixed_point_index: usize,
    pub is_total: bool,
}

impl RecursionFixedPoint {
    pub fn new(desc: &str, index: usize, is_total: bool) -> Self {
        Self {
            operator_description: desc.to_string(),
            fixed_point_index: index,
            is_total,
        }
    }

    pub fn smn_apply(program_index: usize, fixed_input: usize) -> usize {
        program_index.wrapping_mul(1000).wrapping_add(fixed_input)
    }

    pub fn quine_index() -> Self {
        Self::new("quine (self-printing program)", 42, true)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SelfReferentialProgram {
    pub name: String,
    pub description: String,
    pub uses_own_index: bool,
}

impl SelfReferentialProgram {
    pub fn quine() -> Self {
        Self {
            name: "quine".to_string(),
            description: "Outputs its own source code".to_string(),
            uses_own_index: true,
        }
    }

    pub fn virus() -> Self {
        Self {
            name: "replicator".to_string(),
            description: "Copies itself to another location".to_string(),
            uses_own_index: true,
        }
    }

    pub fn paradox() -> Self {
        Self {
            name: "paradox".to_string(),
            description: "Halts iff it doesn't halt (diagonal program)".to_string(),
            uses_own_index: true,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BusyBeaverBound {
    pub states: usize,
    pub lower_bound: u64,
    pub is_exact: bool,
}

impl BusyBeaverBound {
    pub fn new(states: usize, lower_bound: u64, is_exact: bool) -> Self {
        Self {
            states,
            lower_bound,
            is_exact,
        }
    }

    pub fn known_values() -> Vec<Self> {
        vec![
            Self::new(1, 1, true),
            Self::new(2, 4, true),
            Self::new(3, 6, true),
            Self::new(4, 13, true),
            Self::new(5, 4098, false),     // Lower bound, exact unknown
            Self::new(6, u64::MAX, false), // Astronomically large
        ]
    }

    pub fn shift_lower_bound(&self) -> u64 {
        self.lower_bound
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BusyBeaverDominance {
    pub computable_function: String,
    pub domination_point: usize,
}

impl BusyBeaverDominance {
    pub fn dominates(f_name: &str, f_growth: impl Fn(usize) -> u64) -> Self {
        let bounds = BusyBeaverBound::known_values();
        let domination_point = bounds
            .iter()
            .enumerate()
            .find(|(_, b)| b.lower_bound > f_growth(b.states))
            .map(|(i, _)| i)
            .unwrap_or(bounds.len());

        Self {
            computable_function: f_name.to_string(),
            domination_point,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Oracle {
    pub name: String,
    pub membership: Vec<bool>, // finite approximation
}

impl Oracle {
    pub fn new(name: &str, membership: Vec<bool>) -> Self {
        Self {
            name: name.to_string(),
            membership,
        }
    }

    pub fn query(&self, x: usize) -> bool {
        self.membership.get(x).copied().unwrap_or(false)
    }

    pub fn empty() -> Self {
        Self::new("empty", vec![])
    }

    pub fn halting(size: usize) -> Self {
        let membership = (0..size).map(|i| i % 2 == 0).collect();
        Self::new("K", membership)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OracleTM {
    pub base_machine: TuringMachine,
    pub oracle: Oracle,
    pub query_state: State,
    pub yes_state: State,
    pub no_state: State,
}

impl OracleTM {
    pub fn new(tm: TuringMachine, oracle: Oracle) -> Self {
        let n = tm.state_count();
        Self {
            base_machine: tm,
            oracle,
            query_state: n,
            yes_state: n + 1,
            no_state: n + 2,
        }
    }

    pub fn relativized_halting(&self, input: &[Symbol], max_steps: usize) -> HaltingStatus {
        let result = run_tm(&self.base_machine, input, max_steps);
        match result {
            ComputationResult::Accept { .. } | ComputationResult::Reject { .. } => {
                HaltingStatus::Halts
            }
            _ => HaltingStatus::Unknown,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TuringDegree {
    pub name: String,
    pub representative: String,
    pub is_recursive: bool,
}

impl TuringDegree {
    pub fn zero() -> Self {
        Self {
            name: "0".to_string(),
            representative: "recursive sets".to_string(),
            is_recursive: true,
        }
    }

    pub fn zero_prime() -> Self {
        Self {
            name: "0'".to_string(),
            representative: "K (halting)".to_string(),
            is_recursive: false,
        }
    }

    pub fn zero_double_prime() -> Self {
        Self {
            name: "0''".to_string(),
            representative: "K' (halting relative to K)".to_string(),
            is_recursive: false,
        }
    }

    pub fn jump(&self) -> Self {
        Self {
            name: format!("{}'", self.name),
            representative: format!("K^{{{}}}", self.representative),
            is_recursive: false,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ComputationMorphism {
    pub source: String,
    pub target: String,
    pub morphism_type: MorphismType,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MorphismType {
    Reduction,  // A <=_m B
    Simulation, // M simulates N
    Embedding,  // Faithful encoding
    Quotient,   // Equivalence collapse
}

impl ComputationMorphism {
    pub fn reduction(source: &str, target: &str) -> Self {
        Self {
            source: source.to_string(),
            target: target.to_string(),
            morphism_type: MorphismType::Reduction,
        }
    }

    pub fn simulation(source: &str, target: &str) -> Self {
        Self {
            source: source.to_string(),
            target: target.to_string(),
            morphism_type: MorphismType::Simulation,
        }
    }

    pub fn compose(&self, other: &Self) -> Option<Self> {
        (self.target == other.source).then(|| Self {
            source: self.source.clone(),
            target: other.target.clone(),
            morphism_type: self.morphism_type.clone(),
        })
    }

    pub fn identity(object: &str) -> Self {
        Self {
            source: object.to_string(),
            target: object.to_string(),
            morphism_type: MorphismType::Embedding,
        }
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ComputationCategory {
    pub objects: Vec<String>,
    pub morphisms: Vec<ComputationMorphism>,
}

impl ComputationCategory {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_object(&self, name: &str) -> Self {
        let mut new_objects = self.objects.clone();
        new_objects.push(name.to_string());
        Self {
            objects: new_objects,
            ..self.clone()
        }
    }

    pub fn add_morphism(&self, m: ComputationMorphism) -> Self {
        let mut new_morphisms = self.morphisms.clone();
        new_morphisms.push(m);
        Self {
            morphisms: new_morphisms,
            ..self.clone()
        }
    }

    pub fn check_composition_closure(&self) -> bool {
        self.morphisms
            .iter()
            .flat_map(|f| self.morphisms.iter().filter_map(move |g| f.compose(g)))
            .all(|composed| {
                self.morphisms
                    .iter()
                    .any(|m| m.source == composed.source && m.target == composed.target)
            })
    }

    pub fn hom(&self, source: &str, target: &str) -> Vec<&ComputationMorphism> {
        self.morphisms
            .iter()
            .filter(|m| m.source == source && m.target == target)
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_direction_apply() {
        assert_eq!(Direction::Right.apply(0, 5), (1, false));
        assert_eq!(Direction::Left.apply(0, 5), (0, true));
        assert_eq!(Direction::Stay.apply(2, 5), (2, false));
    }

    #[test]
    fn test_turing_machine_creation() {
        let tm = TuringMachine::new("test", 5, 3);
        assert_eq!(tm.state_count(), 5);
        assert_eq!(tm.alphabet_size(), 3);
        assert!(!tm.is_halting(0));
        assert!(tm.is_halting(tm.accept_state));
    }

    #[test]
    fn test_configuration_step() {
        let config = Configuration::new(0, vec![0, 1, 0], 1);
        let t = Transition::new(0, 1, 1, 2, Direction::Right);
        let new_config = config.step(&t);
        assert_eq!(new_config.state, 1);
        assert_eq!(new_config.tape[1], 2);
        assert_eq!(new_config.head, 2);
    }

    #[test]
    fn test_simple_tm_run() {
        let tm = TuringMachine::new("writer", 3, 2).add_transition(Transition::new(
            0,
            0,
            1,
            1,
            Direction::Right,
        ));
        let tm_with_accept = TuringMachine {
            accept_state: 1,
            ..tm
        };
        let result = run_tm(&tm_with_accept, &[0], 100);
        assert!(result.is_accept());
    }

    #[test]
    fn test_tm_encoding_roundtrip() {
        let tm = TuringMachine::new("test", 4, 2)
            .add_transition(Transition::new(0, 0, 1, 1, Direction::Right))
            .add_transition(Transition::new(1, 1, 2, 0, Direction::Left));
        let encoding = TMEncoding::encode(&tm);
        let decoded = encoding.decode().unwrap();
        assert_eq!(decoded.state_count(), tm.state_count());
        assert_eq!(decoded.alphabet_size(), tm.alphabet_size());
    }

    #[test]
    fn test_diagonal_witness() {
        let matrix = vec![
            vec![true, false, true],
            vec![false, true, false],
            vec![true, true, false],
        ];
        let witness = DiagonalWitness::construct(&matrix);
        assert!(witness.contradiction);
    }

    #[test]
    fn test_computability_class_closure() {
        assert_eq!(
            ComputabilityClass::Recursive.union(ComputabilityClass::Recursive),
            ComputabilityClass::Recursive
        );
        assert_eq!(
            ComputabilityClass::RE.complement(),
            ComputabilityClass::CoRE
        );
        assert!(ComputabilityClass::Recursive.is_decidable());
        assert!(ComputabilityClass::RE.is_semidecidable());
    }

    #[test]
    fn test_many_one_reduction_compose() {
        let r1 = ManyOneReduction::new("A", "B", "f");
        let r2 = ManyOneReduction::new("B", "C", "g");
        let composed = r1.compose(&r2).unwrap();
        assert_eq!(composed.source, "A");
        assert_eq!(composed.target, "C");
    }

    #[test]
    fn test_arithmetic_level() {
        let sigma1 = ArithmeticLevel::sigma(1);
        assert!(sigma1.is_re());
        assert!(!sigma1.is_recursive());

        let sigma0 = ArithmeticLevel::sigma(0);
        assert!(sigma0.is_recursive());
    }

    #[test]
    fn test_rice_theorem() {
        let totality = SemanticProperty::totality();
        let verdict = RiceVerdict::judge(&totality);
        assert!(!verdict.is_decidable);
    }

    #[test]
    fn test_busy_beaver_bounds() {
        let bounds = BusyBeaverBound::known_values();
        assert!(bounds.len() >= 4);
        assert!(bounds[0].is_exact);
        assert_eq!(bounds[1].lower_bound, 4);
    }

    #[test]
    fn test_oracle_query() {
        let oracle = Oracle::new("test", vec![true, false, true]);
        assert!(oracle.query(0));
        assert!(!oracle.query(1));
        assert!(oracle.query(2));
        assert!(!oracle.query(100)); // Out of bounds
    }

    #[test]
    fn test_turing_degree_jump() {
        let zero = TuringDegree::zero();
        let zero_prime = zero.jump();
        assert_eq!(zero_prime.name, "0'");
        assert!(!zero_prime.is_recursive);
    }

    #[test]
    fn test_computation_morphism_compose() {
        let f = ComputationMorphism::reduction("A", "B");
        let g = ComputationMorphism::reduction("B", "C");
        let fg = f.compose(&g).unwrap();
        assert_eq!(fg.source, "A");
        assert_eq!(fg.target, "C");
    }

    #[test]
    fn test_computation_category() {
        let cat = ComputationCategory::new()
            .add_object("A")
            .add_object("B")
            .add_morphism(ComputationMorphism::reduction("A", "B"));

        assert_eq!(cat.objects.len(), 2);
        assert_eq!(cat.hom("A", "B").len(), 1);
    }

    #[test]
    fn test_halting_obstruction() {
        let matrix = vec![vec![true, false], vec![false, true]];
        let witness = DiagonalWitness::construct(&matrix);
        let obstruction = HaltingObstruction::new().add_witness(witness);
        assert!(obstruction.is_nontrivial());
    }

    #[test]
    fn test_smn_theorem() {
        let result = RecursionFixedPoint::smn_apply(5, 3);
        assert_eq!(result, 5003);
    }

    #[test]
    fn test_self_referential_programs() {
        let quine = SelfReferentialProgram::quine();
        assert!(quine.uses_own_index);

        let paradox = SelfReferentialProgram::paradox();
        assert!(paradox.uses_own_index);
    }
}
