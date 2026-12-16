// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__obstruction_map.rs bytes=28060 sha256=fb7c624a35d7d5daded1927fe3de781a12e4dc8197427ecdc287672c4de8dc71
//! --- yaml
//! title: Obstruction Map
//! file_name: omega_engine_obstruction_map.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/omega_engine/omega_engine_obstruction_map.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! lambda: L108
//! tower_address: ascent/lambdas/l108/obstruction_map.rs
//! content_hash: 520991471058266dc8d4f588c9bc98e60f920c4772b8efcf5da16fae9be888f1
//! version: 2
//! ---
//! # Obstruction Map — Topological Field Over Reasoning Space
//!
//! Converts `MotifMiner` failure motifs into executable pruning rules with
//! thermodynamic decay. Each rule is a structural pattern matcher on
//! `ProofState` that blocks known-bad `ReasoningMove`s before they waste
//! search budget.
//!
//! Bridges the immune system (`AntiMorphism` text matching) with structural
//! pattern matching on the proof-state graph.

use std::collections::HashSet;

use aho_corasick::AhoCorasick;

use crate::omega_engine::omega_engine_immune::AntiMorphism;
use crate::omega_engine::omega_engine_motifs::ObstructionMotif;
use crate::omega_engine::proof_state::{Goal, MathObjectKind, ProofState};

// ---------------------------------------------------------------------------
// StatePattern — structural pattern matching on ProofState
// ---------------------------------------------------------------------------

/// Structural pattern matching on ProofState.
#[derive(Clone, Debug)]
pub enum StatePattern {
    /// State contains an object of this kind.
    HasObjectKind(MathObjectKind),
    /// State contains this goal.
    HasGoal(Goal),
    /// State's L1 obstruction is above this threshold.
    L1Above(f64),
    /// All sub-patterns must match.
    And(Vec<StatePattern>),
    /// At least one sub-pattern must match.
    Or(Vec<StatePattern>),
    /// Matches any state unconditionally.
    Any,
}

impl StatePattern {
    /// Evaluate this pattern against a proof state.
    ///
    /// `l1` is the externally-computed L1 obstruction for the state
    /// (since ProofState itself doesn't carry it).
    pub fn matches(&self, state: &ProofState, l1: f64) -> bool {
        match self {
            StatePattern::HasObjectKind(kind) => state.objects.iter().any(|o| o.kind == *kind),
            StatePattern::HasGoal(goal) => state.goals.contains(goal),
            StatePattern::L1Above(threshold) => l1 > *threshold,
            StatePattern::And(patterns) => patterns.iter().all(|p| p.matches(state, l1)),
            StatePattern::Or(patterns) => patterns.iter().any(|p| p.matches(state, l1)),
            StatePattern::Any => true,
        }
    }
}

// ---------------------------------------------------------------------------
// MovePattern — pattern matching on ReasoningMoves
// ---------------------------------------------------------------------------

/// Pattern matching on ReasoningMoves (by string key).
#[derive(Clone, Debug)]
pub enum MovePattern {
    /// Block a specific lambda by ID.
    BlockLambda(u32),
    /// Block decomposition of a specific object kind.
    BlockDecompose(MathObjectKind),
    /// Block all merge operations.
    BlockMerge,
    /// Block LLM proposals containing this keyword.
    BlockLlmKeyword(String),
    /// Block all moves unconditionally.
    BlockAll,
}

impl MovePattern {
    /// Check if a move key matches this pattern.
    ///
    /// Move keys follow the format produced by `ReasoningMove::key()`:
    /// - `"lambda:42"`
    /// - `"decompose:cluster"`
    /// - `"sign:perm_label"`
    /// - `"verify:compute_sign"`
    /// - `"merge:a+b"`
    /// - `"llm:hint_text"`
    pub fn matches_key(&self, move_key: &str) -> bool {
        match self {
            MovePattern::BlockLambda(id) => move_key == format!("lambda:{}", id),
            MovePattern::BlockDecompose(kind) => move_key == format!("decompose:{}", kind.as_str()),
            MovePattern::BlockMerge => move_key.starts_with("merge:"),
            MovePattern::BlockLlmKeyword(keyword) => {
                if let Some(hint) = move_key.strip_prefix("llm:") {
                    hint.contains(keyword.as_str())
                } else {
                    false
                }
            }
            MovePattern::BlockAll => true,
        }
    }
}

// ---------------------------------------------------------------------------
// ObstructionRule — a compiled pruning rule
// ---------------------------------------------------------------------------

/// A compiled obstruction rule derived from failure motifs.
///
/// When `state_pattern` matches the current ProofState, all moves matching
/// any of the `blocked_moves` patterns are pruned from the search frontier.
/// Rules decay over time via thermodynamic half-life.
#[derive(Clone, Debug)]
pub struct ObstructionRule {
    /// Unique rule identifier.
    pub id: String,
    /// The motif signature this rule was derived from.
    pub motif_signature: String,
    /// Structural pattern that must match the proof state.
    pub state_pattern: StatePattern,
    /// Move patterns to block when the state pattern matches.
    pub blocked_moves: Vec<MovePattern>,
    /// Rule strength: ln(frequency) * severity.
    pub strength: f64,
    /// Half-life in generations for thermodynamic decay.
    pub half_life_generations: u32,
    /// Generation at which this rule was created.
    pub created_at_generation: u64,
    /// Generation at which this rule was last activated.
    pub last_activated: u64,
    /// Number of times this rule has been activated.
    pub activation_count: u64,
}

impl ObstructionRule {
    /// Current effective strength after thermodynamic decay.
    pub fn effective_strength(&self, current_generation: u64) -> f64 {
        if self.half_life_generations == 0 {
            return self.strength;
        }
        let elapsed = current_generation.saturating_sub(self.last_activated) as f64;
        let half_life = self.half_life_generations as f64;
        // N(t) = N_0 * 2^(-t / t_half)
        self.strength * (-(elapsed / half_life) * std::f64::consts::LN_2).exp()
    }

    /// Check if this rule is expired (effective strength below threshold).
    pub fn is_expired(&self, current_generation: u64) -> bool {
        self.effective_strength(current_generation) < 0.01
    }
}

// ---------------------------------------------------------------------------
// ObstructionMap — the compiled topological field
// ---------------------------------------------------------------------------

/// The compiled obstruction map — a topological field over reasoning space.
///
/// Maintains a set of obstruction rules and provides O(1)-amortized
/// lookups for blocked moves via Aho-Corasick keyword matching (for
/// LLM keyword patterns) and structural pattern evaluation.
pub struct ObstructionMap {
    rules: Vec<ObstructionRule>,
    /// Fast keyword automaton for LLM keyword blocking.
    text_automaton: Option<AhoCorasick>,
    /// Keywords corresponding to automaton patterns (same order).
    keyword_index: Vec<String>,
    /// Current generation counter for decay calculations.
    current_generation: u64,
}

impl ObstructionMap {
    /// Create an empty obstruction map.
    pub fn new() -> Self {
        Self {
            rules: Vec::new(),
            text_automaton: None,
            keyword_index: Vec::new(),
            current_generation: 0,
        }
    }

    /// Build an obstruction map from miner output.
    pub fn from_motifs(motifs: &[ObstructionMotif]) -> Self {
        let rules = motifs_to_obstruction_rules(motifs);
        let mut map = Self::new();
        for rule in rules {
            map.add_rule(rule);
        }
        map
    }

    /// Check if a specific move is blocked in the given state.
    pub fn is_blocked(&self, state: &ProofState, l1: f64, move_key: &str) -> bool {
        for rule in &self.rules {
            if rule.is_expired(self.current_generation) {
                continue;
            }
            if rule.state_pattern.matches(state, l1) {
                for pattern in &rule.blocked_moves {
                    if pattern.matches_key(move_key) {
                        return true;
                    }
                }
            }
        }
        // Check text automaton for LLM keyword blocking
        if let Some(ref automaton) = self.text_automaton {
            if move_key.starts_with("llm:") && automaton.is_match(&move_key[4..]) {
                return true;
            }
        }
        false
    }

    /// Get all blocked move keys for a given state.
    pub fn blocked_move_keys(&self, state: &ProofState, l1: f64) -> HashSet<String> {
        let mut blocked = HashSet::new();
        for rule in &self.rules {
            if rule.is_expired(self.current_generation) {
                continue;
            }
            if rule.state_pattern.matches(state, l1) {
                for pattern in &rule.blocked_moves {
                    match pattern {
                        MovePattern::BlockLambda(id) => {
                            blocked.insert(format!("lambda:{}", id));
                        }
                        MovePattern::BlockDecompose(kind) => {
                            blocked.insert(format!("decompose:{}", kind.as_str()));
                        }
                        MovePattern::BlockMerge => {
                            blocked.insert("merge:*".to_string());
                        }
                        MovePattern::BlockLlmKeyword(kw) => {
                            blocked.insert(format!("llm_keyword:{}", kw));
                        }
                        MovePattern::BlockAll => {
                            blocked.insert("*".to_string());
                        }
                    }
                }
            }
        }
        blocked
    }

    /// Apply thermodynamic half-life decay and remove expired rules.
    pub fn decay(&mut self) {
        self.current_generation += 1;
        self.rules
            .retain(|rule| !rule.is_expired(self.current_generation));
        self.rebuild_text_automaton();
    }

    /// Add a new obstruction rule.
    pub fn add_rule(&mut self, rule: ObstructionRule) {
        self.rules.push(rule);
        self.rebuild_text_automaton();
    }

    /// Bridge from the immune system: convert active AntiMorphisms into
    /// obstruction rules with LLM keyword blocking.
    pub fn merge_from_immune(
        &mut self,
        anti_morphisms: &std::collections::HashMap<String, AntiMorphism>,
    ) {
        for (id, am) in anti_morphisms {
            if am.immune_strength < 0.1 {
                continue;
            }
            let mut blocked_moves = Vec::new();
            for pattern in &am.forbidden_patterns {
                blocked_moves.push(MovePattern::BlockLlmKeyword(pattern.clone()));
            }
            if blocked_moves.is_empty() {
                continue;
            }
            let rule = ObstructionRule {
                id: format!("immune:{}", id),
                motif_signature: am.attractor_label.clone(),
                state_pattern: StatePattern::Any,
                blocked_moves,
                strength: am.immune_strength,
                half_life_generations: 100,
                created_at_generation: self.current_generation,
                last_activated: self.current_generation,
                activation_count: am.activation_count,
            };
            // Replace existing rule with same id, or add new
            if let Some(pos) = self.rules.iter().position(|r| r.id == rule.id) {
                self.rules[pos] = rule;
            } else {
                self.rules.push(rule);
            }
        }
        self.rebuild_text_automaton();
    }

    /// Number of active (non-expired) rules.
    pub fn active_rule_count(&self) -> usize {
        self.rules
            .iter()
            .filter(|r| !r.is_expired(self.current_generation))
            .count()
    }

    /// Set the current generation counter.
    pub fn set_generation(&mut self, gen: u64) {
        self.current_generation = gen;
    }

    /// Get the current generation.
    pub fn generation(&self) -> u64 {
        self.current_generation
    }

    /// Rebuild the Aho-Corasick automaton from all LLM keyword patterns.
    fn rebuild_text_automaton(&mut self) {
        let mut keywords = Vec::new();
        for rule in &self.rules {
            if rule.is_expired(self.current_generation) {
                continue;
            }
            for pattern in &rule.blocked_moves {
                if let MovePattern::BlockLlmKeyword(kw) = pattern {
                    keywords.push(kw.clone());
                }
            }
        }
        if keywords.is_empty() {
            self.text_automaton = None;
            self.keyword_index = Vec::new();
        } else {
            self.text_automaton = AhoCorasick::new(&keywords).ok();
            self.keyword_index = keywords;
        }
    }
}

impl Default for ObstructionMap {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// Motif → ObstructionRule conversion
// ---------------------------------------------------------------------------

/// Convert miner motifs into obstruction rules.
///
/// Each motif's `subgraph_signature` is parsed to extract structural patterns.
/// The motif's frequency and severity determine the rule strength and half-life.
pub fn motifs_to_obstruction_rules(motifs: &[ObstructionMotif]) -> Vec<ObstructionRule> {
    motifs
        .iter()
        .enumerate()
        .map(|(i, motif)| {
            let state_pattern = parse_motif_signature(&motif.subgraph_signature);
            let blocked_moves = infer_blocked_moves(&motif.subgraph_signature);
            let freq = motif.frequency.max(1) as f64;
            let severity = motif.average_obstruction_magnitude;
            let strength = freq.ln_1p() * severity;
            // Higher-frequency motifs get longer half-lives (they're more reliable)
            let half_life = 50 + (freq.ln_1p() * 20.0) as u32;

            ObstructionRule {
                id: format!("motif:{}", i),
                motif_signature: motif.subgraph_signature.clone(),
                state_pattern,
                blocked_moves,
                strength,
                half_life_generations: half_life,
                created_at_generation: 0,
                last_activated: 0,
                activation_count: 0,
            }
        })
        .collect()
}

/// Parse a motif signature string into a StatePattern.
///
/// Recognizes keywords in the signature to build structural matchers:
/// - `"lattice"` → HasObjectKind(Lattice)
/// - `"bond"` → HasObjectKind(Bond)
/// - `"worldline"` → HasObjectKind(Worldline)
/// - `"cluster"` → HasObjectKind(Cluster)
/// - `"permutation"` → HasObjectKind(Permutation)
/// - `"sign"` → HasGoal(ComputeSign)
/// - `"parity"` → HasGoal(VerifyParity)
/// - `"decomposition"` → HasGoal(FindDecomposition)
///
/// Multiple matches are combined with And.
fn parse_motif_signature(sig: &str) -> StatePattern {
    let sig_lower = sig.to_lowercase();
    let mut patterns = Vec::new();

    let kind_keywords = [
        ("lattice", MathObjectKind::Lattice),
        ("bond", MathObjectKind::Bond),
        ("worldline", MathObjectKind::Worldline),
        ("cluster", MathObjectKind::Cluster),
        ("permutation", MathObjectKind::Permutation),
    ];
    for (keyword, kind) in &kind_keywords {
        if sig_lower.contains(keyword) {
            patterns.push(StatePattern::HasObjectKind(kind.clone()));
        }
    }

    let goal_keywords = [
        ("sign", Goal::ComputeSign),
        ("parity", Goal::VerifyParity),
        ("decomposition", Goal::FindDecomposition),
        ("cancellation", Goal::CheckCancellation),
        ("bound", Goal::EstablishBound),
    ];
    for (keyword, goal) in &goal_keywords {
        if sig_lower.contains(keyword) {
            patterns.push(StatePattern::HasGoal(goal.clone()));
        }
    }

    match patterns.len() {
        0 => StatePattern::Any,
        1 => patterns.remove(0),
        _ => StatePattern::And(patterns),
    }
}

/// Infer blocked moves from a motif signature.
///
/// The motif signature hints at which reasoning moves led to failure.
fn infer_blocked_moves(sig: &str) -> Vec<MovePattern> {
    let sig_lower = sig.to_lowercase();
    let mut moves = Vec::new();

    if sig_lower.contains("merge") {
        moves.push(MovePattern::BlockMerge);
    }
    // Block LLM proposals containing signature keywords as a fallback
    if !sig_lower.is_empty() {
        moves.push(MovePattern::BlockLlmKeyword(sig_lower));
    }

    moves
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::proof_state::{MathObject, ProofState};
    use std::collections::BTreeMap;

    fn make_state(kinds: &[MathObjectKind], goals: &[Goal]) -> ProofState {
        ProofState {
            objects: kinds.iter().map(|k| MathObject::new(k.clone())).collect(),
            goals: goals.to_vec(),
            metadata: BTreeMap::new(),
        }
    }

    // -- StatePattern --------------------------------------------------------

    #[test]
    fn test_state_pattern_has_object_kind() {
        let state = make_state(&[MathObjectKind::Lattice], &[]);
        let pat = StatePattern::HasObjectKind(MathObjectKind::Lattice);
        assert!(pat.matches(&state, 0.0));

        let pat2 = StatePattern::HasObjectKind(MathObjectKind::Bond);
        assert!(!pat2.matches(&state, 0.0));
    }

    #[test]
    fn test_state_pattern_has_goal() {
        let state = make_state(&[], &[Goal::ComputeSign]);
        let pat = StatePattern::HasGoal(Goal::ComputeSign);
        assert!(pat.matches(&state, 0.0));

        let pat2 = StatePattern::HasGoal(Goal::VerifyParity);
        assert!(!pat2.matches(&state, 0.0));
    }

    #[test]
    fn test_state_pattern_l1_above() {
        let state = make_state(&[], &[]);
        assert!(StatePattern::L1Above(0.5).matches(&state, 0.6));
        assert!(!StatePattern::L1Above(0.5).matches(&state, 0.4));
    }

    #[test]
    fn test_state_pattern_and() {
        let state = make_state(&[MathObjectKind::Lattice], &[Goal::ComputeSign]);
        let pat = StatePattern::And(vec![
            StatePattern::HasObjectKind(MathObjectKind::Lattice),
            StatePattern::HasGoal(Goal::ComputeSign),
        ]);
        assert!(pat.matches(&state, 0.0));

        let pat2 = StatePattern::And(vec![
            StatePattern::HasObjectKind(MathObjectKind::Bond),
            StatePattern::HasGoal(Goal::ComputeSign),
        ]);
        assert!(!pat2.matches(&state, 0.0));
    }

    #[test]
    fn test_state_pattern_or() {
        let state = make_state(&[MathObjectKind::Lattice], &[]);
        let pat = StatePattern::Or(vec![
            StatePattern::HasObjectKind(MathObjectKind::Bond),
            StatePattern::HasObjectKind(MathObjectKind::Lattice),
        ]);
        assert!(pat.matches(&state, 0.0));
    }

    #[test]
    fn test_state_pattern_any() {
        let state = make_state(&[], &[]);
        assert!(StatePattern::Any.matches(&state, 0.0));
    }

    // -- MovePattern ---------------------------------------------------------

    #[test]
    fn test_move_pattern_block_lambda() {
        let pat = MovePattern::BlockLambda(42);
        assert!(pat.matches_key("lambda:42"));
        assert!(!pat.matches_key("lambda:99"));
    }

    #[test]
    fn test_move_pattern_block_decompose() {
        let pat = MovePattern::BlockDecompose(MathObjectKind::Cluster);
        assert!(pat.matches_key("decompose:cluster"));
        assert!(!pat.matches_key("decompose:lattice"));
    }

    #[test]
    fn test_move_pattern_block_merge() {
        let pat = MovePattern::BlockMerge;
        assert!(pat.matches_key("merge:a+b"));
        assert!(!pat.matches_key("lambda:1"));
    }

    #[test]
    fn test_move_pattern_block_llm_keyword() {
        let pat = MovePattern::BlockLlmKeyword("forbidden".into());
        assert!(pat.matches_key("llm:this is forbidden text"));
        assert!(!pat.matches_key("llm:this is clean text"));
        assert!(!pat.matches_key("lambda:1"));
    }

    #[test]
    fn test_move_pattern_block_all() {
        let pat = MovePattern::BlockAll;
        assert!(pat.matches_key("anything"));
    }

    // -- ObstructionRule decay -----------------------------------------------

    #[test]
    fn test_rule_effective_strength_no_decay() {
        let rule = ObstructionRule {
            id: "test".into(),
            motif_signature: "test".into(),
            state_pattern: StatePattern::Any,
            blocked_moves: vec![],
            strength: 1.0,
            half_life_generations: 100,
            created_at_generation: 0,
            last_activated: 0,
            activation_count: 0,
        };
        // At generation 0, no decay
        assert!((rule.effective_strength(0) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_rule_effective_strength_at_half_life() {
        let rule = ObstructionRule {
            id: "test".into(),
            motif_signature: "test".into(),
            state_pattern: StatePattern::Any,
            blocked_moves: vec![],
            strength: 1.0,
            half_life_generations: 100,
            created_at_generation: 0,
            last_activated: 0,
            activation_count: 0,
        };
        // After one half-life, strength should be ~0.5
        let s = rule.effective_strength(100);
        assert!((s - 0.5).abs() < 0.01, "expected ~0.5, got {}", s);
    }

    #[test]
    fn test_rule_expiry() {
        let rule = ObstructionRule {
            id: "test".into(),
            motif_signature: "test".into(),
            state_pattern: StatePattern::Any,
            blocked_moves: vec![],
            strength: 1.0,
            half_life_generations: 10,
            created_at_generation: 0,
            last_activated: 0,
            activation_count: 0,
        };
        // After many half-lives, rule should expire
        assert!(rule.is_expired(1000));
        assert!(!rule.is_expired(0));
    }

    // -- ObstructionMap ------------------------------------------------------

    #[test]
    fn test_map_is_blocked() {
        let mut map = ObstructionMap::new();
        map.add_rule(ObstructionRule {
            id: "r1".into(),
            motif_signature: "test".into(),
            state_pattern: StatePattern::HasObjectKind(MathObjectKind::Lattice),
            blocked_moves: vec![MovePattern::BlockMerge],
            strength: 1.0,
            half_life_generations: 100,
            created_at_generation: 0,
            last_activated: 0,
            activation_count: 0,
        });

        let state = make_state(&[MathObjectKind::Lattice], &[]);
        assert!(map.is_blocked(&state, 0.0, "merge:a+b"));
        assert!(!map.is_blocked(&state, 0.0, "lambda:1"));

        // Different state — rule doesn't match
        let state2 = make_state(&[MathObjectKind::Bond], &[]);
        assert!(!map.is_blocked(&state2, 0.0, "merge:a+b"));
    }

    #[test]
    fn test_map_blocked_move_keys() {
        let mut map = ObstructionMap::new();
        map.add_rule(ObstructionRule {
            id: "r1".into(),
            motif_signature: "test".into(),
            state_pattern: StatePattern::Any,
            blocked_moves: vec![MovePattern::BlockLambda(10), MovePattern::BlockMerge],
            strength: 1.0,
            half_life_generations: 100,
            created_at_generation: 0,
            last_activated: 0,
            activation_count: 0,
        });

        let state = make_state(&[], &[]);
        let keys = map.blocked_move_keys(&state, 0.0);
        assert!(keys.contains("lambda:10"));
        assert!(keys.contains("merge:*"));
    }

    #[test]
    fn test_map_decay_removes_expired() {
        let mut map = ObstructionMap::new();
        map.add_rule(ObstructionRule {
            id: "short_lived".into(),
            motif_signature: "test".into(),
            state_pattern: StatePattern::Any,
            blocked_moves: vec![MovePattern::BlockAll],
            strength: 0.05, // Very weak — will expire quickly
            half_life_generations: 1,
            created_at_generation: 0,
            last_activated: 0,
            activation_count: 0,
        });
        assert_eq!(map.active_rule_count(), 1);

        // Decay many times
        for _ in 0..20 {
            map.decay();
        }
        assert_eq!(map.active_rule_count(), 0);
    }

    #[test]
    fn test_map_from_motifs() {
        let motifs = vec![ObstructionMotif {
            subgraph_signature: "lattice->sign".into(),
            frequency: 10,
            average_trace_length: 3.0,
            average_obstruction_magnitude: 0.8,
            motif_score: 24.0,
            primary_trap_detector: "test".into(),
        }];
        let map = ObstructionMap::from_motifs(&motifs);
        assert!(map.active_rule_count() >= 1);
    }

    #[test]
    fn test_map_merge_from_immune() {
        use std::collections::HashMap;

        let mut anti_morphisms = HashMap::new();
        let mut am = AntiMorphism::new(
            "am1".into(),
            "parent".into(),
            vec![],
            "test-attractor".into(),
            crate::omega_engine::omega_engine_immune::EscapeStrategy::ReframeDomain,
            0.0,
        );
        am.immune_strength = 0.5;
        am.forbid("nodal surface");
        anti_morphisms.insert("am1".into(), am);

        let mut map = ObstructionMap::new();
        map.merge_from_immune(&anti_morphisms);

        assert_eq!(map.active_rule_count(), 1);

        // The LLM keyword should be blocked
        let state = make_state(&[], &[]);
        assert!(map.is_blocked(&state, 0.0, "llm:use nodal surface approach"));
    }

    #[test]
    fn test_motifs_to_obstruction_rules() {
        let motifs = vec![ObstructionMotif {
            subgraph_signature: "cluster->merge->permutation".into(),
            frequency: 5,
            average_trace_length: 4.0,
            average_obstruction_magnitude: 0.6,
            motif_score: 12.0,
            primary_trap_detector: "test".into(),
        }];
        let rules = motifs_to_obstruction_rules(&motifs);
        assert_eq!(rules.len(), 1);
        assert!(rules[0].strength > 0.0);
        // Should have inferred merge blocking from signature
        assert!(rules[0]
            .blocked_moves
            .iter()
            .any(|m| matches!(m, MovePattern::BlockMerge)));
    }

    #[test]
    fn test_parse_motif_signature() {
        let pat = parse_motif_signature("lattice->sign->cluster");
        // Should be And(HasObjectKind(Lattice), HasGoal(ComputeSign), HasObjectKind(Cluster))
        match pat {
            StatePattern::And(patterns) => {
                assert!(patterns.len() >= 3);
            }
            _ => panic!("expected And pattern, got {:?}", pat),
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__obstruction_map.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__obstruction_map.rs bytes=20746 sha256=a970b0c6a70d2bc0b8805be49ababc79b5952c36fd08d6b10bfbb23a15805099

use std::collections::HashSet;

use aho_corasick::AhoCorasick;

use crate::omega_engine::omega_engine_immune::AntiMorphism;
use crate::omega_engine::omega_engine_motifs::ObstructionMotif;
use crate::omega_engine::proof_state::{Goal, MathObjectKind, ProofState};

#[derive(Clone, Debug)]
pub enum StatePattern {
    HasObjectKind(MathObjectKind),
    HasGoal(Goal),
    L1Above(f64),
    And(Vec<StatePattern>),
    Or(Vec<StatePattern>),
    Any,
}

impl StatePattern {
    pub fn matches(&self, state: &ProofState, l1: f64) -> bool {
        match self {
            StatePattern::HasObjectKind(kind) => state.objects.iter().any(|o| o.kind == *kind),
            StatePattern::HasGoal(goal) => state.goals.contains(goal),
            StatePattern::L1Above(threshold) => l1 > *threshold,
            StatePattern::And(patterns) => patterns.iter().all(|p| p.matches(state, l1)),
            StatePattern::Or(patterns) => patterns.iter().any(|p| p.matches(state, l1)),
            StatePattern::Any => true,
        }
    }
}

#[derive(Clone, Debug)]
pub enum MovePattern {
    BlockLambda(u32),
    BlockDecompose(MathObjectKind),
    BlockMerge,
    BlockLlmKeyword(String),
    BlockAll,
}

impl MovePattern {
    pub fn matches_key(&self, move_key: &str) -> bool {
        match self {
            MovePattern::BlockLambda(id) => move_key == format!("lambda:{}", id),
            MovePattern::BlockDecompose(kind) => move_key == format!("decompose:{}", kind.as_str()),
            MovePattern::BlockMerge => move_key.starts_with("merge:"),
            MovePattern::BlockLlmKeyword(keyword) => {
                if let Some(hint) = move_key.strip_prefix("llm:") {
                    hint.contains(keyword.as_str())
                } else {
                    false
                }
            }
            MovePattern::BlockAll => true,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ObstructionRule {
    pub id: String,
    pub motif_signature: String,
    pub state_pattern: StatePattern,
    pub blocked_moves: Vec<MovePattern>,
    pub strength: f64,
    pub half_life_generations: u32,
    pub created_at_generation: u64,
    pub last_activated: u64,
    pub activation_count: u64,
}

impl ObstructionRule {
    pub fn effective_strength(&self, current_generation: u64) -> f64 {
        if self.half_life_generations == 0 {
            return self.strength;
        }
        let elapsed = current_generation.saturating_sub(self.last_activated) as f64;
        let half_life = self.half_life_generations as f64;
        self.strength * (-(elapsed / half_life) * std::f64::consts::LN_2).exp()
    }

    pub fn is_expired(&self, current_generation: u64) -> bool {
        self.effective_strength(current_generation) < 0.01
    }
}

pub struct ObstructionMap {
    rules: Vec<ObstructionRule>,
    text_automaton: Option<AhoCorasick>,
    keyword_index: Vec<String>,
    current_generation: u64,
}

impl ObstructionMap {
    pub fn new() -> Self {
        Self {
            rules: Vec::new(),
            text_automaton: None,
            keyword_index: Vec::new(),
            current_generation: 0,
        }
    }

    pub fn from_motifs(motifs: &[ObstructionMotif]) -> Self {
        let rules = motifs_to_obstruction_rules(motifs);
        let mut map = Self::new();
        for rule in rules {
            map.add_rule(rule);
        }
        map
    }

    pub fn is_blocked(&self, state: &ProofState, l1: f64, move_key: &str) -> bool {
        for rule in &self.rules {
            if rule.is_expired(self.current_generation) {
                continue;
            }
            if rule.state_pattern.matches(state, l1) {
                for pattern in &rule.blocked_moves {
                    if pattern.matches_key(move_key) {
                        return true;
                    }
                }
            }
        }
        if let Some(ref automaton) = self.text_automaton {
            if move_key.starts_with("llm:") && automaton.is_match(&move_key[4..]) {
                return true;
            }
        }
        false
    }

    pub fn blocked_move_keys(&self, state: &ProofState, l1: f64) -> HashSet<String> {
        let mut blocked = HashSet::new();
        for rule in &self.rules {
            if rule.is_expired(self.current_generation) {
                continue;
            }
            if rule.state_pattern.matches(state, l1) {
                for pattern in &rule.blocked_moves {
                    match pattern {
                        MovePattern::BlockLambda(id) => {
                            blocked.insert(format!("lambda:{}", id));
                        }
                        MovePattern::BlockDecompose(kind) => {
                            blocked.insert(format!("decompose:{}", kind.as_str()));
                        }
                        MovePattern::BlockMerge => {
                            blocked.insert("merge:*".to_string());
                        }
                        MovePattern::BlockLlmKeyword(kw) => {
                            blocked.insert(format!("llm_keyword:{}", kw));
                        }
                        MovePattern::BlockAll => {
                            blocked.insert("*".to_string());
                        }
                    }
                }
            }
        }
        blocked
    }

    pub fn decay(&mut self) {
        self.current_generation += 1;
        self.rules
            .retain(|rule| !rule.is_expired(self.current_generation));
        self.rebuild_text_automaton();
    }

    pub fn add_rule(&mut self, rule: ObstructionRule) {
        self.rules.push(rule);
        self.rebuild_text_automaton();
    }

    pub fn merge_from_immune(
        &mut self,
        anti_morphisms: &std::collections::HashMap<String, AntiMorphism>,
    ) {
        for (id, am) in anti_morphisms {
            if am.immune_strength < 0.1 {
                continue;
            }
            let mut blocked_moves = Vec::new();
            for pattern in &am.forbidden_patterns {
                blocked_moves.push(MovePattern::BlockLlmKeyword(pattern.clone()));
            }
            if blocked_moves.is_empty() {
                continue;
            }
            let rule = ObstructionRule {
                id: format!("immune:{}", id),
                motif_signature: am.attractor_label.clone(),
                state_pattern: StatePattern::Any,
                blocked_moves,
                strength: am.immune_strength,
                half_life_generations: 100,
                created_at_generation: self.current_generation,
                last_activated: self.current_generation,
                activation_count: am.activation_count,
            };
            if let Some(pos) = self.rules.iter().position(|r| r.id == rule.id) {
                self.rules[pos] = rule;
            } else {
                self.rules.push(rule);
            }
        }
        self.rebuild_text_automaton();
    }

    pub fn active_rule_count(&self) -> usize {
        self.rules
            .iter()
            .filter(|r| !r.is_expired(self.current_generation))
            .count()
    }

    pub fn set_generation(&mut self, gen: u64) {
        self.current_generation = gen;
    }

    pub fn generation(&self) -> u64 {
        self.current_generation
    }

    fn rebuild_text_automaton(&mut self) {
        let mut keywords = Vec::new();
        for rule in &self.rules {
            if rule.is_expired(self.current_generation) {
                continue;
            }
            for pattern in &rule.blocked_moves {
                if let MovePattern::BlockLlmKeyword(kw) = pattern {
                    keywords.push(kw.clone());
                }
            }
        }
        if keywords.is_empty() {
            self.text_automaton = None;
            self.keyword_index = Vec::new();
        } else {
            self.text_automaton = AhoCorasick::new(&keywords).ok();
            self.keyword_index = keywords;
        }
    }
}

impl Default for ObstructionMap {
    fn default() -> Self {
        Self::new()
    }
}

pub fn motifs_to_obstruction_rules(motifs: &[ObstructionMotif]) -> Vec<ObstructionRule> {
    motifs
        .iter()
        .enumerate()
        .map(|(i, motif)| {
            let state_pattern = parse_motif_signature(&motif.subgraph_signature);
            let blocked_moves = infer_blocked_moves(&motif.subgraph_signature);
            let freq = motif.frequency.max(1) as f64;
            let severity = motif.average_obstruction_magnitude;
            let strength = freq.ln_1p() * severity;
            let half_life = 50 + (freq.ln_1p() * 20.0) as u32;

            ObstructionRule {
                id: format!("motif:{}", i),
                motif_signature: motif.subgraph_signature.clone(),
                state_pattern,
                blocked_moves,
                strength,
                half_life_generations: half_life,
                created_at_generation: 0,
                last_activated: 0,
                activation_count: 0,
            }
        })
        .collect()
}

fn parse_motif_signature(sig: &str) -> StatePattern {
    let sig_lower = sig.to_lowercase();
    let mut patterns = Vec::new();

    let kind_keywords = [
        ("lattice", MathObjectKind::Lattice),
        ("bond", MathObjectKind::Bond),
        ("worldline", MathObjectKind::Worldline),
        ("cluster", MathObjectKind::Cluster),
        ("permutation", MathObjectKind::Permutation),
    ];
    for (keyword, kind) in &kind_keywords {
        if sig_lower.contains(keyword) {
            patterns.push(StatePattern::HasObjectKind(kind.clone()));
        }
    }

    let goal_keywords = [
        ("sign", Goal::ComputeSign),
        ("parity", Goal::VerifyParity),
        ("decomposition", Goal::FindDecomposition),
        ("cancellation", Goal::CheckCancellation),
        ("bound", Goal::EstablishBound),
    ];
    for (keyword, goal) in &goal_keywords {
        if sig_lower.contains(keyword) {
            patterns.push(StatePattern::HasGoal(goal.clone()));
        }
    }

    match patterns.len() {
        0 => StatePattern::Any,
        1 => patterns.remove(0),
        _ => StatePattern::And(patterns),
    }
}

fn infer_blocked_moves(sig: &str) -> Vec<MovePattern> {
    let sig_lower = sig.to_lowercase();
    let mut moves = Vec::new();

    if sig_lower.contains("merge") {
        moves.push(MovePattern::BlockMerge);
    }
    if !sig_lower.is_empty() {
        moves.push(MovePattern::BlockLlmKeyword(sig_lower));
    }

    moves
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::proof_state::{MathObject, ProofState};
    use std::collections::BTreeMap;

    fn make_state(kinds: &[MathObjectKind], goals: &[Goal]) -> ProofState {
        ProofState {
            objects: kinds.iter().map(|k| MathObject::new(k.clone())).collect(),
            goals: goals.to_vec(),
            metadata: BTreeMap::new(),
        }
    }

    #[test]
    fn test_state_pattern_has_object_kind() {
        let state = make_state(&[MathObjectKind::Lattice], &[]);
        let pat = StatePattern::HasObjectKind(MathObjectKind::Lattice);
        assert!(pat.matches(&state, 0.0));

        let pat2 = StatePattern::HasObjectKind(MathObjectKind::Bond);
        assert!(!pat2.matches(&state, 0.0));
    }

    #[test]
    fn test_state_pattern_has_goal() {
        let state = make_state(&[], &[Goal::ComputeSign]);
        let pat = StatePattern::HasGoal(Goal::ComputeSign);
        assert!(pat.matches(&state, 0.0));

        let pat2 = StatePattern::HasGoal(Goal::VerifyParity);
        assert!(!pat2.matches(&state, 0.0));
    }

    #[test]
    fn test_state_pattern_l1_above() {
        let state = make_state(&[], &[]);
        assert!(StatePattern::L1Above(0.5).matches(&state, 0.6));
        assert!(!StatePattern::L1Above(0.5).matches(&state, 0.4));
    }

    #[test]
    fn test_state_pattern_and() {
        let state = make_state(&[MathObjectKind::Lattice], &[Goal::ComputeSign]);
        let pat = StatePattern::And(vec![
            StatePattern::HasObjectKind(MathObjectKind::Lattice),
            StatePattern::HasGoal(Goal::ComputeSign),
        ]);
        assert!(pat.matches(&state, 0.0));

        let pat2 = StatePattern::And(vec![
            StatePattern::HasObjectKind(MathObjectKind::Bond),
            StatePattern::HasGoal(Goal::ComputeSign),
        ]);
        assert!(!pat2.matches(&state, 0.0));
    }

    #[test]
    fn test_state_pattern_or() {
        let state = make_state(&[MathObjectKind::Lattice], &[]);
        let pat = StatePattern::Or(vec![
            StatePattern::HasObjectKind(MathObjectKind::Bond),
            StatePattern::HasObjectKind(MathObjectKind::Lattice),
        ]);
        assert!(pat.matches(&state, 0.0));
    }

    #[test]
    fn test_state_pattern_any() {
        let state = make_state(&[], &[]);
        assert!(StatePattern::Any.matches(&state, 0.0));
    }

    #[test]
    fn test_move_pattern_block_lambda() {
        let pat = MovePattern::BlockLambda(42);
        assert!(pat.matches_key("lambda:42"));
        assert!(!pat.matches_key("lambda:99"));
    }

    #[test]
    fn test_move_pattern_block_decompose() {
        let pat = MovePattern::BlockDecompose(MathObjectKind::Cluster);
        assert!(pat.matches_key("decompose:cluster"));
        assert!(!pat.matches_key("decompose:lattice"));
    }

    #[test]
    fn test_move_pattern_block_merge() {
        let pat = MovePattern::BlockMerge;
        assert!(pat.matches_key("merge:a+b"));
        assert!(!pat.matches_key("lambda:1"));
    }

    #[test]
    fn test_move_pattern_block_llm_keyword() {
        let pat = MovePattern::BlockLlmKeyword("forbidden".into());
        assert!(pat.matches_key("llm:this is forbidden text"));
        assert!(!pat.matches_key("llm:this is clean text"));
        assert!(!pat.matches_key("lambda:1"));
    }

    #[test]
    fn test_move_pattern_block_all() {
        let pat = MovePattern::BlockAll;
        assert!(pat.matches_key("anything"));
    }

    #[test]
    fn test_rule_effective_strength_no_decay() {
        let rule = ObstructionRule {
            id: "test".into(),
            motif_signature: "test".into(),
            state_pattern: StatePattern::Any,
            blocked_moves: vec![],
            strength: 1.0,
            half_life_generations: 100,
            created_at_generation: 0,
            last_activated: 0,
            activation_count: 0,
        };
        assert!((rule.effective_strength(0) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_rule_effective_strength_at_half_life() {
        let rule = ObstructionRule {
            id: "test".into(),
            motif_signature: "test".into(),
            state_pattern: StatePattern::Any,
            blocked_moves: vec![],
            strength: 1.0,
            half_life_generations: 100,
            created_at_generation: 0,
            last_activated: 0,
            activation_count: 0,
        };
        let s = rule.effective_strength(100);
        assert!((s - 0.5).abs() < 0.01, "expected ~0.5, got {}", s);
    }

    #[test]
    fn test_rule_expiry() {
        let rule = ObstructionRule {
            id: "test".into(),
            motif_signature: "test".into(),
            state_pattern: StatePattern::Any,
            blocked_moves: vec![],
            strength: 1.0,
            half_life_generations: 10,
            created_at_generation: 0,
            last_activated: 0,
            activation_count: 0,
        };
        assert!(rule.is_expired(1000));
        assert!(!rule.is_expired(0));
    }

    #[test]
    fn test_map_is_blocked() {
        let mut map = ObstructionMap::new();
        map.add_rule(ObstructionRule {
            id: "r1".into(),
            motif_signature: "test".into(),
            state_pattern: StatePattern::HasObjectKind(MathObjectKind::Lattice),
            blocked_moves: vec![MovePattern::BlockMerge],
            strength: 1.0,
            half_life_generations: 100,
            created_at_generation: 0,
            last_activated: 0,
            activation_count: 0,
        });

        let state = make_state(&[MathObjectKind::Lattice], &[]);
        assert!(map.is_blocked(&state, 0.0, "merge:a+b"));
        assert!(!map.is_blocked(&state, 0.0, "lambda:1"));

        let state2 = make_state(&[MathObjectKind::Bond], &[]);
        assert!(!map.is_blocked(&state2, 0.0, "merge:a+b"));
    }

    #[test]
    fn test_map_blocked_move_keys() {
        let mut map = ObstructionMap::new();
        map.add_rule(ObstructionRule {
            id: "r1".into(),
            motif_signature: "test".into(),
            state_pattern: StatePattern::Any,
            blocked_moves: vec![MovePattern::BlockLambda(10), MovePattern::BlockMerge],
            strength: 1.0,
            half_life_generations: 100,
            created_at_generation: 0,
            last_activated: 0,
            activation_count: 0,
        });

        let state = make_state(&[], &[]);
        let keys = map.blocked_move_keys(&state, 0.0);
        assert!(keys.contains("lambda:10"));
        assert!(keys.contains("merge:*"));
    }

    #[test]
    fn test_map_decay_removes_expired() {
        let mut map = ObstructionMap::new();
        map.add_rule(ObstructionRule {
            id: "short_lived".into(),
            motif_signature: "test".into(),
            state_pattern: StatePattern::Any,
            blocked_moves: vec![MovePattern::BlockAll],
            strength: 0.05, // Very weak — will expire quickly
            half_life_generations: 1,
            created_at_generation: 0,
            last_activated: 0,
            activation_count: 0,
        });
        assert_eq!(map.active_rule_count(), 1);

        for _ in 0..20 {
            map.decay();
        }
        assert_eq!(map.active_rule_count(), 0);
    }

    #[test]
    fn test_map_from_motifs() {
        let motifs = vec![ObstructionMotif {
            subgraph_signature: "lattice->sign".into(),
            frequency: 10,
            average_trace_length: 3.0,
            average_obstruction_magnitude: 0.8,
            motif_score: 24.0,
            primary_trap_detector: "test".into(),
        }];
        let map = ObstructionMap::from_motifs(&motifs);
        assert!(map.active_rule_count() >= 1);
    }

    #[test]
    fn test_map_merge_from_immune() {
        use std::collections::HashMap;

        let mut anti_morphisms = HashMap::new();
        let mut am = AntiMorphism::new(
            "am1".into(),
            "parent".into(),
            vec![],
            "test-attractor".into(),
            crate::omega_engine::omega_engine_immune::EscapeStrategy::ReframeDomain,
            0.0,
        );
        am.immune_strength = 0.5;
        am.forbid("nodal surface");
        anti_morphisms.insert("am1".into(), am);

        let mut map = ObstructionMap::new();
        map.merge_from_immune(&anti_morphisms);

        assert_eq!(map.active_rule_count(), 1);

        let state = make_state(&[], &[]);
        assert!(map.is_blocked(&state, 0.0, "llm:use nodal surface approach"));
    }

    #[test]
    fn test_motifs_to_obstruction_rules() {
        let motifs = vec![ObstructionMotif {
            subgraph_signature: "cluster->merge->permutation".into(),
            frequency: 5,
            average_trace_length: 4.0,
            average_obstruction_magnitude: 0.6,
            motif_score: 12.0,
            primary_trap_detector: "test".into(),
        }];
        let rules = motifs_to_obstruction_rules(&motifs);
        assert_eq!(rules.len(), 1);
        assert!(rules[0].strength > 0.0);
        assert!(rules[0]
            .blocked_moves
            .iter()
            .any(|m| matches!(m, MovePattern::BlockMerge)));
    }

    #[test]
    fn test_parse_motif_signature() {
        let pat = parse_motif_signature("lattice->sign->cluster");
        match pat {
            StatePattern::And(patterns) => {
                assert!(patterns.len() >= 3);
            }
            _ => panic!("expected And pattern, got {:?}", pat),
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__obstruction_map.rs
