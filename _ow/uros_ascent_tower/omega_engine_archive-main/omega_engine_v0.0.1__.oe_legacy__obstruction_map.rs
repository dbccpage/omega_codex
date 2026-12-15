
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
