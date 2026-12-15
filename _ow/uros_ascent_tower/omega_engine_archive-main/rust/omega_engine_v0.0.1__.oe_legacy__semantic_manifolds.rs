

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PartOfSpeech {
    Noun,
    Verb,
    Adjective,
    Adverb,
    Determiner,
    Preposition,
    Conjunction,
    Pronoun,
    Interjection,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhraseLabel {
    S,
    NP,
    VP,
    PP,
    AdjP,
    AdvP,
    CP,
}

#[derive(Debug, Clone, PartialEq)]
pub enum SyntaxNode {
    Terminal { word: String, pos: PartOfSpeech },
    NonTerminal {
        label: PhraseLabel,
        children: Vec<SyntaxNode>,
    },
}

impl SyntaxNode {
    pub fn depth(&self) -> usize {
        match self {
            SyntaxNode::Terminal { .. } => 1,
            SyntaxNode::NonTerminal { children, .. } => {
                1 + children.iter().map(|c| c.depth()).max().unwrap_or(0)
            }
        }
    }

    pub fn terminal_count(&self) -> usize {
        match self {
            SyntaxNode::Terminal { .. } => 1,
            SyntaxNode::NonTerminal { children, .. } => {
                children.iter().map(|c| c.terminal_count()).sum()
            }
        }
    }

    pub fn yield_string(&self) -> String {
        let mut words = Vec::new();
        self.collect_terminals(&mut words);
        words.join(" ")
    }

    fn collect_terminals(&self, acc: &mut Vec<String>) {
        match self {
            SyntaxNode::Terminal { word, .. } => acc.push(word.clone()),
            SyntaxNode::NonTerminal { children, .. } => {
                for child in children {
                    child.collect_terminals(acc);
                }
            }
        }
    }

    pub fn is_well_formed(&self) -> bool {
        match self {
            SyntaxNode::Terminal { .. } => true,
            SyntaxNode::NonTerminal { label, children } => {
                if !children.iter().all(|c| c.is_well_formed()) {
                    return false;
                }

                match label {
                    PhraseLabel::S => {
                        children.iter().any(|c| {
                            matches!(
                                c,
                                SyntaxNode::NonTerminal {
                                    label: PhraseLabel::VP,
                                    ..
                                }
                            )
                        })
                    }
                    PhraseLabel::NP => {
                        self.contains_pos(&[PartOfSpeech::Noun, PartOfSpeech::Pronoun])
                    }
                    PhraseLabel::VP => {
                        self.contains_pos(&[PartOfSpeech::Verb])
                    }
                    _ => true,
                }
            }
        }
    }

    fn contains_pos(&self, target: &[PartOfSpeech]) -> bool {
        match self {
            SyntaxNode::Terminal { pos, .. } => target.contains(pos),
            SyntaxNode::NonTerminal { children, .. } => {
                children.iter().any(|c| c.contains_pos(target))
            }
        }
    }

    pub fn node_count(&self) -> usize {
        match self {
            SyntaxNode::Terminal { .. } => 1,
            SyntaxNode::NonTerminal { children, .. } => {
                1 + children.iter().map(|c| c.node_count()).sum::<usize>()
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SemanticRole {
    Agent,
    Patient,
    Theme,
    Location,
    Instrument,
    Temporal,
    None,
}

#[derive(Debug, Clone, PartialEq)]
pub struct SemanticFiber {
    pub referent: Option<String>,
    pub predicate: Option<String>,
    pub role: SemanticRole,
    pub grounding: f64,
    pub features: Vec<f64>,
}

impl SemanticFiber {
    pub fn new() -> Self {
        Self {
            referent: None,
            predicate: None,
            role: SemanticRole::None,
            grounding: 0.0,
            features: Vec::new(),
        }
    }

    pub fn grounded(referent: &str, grounding: f64) -> Self {
        Self {
            referent: Some(referent.to_string()),
            predicate: None,
            role: SemanticRole::Theme,
            grounding,
            features: Vec::new(),
        }
    }

    pub fn predicate(pred: &str, grounding: f64) -> Self {
        Self {
            referent: None,
            predicate: Some(pred.to_string()),
            role: SemanticRole::None,
            grounding,
            features: Vec::new(),
        }
    }
}

impl Default for SemanticFiber {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TearType {
    UngroundedEntity,
    PredicateViolation,
    RoleConflict,
    FeatureMismatch,
    VacuousTruth,
}

#[derive(Debug, Clone)]
pub struct SectionTear {
    pub node_index: usize,
    pub severity: f64,
    pub tear_type: TearType,
    pub description: String,
}

pub struct SemanticBundle {
    pub base: SyntaxNode,
    pub fibers: Vec<SemanticFiber>,
    pub section_consistency: f64,
}

impl SemanticBundle {
    pub fn new(base: SyntaxNode, fibers: Vec<SemanticFiber>) -> Result<Self, &'static str> {
        let node_count = base.node_count();
        if fibers.len() != node_count {
            return Err("Fiber count must match node count");
        }
        let mut bundle = Self {
            base,
            fibers,
            section_consistency: 0.0,
        };
        bundle.section_consistency = bundle.compute_section_consistency();
        Ok(bundle)
    }

    pub fn compute_section_consistency(&self) -> f64 {
        if self.fibers.is_empty() {
            return 0.0;
        }
        let total: f64 = self.fibers.iter().map(|f| f.grounding).sum();
        total / self.fibers.len() as f64
    }

    pub fn section_tears(&self) -> Vec<SectionTear> {
        detect_tears(self, 0.3, 0.5)
    }

    pub fn is_hallucination_free(&self, threshold: f64) -> bool {
        let tears = self.section_tears();
        !tears.iter().any(|t| t.severity > threshold)
    }
}

pub fn detect_tears(
    bundle: &SemanticBundle,
    grounding_threshold: f64,
    similarity_threshold: f64,
) -> Vec<SectionTear> {
    let mut tears = Vec::new();
    let node_count = bundle.fibers.len();

    let parent_map = build_parent_map(&bundle.base);

    for (idx, fiber) in bundle.fibers.iter().enumerate() {
        if fiber.referent.is_some() && fiber.grounding < grounding_threshold {
            tears.push(SectionTear {
                node_index: idx,
                severity: 1.0 - fiber.grounding,
                tear_type: TearType::UngroundedEntity,
                description: format!(
                    "Ungrounded entity '{}' at node {}",
                    fiber.referent.as_ref().unwrap(),
                    idx
                ),
            });
        }

        if fiber.predicate.is_some() && fiber.grounding < grounding_threshold {
            tears.push(SectionTear {
                node_index: idx,
                severity: 1.0 - fiber.grounding,
                tear_type: TearType::PredicateViolation,
                description: format!(
                    "Predicate violation '{}' at node {}",
                    fiber.predicate.as_ref().unwrap(),
                    idx
                ),
            });
        }

        if fiber.referent.is_none()
            && fiber.predicate.is_none()
            && fiber.grounding < 0.01
            && fiber.role == SemanticRole::None
        {
            tears.push(SectionTear {
                node_index: idx,
                severity: 0.5,
                tear_type: TearType::VacuousTruth,
                description: format!("Vacuous truth at node {}", idx),
            });
        }

        if let Some(&parent_idx) = parent_map.get(&idx) {
            if parent_idx < node_count {
                let parent_fiber = &bundle.fibers[parent_idx];
                if !fiber.features.is_empty() && !parent_fiber.features.is_empty() {
                    let similarity = cosine_similarity(&fiber.features, &parent_fiber.features);
                    if similarity < similarity_threshold {
                        tears.push(SectionTear {
                            node_index: idx,
                            severity: 1.0 - similarity.max(0.0),
                            tear_type: TearType::FeatureMismatch,
                            description: format!(
                                "Feature mismatch between node {} and parent {} (similarity: {:.3})",
                                idx, parent_idx, similarity
                            ),
                        });
                    }
                }
            }
        }
    }

    tears
}

fn build_parent_map(root: &SyntaxNode) -> std::collections::HashMap<usize, usize> {
    use std::collections::HashMap;
    let mut map = HashMap::new();
    let mut stack: Vec<(usize, &SyntaxNode)> = vec![(0, root)];
    let mut current_idx = 0;

    while let Some((parent_idx, node)) = stack.pop() {
        let my_idx = current_idx;
        current_idx += 1;

        if my_idx != 0 {
            map.insert(my_idx, parent_idx);
        }

        if let SyntaxNode::NonTerminal { children, .. } = node {
            for child in children.iter().rev() {
                stack.push((my_idx, child));
            }
        }
    }

    map
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ChomskyLevel {
    Type3Regular,
    Type2ContextFree,
    Type1ContextSensitive,
    Type0Unrestricted,
}

#[derive(Debug, Clone)]
pub struct GrammarRule {
    pub lhs: Vec<String>,
    pub rhs: Vec<String>,
    pub is_terminal: Vec<bool>,
}

pub struct Grammar {
    pub rules: Vec<GrammarRule>,
    pub start_symbol: String,
    pub terminals: Vec<String>,
    pub non_terminals: Vec<String>,
}

impl Grammar {
    pub fn is_non_terminal(&self, s: &str) -> bool {
        self.non_terminals.contains(&s.to_string())
    }

    pub fn is_terminal(&self, s: &str) -> bool {
        self.terminals.contains(&s.to_string())
    }
}

pub fn classify_grammar(grammar: &Grammar) -> ChomskyLevel {
    let mut is_regular = true;
    let mut is_context_free = true;
    let mut is_context_sensitive = true;

    for rule in &grammar.rules {
        let single_nt_lhs = rule.lhs.len() == 1 && grammar.is_non_terminal(&rule.lhs[0]);

        if !single_nt_lhs {
            is_regular = false;
            is_context_free = false;
        }

        if rule.lhs.len() > rule.rhs.len() {
            is_context_sensitive = false;
        }

        if single_nt_lhs {
            let rhs_is_regular = match rule.rhs.len() {
                0 => true, // epsilon production
                1 => grammar.is_terminal(&rule.rhs[0]),
                2 => grammar.is_terminal(&rule.rhs[0]) && grammar.is_non_terminal(&rule.rhs[1]),
                _ => false,
            };
            if !rhs_is_regular {
                is_regular = false;
            }
        }
    }

    if is_regular {
        ChomskyLevel::Type3Regular
    } else if is_context_free {
        ChomskyLevel::Type2ContextFree
    } else if is_context_sensitive {
        ChomskyLevel::Type1ContextSensitive
    } else {
        ChomskyLevel::Type0Unrestricted
    }
}

pub fn grammar_expressive_power(level: ChomskyLevel) -> &'static str {
    match level {
        ChomskyLevel::Type3Regular => {
            "Regular languages: finite patterns, no recursion. Recognized by finite automata."
        }
        ChomskyLevel::Type2ContextFree => {
            "Context-free languages: nested structures, recursion. Recognized by pushdown automata."
        }
        ChomskyLevel::Type1ContextSensitive => {
            "Context-sensitive languages: context-dependent rewriting. Recognized by linear bounded automata."
        }
        ChomskyLevel::Type0Unrestricted => {
            "Recursively enumerable languages: Turing-complete. Recognized by Turing machines."
        }
    }
}

pub fn can_generate(grammar: &Grammar, depth_limit: usize) -> Vec<String> {
    use std::collections::VecDeque;

    let mut results = Vec::new();
    let mut queue: VecDeque<(Vec<String>, usize)> = VecDeque::new();

    queue.push_back((vec![grammar.start_symbol.clone()], 0));

    let max_results = 50; // Limit output size

    while let Some((sentential_form, depth)) = queue.pop_front() {
        if results.len() >= max_results {
            break;
        }

        let all_terminal = sentential_form.iter().all(|s| grammar.is_terminal(s));

        if all_terminal {
            results.push(sentential_form.join(" "));
            continue;
        }

        if depth >= depth_limit {
            continue;
        }

        for (i, symbol) in sentential_form.iter().enumerate() {
            if grammar.is_non_terminal(symbol) {
                for rule in &grammar.rules {
                    if rule.lhs.len() == 1 && rule.lhs[0] == *symbol {
                        let mut new_form = sentential_form[..i].to_vec();
                        new_form.extend(rule.rhs.clone());
                        new_form.extend(sentential_form[i + 1..].to_vec());
                        queue.push_back((new_form, depth + 1));
                    }
                }
                break; // Only expand leftmost non-terminal
            }
        }
    }

    results
}

pub fn cosine_similarity(a: &[f64], b: &[f64]) -> f64 {
    if a.is_empty() || b.is_empty() {
        return 0.0;
    }

    let min_len = a.len().min(b.len());
    let dot: f64 = a
        .iter()
        .zip(b.iter())
        .take(min_len)
        .map(|(x, y)| x * y)
        .sum();
    let norm_a: f64 = a.iter().map(|x| x * x).sum::<f64>().sqrt();
    let norm_b: f64 = b.iter().map(|x| x * x).sum::<f64>().sqrt();

    if norm_a < f64::EPSILON || norm_b < f64::EPSILON {
        return 0.0;
    }

    dot / (norm_a * norm_b)
}

pub fn l1_semantic_distance(f1: &SemanticFiber, f2: &SemanticFiber) -> f64 {
    let len = f1.features.len().max(f2.features.len());
    let get = |f: &SemanticFiber, i: usize| f.features.get(i).copied().unwrap_or(0.0);

    (0..len).map(|i| (get(f1, i) - get(f2, i)).abs()).sum()
}

pub fn bundle_l1_tension(bundle: &SemanticBundle) -> f64 {
    let tears = bundle.section_tears();
    tears.iter().map(|t| t.severity).sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_terminal(word: &str, pos: PartOfSpeech) -> SyntaxNode {
        SyntaxNode::Terminal {
            word: word.to_string(),
            pos,
        }
    }

    fn make_np(children: Vec<SyntaxNode>) -> SyntaxNode {
        SyntaxNode::NonTerminal {
            label: PhraseLabel::NP,
            children,
        }
    }

    fn make_vp(children: Vec<SyntaxNode>) -> SyntaxNode {
        SyntaxNode::NonTerminal {
            label: PhraseLabel::VP,
            children,
        }
    }

    fn make_s(children: Vec<SyntaxNode>) -> SyntaxNode {
        SyntaxNode::NonTerminal {
            label: PhraseLabel::S,
            children,
        }
    }

    #[test]
    fn test_syntax_tree_depth() {
        let term = make_terminal("cat", PartOfSpeech::Noun);
        assert_eq!(term.depth(), 1);

        let np = make_np(vec![make_terminal("cat", PartOfSpeech::Noun)]);
        assert_eq!(np.depth(), 2);

        let s = make_s(vec![
            make_np(vec![make_terminal("the", PartOfSpeech::Determiner)]),
            make_vp(vec![make_terminal("runs", PartOfSpeech::Verb)]),
        ]);
        assert_eq!(s.depth(), 3);
    }

    #[test]
    fn test_terminal_count() {
        let s = make_s(vec![
            make_np(vec![
                make_terminal("the", PartOfSpeech::Determiner),
                make_terminal("cat", PartOfSpeech::Noun),
            ]),
            make_vp(vec![make_terminal("runs", PartOfSpeech::Verb)]),
        ]);
        assert_eq!(s.terminal_count(), 3);
    }

    #[test]
    fn test_yield_string() {
        let s = make_s(vec![
            make_np(vec![
                make_terminal("the", PartOfSpeech::Determiner),
                make_terminal("cat", PartOfSpeech::Noun),
            ]),
            make_vp(vec![make_terminal("runs", PartOfSpeech::Verb)]),
        ]);
        assert_eq!(s.yield_string(), "the cat runs");
    }

    #[test]
    fn test_well_formed_sentence() {
        let s = make_s(vec![
            make_np(vec![
                make_terminal("the", PartOfSpeech::Determiner),
                make_terminal("cat", PartOfSpeech::Noun),
            ]),
            make_vp(vec![make_terminal("runs", PartOfSpeech::Verb)]),
        ]);
        assert!(s.is_well_formed());
    }

    #[test]
    fn test_malformed_vp_without_verb() {
        let vp = make_vp(vec![make_terminal("quickly", PartOfSpeech::Adverb)]);
        assert!(!vp.is_well_formed(), "VP without Verb should be malformed");
    }

    #[test]
    fn test_semantic_bundle_construction() {
        let s = make_s(vec![
            make_np(vec![make_terminal("cat", PartOfSpeech::Noun)]),
            make_vp(vec![make_terminal("runs", PartOfSpeech::Verb)]),
        ]);
        let node_count = s.node_count();
        assert_eq!(node_count, 5); // S, NP, cat, VP, runs

        let fibers: Vec<SemanticFiber> = (0..node_count)
            .map(|_| SemanticFiber::grounded("entity", 0.8))
            .collect();

        let bundle = SemanticBundle::new(s, fibers);
        assert!(bundle.is_ok());
    }

    #[test]
    fn test_ungrounded_entity_tear() {
        let s = make_s(vec![make_vp(vec![make_terminal(
            "runs",
            PartOfSpeech::Verb,
        )])]);
        let node_count = s.node_count();

        let mut fibers: Vec<SemanticFiber> = (0..node_count)
            .map(|_| SemanticFiber::grounded("entity", 0.8))
            .collect();

        fibers[1].grounding = 0.1;
        fibers[1].referent = Some("unicorn".to_string());

        let bundle = SemanticBundle::new(s, fibers).unwrap();
        let tears = bundle.section_tears();

        assert!(
            tears
                .iter()
                .any(|t| t.tear_type == TearType::UngroundedEntity),
            "Should detect ungrounded entity"
        );
    }

    #[test]
    fn test_feature_mismatch_tear() {
        let np = make_np(vec![make_terminal("cat", PartOfSpeech::Noun)]);

        let fibers = vec![
            SemanticFiber {
                referent: None,
                predicate: None,
                role: SemanticRole::None,
                grounding: 0.9,
                features: vec![1.0, 0.0, 0.0],
            },
            SemanticFiber {
                referent: Some("cat".to_string()),
                predicate: None,
                role: SemanticRole::Theme,
                grounding: 0.9,
                features: vec![0.0, 0.0, 1.0],
            },
        ];

        let bundle = SemanticBundle::new(np, fibers).unwrap();
        let tears = detect_tears(&bundle, 0.3, 0.5);

        assert!(
            tears
                .iter()
                .any(|t| t.tear_type == TearType::FeatureMismatch),
            "Should detect feature mismatch"
        );
    }

    #[test]
    fn test_hallucination_free_bundle() {
        let s = make_s(vec![make_vp(vec![make_terminal(
            "runs",
            PartOfSpeech::Verb,
        )])]);
        let node_count = s.node_count();

        let fibers: Vec<SemanticFiber> = (0..node_count)
            .map(|_| SemanticFiber {
                referent: None,
                predicate: None,
                role: SemanticRole::None,
                grounding: 0.95,
                features: vec![0.5, 0.5],
            })
            .collect();

        let bundle = SemanticBundle::new(s, fibers).unwrap();
        assert!(
            bundle.is_hallucination_free(0.5),
            "Fully grounded bundle should be hallucination-free"
        );
    }

    #[test]
    fn test_hallucination_detected() {
        let s = make_s(vec![make_vp(vec![make_terminal(
            "runs",
            PartOfSpeech::Verb,
        )])]);
        let node_count = s.node_count();

        let fibers: Vec<SemanticFiber> = (0..node_count)
            .map(|_| SemanticFiber {
                referent: Some("phantom".to_string()),
                predicate: None,
                role: SemanticRole::None,
                grounding: 0.05, // Very low grounding
                features: Vec::new(),
            })
            .collect();

        let bundle = SemanticBundle::new(s, fibers).unwrap();
        assert!(
            !bundle.is_hallucination_free(0.3),
            "Low-grounding bundle should have hallucinations"
        );
    }

    #[test]
    fn test_chomsky_regular_grammar() {
        let grammar = Grammar {
            rules: vec![
                GrammarRule {
                    lhs: vec!["S".to_string()],
                    rhs: vec!["a".to_string(), "S".to_string()],
                    is_terminal: vec![true, false],
                },
                GrammarRule {
                    lhs: vec!["S".to_string()],
                    rhs: vec!["b".to_string()],
                    is_terminal: vec![true],
                },
            ],
            start_symbol: "S".to_string(),
            terminals: vec!["a".to_string(), "b".to_string()],
            non_terminals: vec!["S".to_string()],
        };

        assert_eq!(classify_grammar(&grammar), ChomskyLevel::Type3Regular);
    }

    #[test]
    fn test_chomsky_context_free_grammar() {
        let grammar = Grammar {
            rules: vec![
                GrammarRule {
                    lhs: vec!["S".to_string()],
                    rhs: vec!["a".to_string(), "S".to_string(), "b".to_string()],
                    is_terminal: vec![true, false, true],
                },
                GrammarRule {
                    lhs: vec!["S".to_string()],
                    rhs: vec![],
                    is_terminal: vec![],
                },
            ],
            start_symbol: "S".to_string(),
            terminals: vec!["a".to_string(), "b".to_string()],
            non_terminals: vec!["S".to_string()],
        };

        assert_eq!(classify_grammar(&grammar), ChomskyLevel::Type2ContextFree);
    }

    #[test]
    fn test_cosine_similarity() {
        let a = vec![1.0, 0.0];
        let b = vec![0.0, 1.0];
        assert!((cosine_similarity(&a, &b) - 0.0).abs() < 1e-10);

        let c = vec![1.0, 2.0, 3.0];
        let d = vec![2.0, 4.0, 6.0];
        assert!((cosine_similarity(&c, &d) - 1.0).abs() < 1e-10);

        let e = vec![1.0, 0.0];
        let f = vec![-1.0, 0.0];
        assert!((cosine_similarity(&e, &f) - (-1.0)).abs() < 1e-10);
    }

    #[test]
    fn test_l1_semantic_distance() {
        let f1 = SemanticFiber {
            referent: None,
            predicate: None,
            role: SemanticRole::None,
            grounding: 0.5,
            features: vec![1.0, 2.0, 3.0],
        };
        let f2 = SemanticFiber {
            referent: None,
            predicate: None,
            role: SemanticRole::None,
            grounding: 0.5,
            features: vec![4.0, 1.0, 0.0],
        };

        assert!((l1_semantic_distance(&f1, &f2) - 7.0).abs() < 1e-10);
    }

    #[test]
    fn test_grammar_string_generation() {
        let grammar = Grammar {
            rules: vec![
                GrammarRule {
                    lhs: vec!["S".to_string()],
                    rhs: vec!["a".to_string(), "S".to_string()],
                    is_terminal: vec![true, false],
                },
                GrammarRule {
                    lhs: vec!["S".to_string()],
                    rhs: vec!["b".to_string()],
                    is_terminal: vec![true],
                },
            ],
            start_symbol: "S".to_string(),
            terminals: vec!["a".to_string(), "b".to_string()],
            non_terminals: vec!["S".to_string()],
        };

        let generated = can_generate(&grammar, 5);

        assert!(generated.contains(&"b".to_string()), "Should generate 'b'");
        assert!(
            generated.contains(&"a b".to_string()),
            "Should generate 'a b'"
        );
    }

    #[test]
    fn test_bundle_l1_tension() {
        let s = make_s(vec![make_vp(vec![make_terminal(
            "runs",
            PartOfSpeech::Verb,
        )])]);
        let node_count = s.node_count();

        let fibers: Vec<SemanticFiber> = (0..node_count)
            .map(|i| SemanticFiber {
                referent: if i == 1 {
                    Some("phantom".to_string())
                } else {
                    None
                },
                predicate: None,
                role: SemanticRole::None,
                grounding: if i == 1 { 0.1 } else { 0.9 },
                features: Vec::new(),
            })
            .collect();

        let bundle = SemanticBundle::new(s, fibers).unwrap();
        let tension = bundle_l1_tension(&bundle);

        assert!(
            tension > 0.0,
            "Bundle with tears should have positive tension"
        );
    }

    #[test]
    fn test_expressive_power() {
        let desc = grammar_expressive_power(ChomskyLevel::Type2ContextFree);
        assert!(desc.contains("Context-free"));
        assert!(desc.contains("pushdown automata"));
    }

    #[test]
    fn test_np_without_noun_malformed() {
        let np = make_np(vec![
            make_terminal("very", PartOfSpeech::Adverb),
            make_terminal("quickly", PartOfSpeech::Adverb),
        ]);
        assert!(
            !np.is_well_formed(),
            "NP without Noun/Pronoun should be malformed"
        );
    }

    #[test]
    fn test_s_without_vp_malformed() {
        let s = make_s(vec![make_np(vec![make_terminal(
            "cat",
            PartOfSpeech::Noun,
        )])]);
        assert!(!s.is_well_formed(), "S without VP should be malformed");
    }

    #[test]
    fn test_semantic_fiber_defaults() {
        let f = SemanticFiber::new();
        assert!(f.referent.is_none());
        assert!(f.predicate.is_none());
        assert_eq!(f.role, SemanticRole::None);
        assert!((f.grounding - 0.0).abs() < f64::EPSILON);
        assert!(f.features.is_empty());
    }
}
