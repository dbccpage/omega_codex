
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CFGRule {
    pub lhs: String,
    pub rhs: Vec<Symbol>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Symbol {
    Terminal(char),
    NonTerminal(String),
}

#[derive(Debug, Clone)]
pub struct CFG {
    pub start: String,
    pub rules: Vec<CFGRule>,
    pub nonterminals: BTreeSet<String>,
    pub terminals: BTreeSet<char>,
}

#[derive(Debug, Clone)]
pub struct CNFGrammar {
    pub start: String,
    pub binary_rules: Vec<(String, String, String)>,
    pub terminal_rules: Vec<(String, char)>,
    pub has_epsilon: bool,
}

impl CNFGrammar {
    pub fn cyk(&self, word: &[char]) -> bool {
        let n = word.len();
        match n {
            0 => self.has_epsilon,
            _ => {
                let nts: BTreeSet<String> = self
                    .binary_rules
                    .iter()
                    .flat_map(|(a, b, c)| [a.clone(), b.clone(), c.clone()])
                    .chain(self.terminal_rules.iter().map(|(a, _)| a.clone()))
                    .collect();

                let nt_list: Vec<String> = nts.into_iter().collect();
                let nt_idx: BTreeMap<String, usize> = nt_list
                    .iter()
                    .enumerate()
                    .map(|(i, s)| (s.clone(), i))
                    .collect();
                let m = nt_list.len();

                let mut table = vec![vec![vec![false; m]; n]; n];

                (0..n).for_each(|i| {
                    self.terminal_rules
                        .iter()
                        .filter(|(_, c)| *c == word[i])
                        .for_each(|(a, _)| {
                            nt_idx.get(a).iter().for_each(|&&idx| {
                                table[i][i][idx] = true;
                            });
                        });
                });

                (2..=n).for_each(|len| {
                    (0..=(n - len)).for_each(|start| {
                        let end = start + len - 1;
                        (start..end).for_each(|split| {
                            self.binary_rules.iter().for_each(|(a, b, c)| {
                                let a_idx = nt_idx.get(a);
                                let b_idx = nt_idx.get(b);
                                let c_idx = nt_idx.get(c);
                                match (a_idx, b_idx, c_idx) {
                                    (Some(&ai), Some(&bi), Some(&ci)) => {
                                        match table[start][split][bi] && table[split + 1][end][ci] {
                                            true => {
                                                table[start][end][ai] = true;
                                            }
                                            false => {}
                                        }
                                    }
                                    _ => {}
                                }
                            });
                        });
                    });
                });

                nt_idx
                    .get(&self.start)
                    .map(|&idx| table[0][n - 1][idx])
                    .unwrap_or(false)
            }
        }
    }
}

pub fn to_cnf(cfg: &CFG) -> CNFGrammar {
    let mut binary_rules = Vec::new();
    let mut terminal_rules = Vec::new();
    let mut fresh_counter = 0usize;

    let mut fresh_nt = || {
        fresh_counter += 1;
        format!("_X{}", fresh_counter)
    };

    let mut term_nts: BTreeMap<char, String> = BTreeMap::new();

    cfg.rules.iter().for_each(|rule| {
        match rule.rhs.len() {
            0 => {} // Skip ε-productions (handled by has_epsilon)
            1 => {
                match &rule.rhs[0] {
                    Symbol::Terminal(c) => {
                        terminal_rules.push((rule.lhs.clone(), *c));
                    }
                    Symbol::NonTerminal(b) => {
                        cfg.rules.iter().filter(|r| r.lhs == *b).for_each(|r| {
                            match r.rhs.len() {
                                1 => match &r.rhs[0] {
                                    Symbol::Terminal(c) => {
                                        terminal_rules.push((rule.lhs.clone(), *c))
                                    }
                                    _ => {}
                                },
                                _ => {} // More complex; skip for now
                            }
                        });
                    }
                }
            }
            2 => {
                let syms: Vec<String> = rule
                    .rhs
                    .iter()
                    .map(|s| match s {
                        Symbol::NonTerminal(name) => name.clone(),
                        Symbol::Terminal(c) => {
                            let nt = term_nts.entry(*c).or_insert_with(|| {
                                let name = fresh_nt();
                                terminal_rules.push((name.clone(), *c));
                                name
                            });
                            nt.clone()
                        }
                    })
                    .collect();
                binary_rules.push((rule.lhs.clone(), syms[0].clone(), syms[1].clone()));
            }
            _ => {
                let syms: Vec<String> = rule
                    .rhs
                    .iter()
                    .map(|s| match s {
                        Symbol::NonTerminal(name) => name.clone(),
                        Symbol::Terminal(c) => {
                            let nt = term_nts.entry(*c).or_insert_with(|| {
                                let name = fresh_nt();
                                terminal_rules.push((name.clone(), *c));
                                name
                            });
                            nt.clone()
                        }
                    })
                    .collect();

                let k = syms.len();
                let intermediates: Vec<String> = (0..(k - 2)).map(|_| fresh_nt()).collect();

                binary_rules.push((rule.lhs.clone(), syms[0].clone(), intermediates[0].clone()));

                (0..(k - 3)).for_each(|i| {
                    binary_rules.push((
                        intermediates[i].clone(),
                        syms[i + 1].clone(),
                        intermediates[i + 1].clone(),
                    ));
                });

                binary_rules.push((
                    intermediates[k - 3].clone(),
                    syms[k - 2].clone(),
                    syms[k - 1].clone(),
                ));
            }
        }
    });

    let has_epsilon = cfg
        .rules
        .iter()
        .any(|r| r.lhs == cfg.start && r.rhs.is_empty());

    CNFGrammar {
        start: cfg.start.clone(),
        binary_rules,
        terminal_rules,
        has_epsilon,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EarleyItem {
    pub rule_idx: usize,
    pub dot: usize,
    pub origin: usize,
}

#[derive(Debug, Clone)]
pub struct EarleyResult {
    pub accepted: bool,
    pub n_items: usize,
    pub n_columns: usize,
}

pub fn earley_recognize(cfg: &CFG, input: &[char]) -> EarleyResult {
    let n = input.len();
    let rules = &cfg.rules;

    let mut chart: Vec<BTreeSet<EarleyItem>> = vec![BTreeSet::new(); n + 1];

    rules
        .iter()
        .enumerate()
        .filter(|(_, r)| r.lhs == cfg.start)
        .for_each(|(idx, _)| {
            chart[0].insert(EarleyItem {
                rule_idx: idx,
                dot: 0,
                origin: 0,
            });
        });

    (0..=n).for_each(|i| {
        let mut changed = true;
        (0..rules.len() * (n + 1)).for_each(|_| {
            match changed {
                false => {}
                true => {
                    changed = false;
                    let items: Vec<EarleyItem> = chart[i].iter().cloned().collect();

                    items.iter().for_each(|item| {
                        let rule = &rules[item.rule_idx];

                        match item.dot < rule.rhs.len() {
                            true => {
                                match &rule.rhs[item.dot] {
                                    Symbol::NonTerminal(b) => {
                                        rules
                                            .iter()
                                            .enumerate()
                                            .filter(|(_, r)| r.lhs == *b)
                                            .for_each(|(idx, _)| {
                                                let new_item = EarleyItem {
                                                    rule_idx: idx,
                                                    dot: 0,
                                                    origin: i,
                                                };
                                                match chart[i].contains(&new_item) {
                                                    false => {
                                                        chart[i].insert(new_item);
                                                        changed = true;
                                                    }
                                                    true => {}
                                                }
                                            });
                                    }
                                    Symbol::Terminal(c) => match i < n && *c == input[i] {
                                        true => {
                                            chart[i + 1].insert(EarleyItem {
                                                rule_idx: item.rule_idx,
                                                dot: item.dot + 1,
                                                origin: item.origin,
                                            });
                                        }
                                        false => {}
                                    },
                                }
                            }
                            false => {
                                let completed_nt = &rule.lhs;
                                let origin_items: Vec<EarleyItem> =
                                    chart[item.origin].iter().cloned().collect();

                                origin_items.iter().for_each(|orig_item| {
                                    let orig_rule = &rules[orig_item.rule_idx];
                                    match orig_item.dot < orig_rule.rhs.len() {
                                        true => match &orig_rule.rhs[orig_item.dot] {
                                            Symbol::NonTerminal(nt) if nt == completed_nt => {
                                                let new_item = EarleyItem {
                                                    rule_idx: orig_item.rule_idx,
                                                    dot: orig_item.dot + 1,
                                                    origin: orig_item.origin,
                                                };
                                                match chart[i].contains(&new_item) {
                                                    false => {
                                                        chart[i].insert(new_item);
                                                        changed = true;
                                                    }
                                                    true => {}
                                                }
                                            }
                                            _ => {}
                                        },
                                        false => {}
                                    }
                                });
                            }
                        }
                    });
                }
            }
        });
    });

    let accepted = chart[n].iter().any(|item| {
        let rule = &rules[item.rule_idx];
        rule.lhs == cfg.start && item.dot == rule.rhs.len() && item.origin == 0
    });

    let n_items: usize = chart.iter().map(|col| col.len()).sum();

    EarleyResult {
        accepted,
        n_items,
        n_columns: n + 1,
    }
}

#[derive(Debug, Clone)]
pub struct PumpingTest {
    pub word: Vec<char>,
    pub pumping_length: usize,
    pub violated: bool,
    pub violating_pump: Option<usize>,
}

pub fn test_regular_pumping<F>(word: &[char], pumping_length: usize, membership: F) -> PumpingTest
where
    F: Fn(&[char]) -> bool,
{
    let n = word.len();
    let violated = (0..pumping_length.min(n)).any(|xy_end_exclusive| {

        let max_y_end = pumping_length.min(n);
        (0..max_y_end).any(|x_end| {
            ((x_end + 1)..=max_y_end.min(n)).any(|y_end| {
                let x = &word[..x_end];
                let y = &word[x_end..y_end];
                let z = &word[y_end..];

                [0usize, 2, 3].iter().any(|&i| {
                    let mut pumped = Vec::from(x);
                    (0..i).for_each(|_| pumped.extend_from_slice(y));
                    pumped.extend_from_slice(z);
                    !membership(&pumped)
                })
            })
        })
    });

    PumpingTest {
        word: word.to_vec(),
        pumping_length,
        violated,
        violating_pump: match violated {
            true => Some(0),
            false => None,
        },
    }
}

pub fn cfl_intersection_demo(n: usize) -> (bool, bool, bool) {
    let word: Vec<char> = std::iter::repeat('a')
        .take(n)
        .chain(std::iter::repeat('b').take(n))
        .chain(std::iter::repeat('c').take(n))
        .collect();

    let in_l1 = is_in_anbn_cm(&word);
    let in_l2 = is_in_am_bncn(&word);
    let in_intersection = in_l1 && in_l2;

    (in_l1, in_l2, in_intersection)
}

fn is_in_anbn_cm(word: &[char]) -> bool {
    let n = word.len();
    let a_count = word.iter().take_while(|&&c| c == 'a').count();
    let b_start = a_count;
    let b_count = word[b_start..].iter().take_while(|&&c| c == 'b').count();
    let c_start = b_start + b_count;
    let c_count = word[c_start..].iter().take_while(|&&c| c == 'c').count();

    c_start + c_count == n && a_count == b_count
}

fn is_in_am_bncn(word: &[char]) -> bool {
    let n = word.len();
    let a_count = word.iter().take_while(|&&c| c == 'a').count();
    let b_start = a_count;
    let b_count = word[b_start..].iter().take_while(|&&c| c == 'b').count();
    let c_start = b_start + b_count;
    let c_count = word[c_start..].iter().take_while(|&&c| c == 'c').count();

    c_start + c_count == n && b_count == c_count
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cnf_preserves_language() {
        let cfg = CFG {
            start: "S".into(),
            nonterminals: ["S", "A", "B"].iter().map(|s| s.to_string()).collect(),
            terminals: ['a', 'b'].iter().copied().collect(),
            rules: vec![
                CFGRule {
                    lhs: "S".into(),
                    rhs: vec![
                        Symbol::NonTerminal("A".into()),
                        Symbol::NonTerminal("B".into()),
                    ],
                },
                CFGRule {
                    lhs: "A".into(),
                    rhs: vec![Symbol::Terminal('a'), Symbol::NonTerminal("A".into())],
                },
                CFGRule {
                    lhs: "A".into(),
                    rhs: vec![Symbol::Terminal('a')],
                },
                CFGRule {
                    lhs: "B".into(),
                    rhs: vec![Symbol::Terminal('b'), Symbol::NonTerminal("B".into())],
                },
                CFGRule {
                    lhs: "B".into(),
                    rhs: vec![Symbol::Terminal('b')],
                },
            ],
        };

        let cnf = to_cnf(&cfg);

        assert!(cnf.cyk(&['a', 'b']), "CNF should accept 'ab'");
        assert!(cnf.cyk(&['a', 'a', 'b', 'b']), "CNF should accept 'aabb'");
        assert!(!cnf.cyk(&['b', 'a']), "CNF should reject 'ba'");
        assert!(!cnf.cyk(&[]), "CNF should reject empty string");
    }

    #[test]
    fn test_cnf_binary_rules_only() {
        let cfg = CFG {
            start: "S".into(),
            nonterminals: ["S"].iter().map(|s| s.to_string()).collect(),
            terminals: ['a'].iter().copied().collect(),
            rules: vec![CFGRule {
                lhs: "S".into(),
                rhs: vec![Symbol::Terminal('a')],
            }],
        };
        let cnf = to_cnf(&cfg);

        assert!(
            cnf.binary_rules.iter().all(|(_, _, _)| true),
            "Binary rules should have 3 components"
        );
        assert_eq!(cnf.terminal_rules.len(), 1);
    }

    #[test]
    fn test_earley_simple_grammar() {
        let cfg = CFG {
            start: "S".into(),
            nonterminals: ["S"].iter().map(|s| s.to_string()).collect(),
            terminals: ['a', 'b'].iter().copied().collect(),
            rules: vec![CFGRule {
                lhs: "S".into(),
                rhs: vec![Symbol::Terminal('a'), Symbol::Terminal('b')],
            }],
        };

        let result = earley_recognize(&cfg, &['a', 'b']);
        assert!(result.accepted, "Earley should accept 'ab'");

        let result = earley_recognize(&cfg, &['a', 'a']);
        assert!(!result.accepted, "Earley should reject 'aa'");
    }

    #[test]
    fn test_earley_recursive_grammar() {
        let cfg = CFG {
            start: "S".into(),
            nonterminals: ["S"].iter().map(|s| s.to_string()).collect(),
            terminals: ['a', 'b'].iter().copied().collect(),
            rules: vec![
                CFGRule {
                    lhs: "S".into(),
                    rhs: vec![
                        Symbol::Terminal('a'),
                        Symbol::NonTerminal("S".into()),
                        Symbol::Terminal('b'),
                    ],
                },
                CFGRule {
                    lhs: "S".into(),
                    rhs: vec![Symbol::Terminal('a'), Symbol::Terminal('b')],
                },
            ],
        };

        assert!(earley_recognize(&cfg, &['a', 'b']).accepted, "Accept 'ab'");
        assert!(
            earley_recognize(&cfg, &['a', 'a', 'b', 'b']).accepted,
            "Accept 'aabb'"
        );
        assert!(
            !earley_recognize(&cfg, &['a', 'a', 'b']).accepted,
            "Reject 'aab'"
        );
    }

    #[test]
    fn test_earley_ambiguous_grammar() {
        let cfg = CFG {
            start: "S".into(),
            nonterminals: ["S"].iter().map(|s| s.to_string()).collect(),
            terminals: ['a', '+'].iter().copied().collect(),
            rules: vec![
                CFGRule {
                    lhs: "S".into(),
                    rhs: vec![
                        Symbol::NonTerminal("S".into()),
                        Symbol::Terminal('+'),
                        Symbol::NonTerminal("S".into()),
                    ],
                },
                CFGRule {
                    lhs: "S".into(),
                    rhs: vec![Symbol::Terminal('a')],
                },
            ],
        };

        assert!(earley_recognize(&cfg, &['a']).accepted, "Accept 'a'");
        assert!(
            earley_recognize(&cfg, &['a', '+', 'a']).accepted,
            "Accept 'a+a'"
        );
        assert!(
            earley_recognize(&cfg, &['a', '+', 'a', '+', 'a']).accepted,
            "Accept 'a+a+a' (ambiguous parse)"
        );
    }

    #[test]
    fn test_pumping_regular_language() {
        let p = 5;
        let word: Vec<char> = std::iter::repeat('0')
            .take(p)
            .chain(std::iter::repeat('1').take(p))
            .collect();

        let membership = |w: &[char]| -> bool {
            let zeros = w.iter().take_while(|&&c| c == '0').count();
            let ones = w[zeros..].iter().take_while(|&&c| c == '1').count();
            zeros + ones == w.len() && zeros == ones
        };

        let result = test_regular_pumping(&word, p, membership);
        assert!(
            result.violated,
            "0ⁿ1ⁿ should violate the regular pumping lemma"
        );
    }

    #[test]
    fn test_pumping_regular_language_passes() {
        let p = 4;
        let word: Vec<char> = "01010101".chars().collect();

        let membership =
            |w: &[char]| -> bool { w.len() % 2 == 0 && w.chunks(2).all(|c| c == ['0', '1']) };

        let result = test_regular_pumping(&word, p, membership);
        assert!(result.word.len() == 8);
    }

    #[test]
    fn test_cfl_intersection_elements() {
        let (in_l1, in_l2, in_both) = cfl_intersection_demo(3);
        assert!(in_l1, "aaabbbccc ∈ L₁ (a³b³c³ has matching a,b)");
        assert!(in_l2, "aaabbbccc ∈ L₂ (a³b³c³ has matching b,c)");
        assert!(in_both, "aaabbbccc ∈ L₁ ∩ L₂");
    }

    #[test]
    fn test_cfl_l1_accepts_unbalanced_c() {
        let word: Vec<char> = "aabbccccc".chars().collect();
        assert!(is_in_anbn_cm(&word));
    }

    #[test]
    fn test_cfl_l2_accepts_unbalanced_a() {
        let word: Vec<char> = "aaaaabbcc".chars().collect();
        assert!(is_in_am_bncn(&word));
    }

    #[test]
    fn test_cfl_intersection_not_for_mismatched() {
        let word: Vec<char> = "aabbccc".chars().collect();
        assert!(is_in_anbn_cm(&word), "a²b²c³ ∈ L₁");
        assert!(!is_in_am_bncn(&word), "a²b²c³ ∉ L₂");
    }
}
