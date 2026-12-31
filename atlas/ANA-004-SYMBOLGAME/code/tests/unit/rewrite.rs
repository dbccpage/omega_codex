use sg::domain::rewrite::*;

fn rule(name: &str, lhs: &str, rhs: &str) -> Rule {
    Rule { name: name.into(), lhs: lhs.into(), rhs: rhs.into() }
}
fn step(rule: &str, position: usize) -> Step {
    Step { rule: rule.into(), position }
}

#[test]
fn apply_counts_scalars_and_needs_the_redex() {
    let r = rule("r", "ab", "c");
    assert_eq!(apply(&r, "ααabz", 2).as_deref(), Some("ααcz"));
    assert_eq!(apply(&r, "ab", 0).as_deref(), Some("c"));
    assert_eq!(apply(&r, "ab", 1), None);
    assert_eq!(apply(&r, "ab", 3), None);
    assert_eq!(apply(&rule("e", "", "x"), "ab", 0), None);
    assert_eq!(apply(&rule("a", "b", ""), "ab", 1).as_deref(), Some("a"));
}

#[test]
fn replay_returns_the_trace_or_names_the_failing_step() {
    let rules = [rule("swap", "ba", "ab")];
    assert_eq!(replay(&rules, "bab", &[step("swap", 0)]).unwrap(), ["bab", "abb"]);
    assert!(replay(&rules, "bab", &[step("nope", 0)]).unwrap_err().contains("not declared"));
    assert!(replay(&rules, "bab", &[step("swap", 1)]).unwrap_err().starts_with("step 1"));
}

#[test]
fn reachability_closes_or_says_it_did_not() {
    let r = reachable(&[rule("swap", "ba", "ab")], "bab").unwrap();
    assert!(r.closed);
    assert_eq!(r.terms.into_iter().collect::<Vec<_>>(), ["abb", "bab"]);
    let grows = reachable(&[rule("g", "a", &"a".repeat(200))], "a").unwrap();
    assert!(!grows.closed, "term length bound");
    assert_eq!(grows.terms.len(), 3);
    let wide = [rule("x", "a", "b"), rule("y", "a", "c")];
    assert!(!reachable(&wide, &"a".repeat(30)).unwrap().closed, "expansion bound");
}

#[test]
fn bounds_are_enforced_at_the_edge() {
    let long = |n| "a".repeat(n);
    assert!(reachable(&[], &long(MAX_TERM_CHARS)).is_ok());
    assert!(reachable(&[], &long(MAX_TERM_CHARS + 1)).is_err());
    let many: Vec<Rule> = (0..=MAX_RULES).map(|i| rule(&format!("r{i}"), "z", "y")).collect();
    assert!(reachable(&many[..MAX_RULES], "a").is_ok());
    assert!(reachable(&many, "a").is_err());
    for bad in
        [rule("a", "", "b"), rule("a", &long(MAX_TERM_CHARS + 1), "b"), rule("a", "b", &long(MAX_TERM_CHARS + 1))]
    {
        assert!(reachable(&[bad], "a").is_err());
    }
    assert!(reachable(&[rule("a", "x", "y"), rule("a", "y", "x")], "x").is_err());
    assert!(replay(&[rule("g", "a", "aa")], &long(MAX_TERM_CHARS), &[step("g", 0)]).is_err());
    assert!(replay(&[rule("i", "a", "a")], "a", &vec![step("i", 0); MAX_EXPANSIONS as usize]).is_ok());
    assert!(replay(&[rule("i", "a", "a")], "a", &vec![step("i", 0); MAX_EXPANSIONS as usize + 1]).is_err());
}

/// The limits are inclusive: exactly at a limit is admitted and kept.
#[test]
fn limits_are_inclusive() {
    let long = "a".repeat(MAX_TERM_CHARS);
    assert!(reachable(&[rule("l", &long, &long)], "a").unwrap().closed);
    let grow = [rule("g", "b", &"a".repeat(MAX_TERM_CHARS))];
    assert_eq!(replay(&grow, "b", &[step("g", 0)]).unwrap()[1], long);
    let r = reachable(&grow, "b").unwrap();
    assert!(r.closed && r.terms.contains(&long));
}

/// The expansion budget counts exactly the positions where the redex fits.
#[test]
fn expansions_are_counted_over_fitting_positions_only() {
    // One term of 101 characters and 100 rules that never match: 64 is the rule
    // limit, so use 50 rules of width 2 on a swap system of 101 terms, which
    // needs 101 * (100 * 50 + 1) probes and must report not closed.
    let mut rules = vec![rule("swap", "ba", "ab")];
    rules.extend((0..49).map(|i| rule(&format!("n{i}"), "zz", "z")));
    let term = format!("{}b{}", "", "a".repeat(9));
    let small = reachable(&rules, &term).unwrap();
    // 10 terms, 50 rules, 9 positions each = 4500 probes.
    assert!(small.closed && small.terms.len() == 10);
    let term = format!("b{}", "a".repeat(20));
    // 21 terms * 50 rules * 20 positions = 21000 probes, over the budget.
    assert!(!reachable(&rules, &term).unwrap().closed);
    // 14 * 50 * 13 = 9100 is under it; 15 * 50 * 14 = 10500 is not.
    assert!(reachable(&rules, &format!("b{}", "a".repeat(13))).unwrap().closed);
    assert!(!reachable(&rules, &format!("b{}", "a".repeat(14))).unwrap().closed);
}

/// The verdicts of the older `rewriting/peak.rs` need no code of their own here: two
/// replays check a claimed peak, and two reachable sets decide whether it joins.
#[test]
fn a_critical_peak_is_decided_by_replay_and_reachability() {
    let peak = |rules: &[Rule], source: &str, left: Step, right: Step| {
        let end = |s: Step| reachable(rules, replay(rules, source, &[s]).unwrap().last().unwrap()).unwrap();
        let (l, r) = (end(left), end(right));
        match (l.terms.is_disjoint(&r.terms), l.closed && r.closed) {
            (false, _) => "joined",
            (true, true) => "not joinable",
            (true, false) => "open",
        }
    };
    let joins = [rule("x", "ab", "c"), rule("y", "bd", "e"), rule("z", "cd", "f"), rule("w", "ae", "f")];
    assert_eq!(peak(&joins, "abd", step("x", 0), step("y", 1)), "joined");
    assert_eq!(peak(&joins[..3], "abd", step("x", 0), step("y", 1)), "not joinable");
    let grows = [rule("x", "ab", "c"), rule("y", "bd", "e"), rule("g", "c", "cc")];
    assert_eq!(peak(&grows, "abd", step("x", 0), step("y", 1)), "open");
}
