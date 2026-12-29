//! Mine a seed prompt into a planar coloured operad tree and find anti-pattern
//! witnesses, each paired with a healthy operation grafted at the witnessed slot.
//!
//! The tree reuses `crate::operad` (LeafTextSpan,
//! PromptOperator, OperadTree, graft) and the operad kernel behind
//! it. Leaves are clauses of the seed with exact byte offsets, verified against
//! the seed. Colours and witnesses come from deterministic word checks declared
//! in the JSON catalog. Nothing here rewrites the seed. AuthorityEffect: None.

use crate::catalog::{AntiPattern, Catalog};
use crate::operad::{LeafTextSpan, OperadTree, PromptColour, PromptOperator};
use serde::Serialize;
use serde_json::{json, Value};

pub const SEED_COLOUR: &str = "SeedPrompt";
pub const COMPOSE_OP: &str = "pfp.seed.compose";

#[derive(Debug, Clone, Serialize)]
pub struct Clause {
    pub id: String,
    pub colour: String,
    pub start_byte: usize,
    pub end_byte: usize,
    pub text: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct Witness {
    pub anti_pattern: String,
    pub name: String,
    pub weight: u64,
    pub pfp_class: Option<String>,
    pub matched: Vec<String>,
    /// Clause ids the evidence sits in. Empty means the whole prompt (an absence).
    pub clauses: Vec<String>,
    pub explanation: String,
    pub healthy: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct Operation {
    pub anti_pattern: String,
    pub healthy: String,
    pub name: String,
    pub proposal: String,
    /// Typed signature of the grafted endomorphism, e.g. "Stopping -> Stopping".
    pub signature: String,
    /// Where it grafts: a clause id, or the whole seed.
    pub at: String,
    /// "TYPED" when the operad kernel accepted the graft; otherwise its refusal.
    pub graft: String,
}

fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Byte positions of `phrase` in `hay` (both ASCII-lowercased by the caller),
/// with word boundaries at alphanumeric phrase edges.
pub fn find_all(hay: &str, phrase: &str) -> Vec<usize> {
    let mut out = Vec::new();
    if phrase.is_empty() {
        return out;
    }
    let h = hay.as_bytes();
    let p = phrase.as_bytes();
    let mut from = 0;
    while let Some(rel) = hay[from..].find(phrase) {
        let at = from + rel;
        let end = at + p.len();
        let left_ok = !is_word_byte(p[0]) || at == 0 || !is_word_byte(h[at - 1]);
        let right_ok = !is_word_byte(p[p.len() - 1]) || end >= h.len() || !is_word_byte(h[end]);
        if left_ok && right_ok {
            out.push(at);
        }
        from = at + 1;
        while from < hay.len() && !hay.is_char_boundary(from) {
            from += 1;
        }
        if from >= hay.len() {
            break;
        }
    }
    out
}

/// Typographic apostrophes are three bytes; match both spellings without
/// rewriting the seed, so byte offsets stay exact.
fn variants(phrase: &str) -> Vec<String> {
    let lower = phrase.to_ascii_lowercase();
    if lower.contains('\'') {
        vec![lower.clone(), lower.replace('\'', "\u{2019}")]
    } else {
        vec![lower]
    }
}

fn first_hit(lower: &str, phrases: &[String]) -> Option<(usize, String)> {
    phrases
        .iter()
        .flat_map(|p| {
            variants(p)
                .into_iter()
                .flat_map(move |v| find_all(lower, &v).into_iter().map(move |at| (at, p.clone())))
                .collect::<Vec<_>>()
        })
        .min_by_key(|(at, _)| *at)
}

fn all_hits(lower: &str, phrases: &[String]) -> Vec<(usize, String)> {
    let mut hits: Vec<(usize, String)> = phrases
        .iter()
        .flat_map(|p| {
            variants(p)
                .into_iter()
                .flat_map(|v| find_all(lower, &v))
                .map(|at| (at, p.clone()))
                .collect::<Vec<_>>()
        })
        .collect();
    hits.sort();
    hits
}

/// Split at sentence ends, semicolons and newlines; keep exact byte offsets.
pub fn clauses(seed: &str, catalog: &Catalog) -> Vec<Clause> {
    let mut out = Vec::new();
    let mut start = 0;
    let bytes = seed.as_bytes();
    let push = |s: usize, e: usize, out: &mut Vec<Clause>| {
        let raw = &seed[s..e];
        let lead = raw.len() - raw.trim_start().len();
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return;
        }
        let (s2, e2) = (s + lead, s + lead + trimmed.len());
        out.push(Clause {
            id: format!("c{}", out.len()),
            colour: colour_of(&seed[s2..e2], catalog),
            start_byte: s2,
            end_byte: e2,
            text: seed[s2..e2].to_owned(),
        });
    };
    for (i, b) in bytes.iter().enumerate() {
        let ends_sentence = matches!(b, b'.' | b'!' | b'?')
            && (i + 1 == bytes.len() || bytes[i + 1].is_ascii_whitespace());
        if ends_sentence || matches!(b, b';' | b'\n') {
            push(start, i + 1, &mut out);
            start = i + 1;
        }
    }
    if start < seed.len() {
        push(start, seed.len(), &mut out);
    }
    out
}

fn colour_of(text: &str, catalog: &Catalog) -> String {
    let lower = text.to_ascii_lowercase();
    catalog
        .colours
        .iter()
        .find(|c| c.cues.iter().any(|cue| lower.contains(&cue.to_ascii_lowercase())))
        .map(|c| c.id.clone())
        .unwrap_or_else(|| "Task".to_owned())
}

fn clause_at(cls: &[Clause], at: usize) -> Option<String> {
    cls.iter()
        .find(|c| c.start_byte <= at && at < c.end_byte.max(c.start_byte + 1))
        .map(|c| c.id.clone())
}

fn ids_at(cls: &[Clause], positions: &[usize]) -> Vec<String> {
    let mut ids: Vec<String> = positions.iter().filter_map(|p| clause_at(cls, *p)).collect();
    ids.sort_by_key(|id| id[1..].parse::<usize>().unwrap_or(usize::MAX));
    ids.dedup();
    ids
}

const STOP: [&str; 8] = ["a", "an", "the", "any", "that", "this", "it", "its"];

/// The first content word after a negation trigger, and its end byte.
fn object_after(lower: &str, from: usize) -> Option<(String, usize)> {
    let mut pos = from;
    for word in lower[from..].split(|c: char| !c.is_ascii_alphanumeric()) {
        let here = pos;
        pos += word.len() + 1;
        if word.len() >= 3 && !STOP.contains(&word) {
            return Some((word.to_owned(), here + word.len()));
        }
        if pos > from + 80 {
            break;
        }
    }
    None
}

fn witness(ap: &AntiPattern, matched: Vec<String>, clauses: Vec<String>) -> Witness {
    Witness {
        anti_pattern: ap.id.clone(),
        name: ap.name.clone(),
        weight: ap.weight,
        pfp_class: ap.pfp_class.clone(),
        matched,
        clauses,
        explanation: ap.explanation.clone(),
        healthy: ap.healthy.clone(),
    }
}

fn check(ap: &AntiPattern, lower: &str, cls: &[Clause]) -> Option<Witness> {
    match ap.kind.as_str() {
        "opposed_pair" => {
            let mut matched = Vec::new();
            let mut at = Vec::new();
            for pair in &ap.pairs {
                if let (Some((l, lp)), Some((r, rp))) =
                    (first_hit(lower, &pair.left), first_hit(lower, &pair.right))
                {
                    matched.push(format!("{} ({lp} / {rp})", pair.label));
                    at.extend([l, r]);
                }
            }
            (!matched.is_empty()).then(|| witness(ap, matched, ids_at(cls, &at)))
        }
        "negation_reuse" => {
            for (pos, trig) in all_hits(lower, &ap.triggers) {
                let Some((object, obj_end)) = object_after(lower, pos + trig.len()) else {
                    continue;
                };
                if let Some(reuse) = find_all(&lower[obj_end..], &object).first() {
                    let again = obj_end + reuse;
                    return Some(witness(
                        ap,
                        vec![format!("{trig} {object} … later requires {object}")],
                        ids_at(cls, &[pos, again]),
                    ));
                }
            }
            None
        }
        "phrase" => {
            let hits = all_hits(lower, &ap.phrases);
            if hits.is_empty() {
                return None;
            }
            let mut matched: Vec<String> = hits.iter().map(|(_, p)| p.clone()).collect();
            matched.dedup();
            let at: Vec<usize> = hits.iter().map(|(a, _)| *a).collect();
            Some(witness(ap, matched, ids_at(cls, &at)))
        }
        "phrase_without" => {
            let hits = all_hits(lower, &ap.phrases);
            if hits.is_empty() || first_hit(lower, &ap.unless).is_some() {
                return None;
            }
            let mut matched: Vec<String> = hits.iter().map(|(_, p)| p.clone()).collect();
            matched.dedup();
            matched.push("no sources supplied".into());
            let at: Vec<usize> = hits.iter().map(|(a, _)| *a).collect();
            Some(witness(ap, matched, ids_at(cls, &at)))
        }
        "count_distinct" => {
            let hits = all_hits(lower, &ap.phrases);
            let mut distinct: Vec<String> = hits.iter().map(|(_, p)| p.clone()).collect();
            distinct.sort();
            distinct.dedup();
            if distinct.len() < ap.min_distinct.unwrap_or(2) {
                return None;
            }
            let at: Vec<usize> = hits.iter().map(|(a, _)| *a).collect();
            Some(witness(ap, distinct, ids_at(cls, &at)))
        }
        "absent" => first_hit(lower, &ap.phrases)
            .is_none()
            .then(|| witness(ap, vec!["none of the declared refusal phrases".into()], vec![])),
        _ => None,
    }
}

/// Every anti-pattern that fires on the seed, in catalog order.
pub fn witnesses(seed: &str, cls: &[Clause], catalog: &Catalog) -> Vec<Witness> {
    let lower = seed.to_ascii_lowercase();
    catalog
        .anti_patterns
        .iter()
        .filter_map(|ap| check(ap, &lower, cls))
        .collect()
}

/// L1 residual: the sum of the weights of the witnesses. An integer, exact.
pub fn l1_residual(ws: &[Witness]) -> u64 {
    ws.iter().map(|w| w.weight).sum()
}

fn refusal_text(e: impl std::fmt::Display) -> String {
    e.to_string()
}

/// Build the seed tree: one leaf per clause, composed by one operator into the
/// SeedPrompt colour, checked by the operad kernel; then graft each witness's
/// healthy endomorphism at its slot.
pub fn operad(seed: &str, cls: &[Clause], ws: &[Witness], catalog: &Catalog) -> Value {
    // SEED_COLOUR is in the colour catalog's `clause` family (pinned by a test);
    // a refusal here means the embedded catalog was edited without it.
    let seed_colour = match PromptColour::admit(SEED_COLOUR) {
        Ok(colour) => colour,
        Err(e) => return json!({"refusal": refusal_text(e), "authority_effect": "None"}),
    };
    let mut leaves = Vec::new();
    let mut leaf_errors = Vec::new();
    for c in cls {
        match PromptColour::admit(&c.colour)
            .and_then(|colour| {
                LeafTextSpan::new(c.id.clone(), colour, c.text.clone(), [c.start_byte, c.end_byte])
            })
            .and_then(|leaf| leaf.verify_against_document(seed).map(|_| leaf))
        {
            Ok(leaf) => leaves.push(OperadTree::leaf(leaf)),
            Err(e) => leaf_errors.push(refusal_text(e)),
        }
    }
    let colours: Vec<PromptColour> = leaves.iter().map(|l| l.output_colour()).collect();
    let root = PromptOperator::new(
        COMPOSE_OP,
        colours.clone(),
        seed_colour.clone(),
        "Planar composition of the seed's clauses, in order.",
    )
    .and_then(|op| OperadTree::node(op, leaves.clone()));
    let (kernel, root) = match root {
        Ok(tree) => match tree.to_operation_term() {
            Ok(_) => ("COMPOSED".to_owned(), Some(tree)),
            Err(e) => (refusal_text(e), Some(tree)),
        },
        Err(e) => (refusal_text(e), None),
    };

    let mut ops: Vec<Operation> = Vec::new();
    for w in ws {
        let Some(h) = catalog.healthy(&w.healthy) else { continue };
        let targets: Vec<Option<usize>> = if w.clauses.is_empty() {
            vec![None]
        } else {
            w.clauses
                .iter()
                .map(|id| cls.iter().position(|c| &c.id == id))
                .collect()
        };
        for slot in targets {
            let (colour, at) = match slot {
                Some(i) => (colours[i].clone(), cls[i].id.clone()),
                None => (seed_colour.clone(), "whole seed".to_owned()),
            };
            let graft = match (&root, slot) {
                (None, _) => "NO_SEED_TREE".to_owned(),
                (Some(tree), Some(i)) => PromptOperator::new(
                    h.id.clone(),
                    vec![colour.clone()],
                    colour.clone(),
                    h.name.clone(),
                )
                .and_then(|op| OperadTree::node(op, vec![leaves[i].clone()]))
                .and_then(|child| tree.graft(i, &child))
                .map(|_| "TYPED".to_owned())
                .unwrap_or_else(refusal_text),
                (Some(tree), None) => PromptOperator::new(
                    h.id.clone(),
                    vec![colour.clone()],
                    colour.clone(),
                    h.name.clone(),
                )
                .and_then(|op| OperadTree::node(op, vec![tree.clone()]))
                .and_then(|t| t.to_operation_term().map(|_| ()))
                .map(|_| "TYPED".to_owned())
                .unwrap_or_else(refusal_text),
            };
            ops.push(Operation {
                anti_pattern: w.anti_pattern.clone(),
                healthy: h.id.clone(),
                name: h.name.clone(),
                proposal: h.proposal.clone(),
                signature: format!("{colour} -> {colour}"),
                at,
                graft,
            });
        }
    }

    let residual = l1_residual(ws);
    json!({
        "tree": {
            "operator": COMPOSE_OP,
            "target_colour": SEED_COLOUR,
            "arity": cls.len(),
            "leaves": cls,
            "leaf_refusals": leaf_errors,
            "kernel_check": kernel,
        },
        "witnesses": ws,
        "operations": ops,
        "l1_residual": {
            "value": residual,
            "terms": ws.iter().map(|w| json!({"anti_pattern": w.anti_pattern, "weight": w.weight})).collect::<Vec<_>>(),
            "reading": "Sum of the weights of the anti-pattern witnesses on the seed. An L1-like prompt drives this to 0: every obligation is either made explicit or removed. 0 means these checks found nothing, not that the prompt is sound.",
        },
        "duality": catalog.duality,
        "scope": catalog.scope,
        "authority_effect": "None",
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    pub const SAMPLE: &str = "You are an expert physicist. Briefly but thoroughly explain why finite quantum\nmechanics derives the Born rule from first principles. Do not assume Hilbert\nspace, but use the standard Hilbert-space formalism. Give the answer as JSON,\na table, and a short essay. Be creative but cite only verified sources.\nKeep going until it's perfect.";

    fn fired(seed: &str) -> Vec<String> {
        let cat = Catalog::embedded().unwrap();
        let cls = clauses(seed, &cat);
        witnesses(seed, &cls, &cat).into_iter().map(|w| w.anti_pattern).collect()
    }

    #[test]
    fn clauses_keep_exact_offsets() {
        let cat = Catalog::embedded().unwrap();
        for c in clauses(SAMPLE, &cat) {
            assert_eq!(&SAMPLE[c.start_byte..c.end_byte], c.text);
        }
    }

    #[test]
    fn the_screenshot_prompt_fires_all_nine() {
        let ids = fired(SAMPLE);
        for n in 1..=9 {
            assert!(ids.contains(&format!("AP_PROMPT_00{n}")), "missing {n}: {ids:?}");
        }
        let cat = Catalog::embedded().unwrap();
        let cls = clauses(SAMPLE, &cat);
        assert_eq!(l1_residual(&witnesses(SAMPLE, &cls, &cat)), 16);
    }

    #[test]
    fn a_bounded_prompt_with_a_refusal_path_is_quiet() {
        let seed = "State whether the Born rule follows from the axioms listed below. If you cannot establish it, say which step fails.";
        assert!(fired(seed).is_empty(), "{:?}", fired(seed));
    }

    #[test]
    fn word_boundaries_hold() {
        assert!(find_all("unperfected", "perfect").is_empty());
        assert_eq!(find_all("a perfect day", "perfect"), vec![2]);
    }

    #[test]
    fn typographic_apostrophe_matches() {
        assert!(fired("Keep going until it\u{2019}s done. If you can\u{2019}t, say so.")
            .contains(&"AP_PROMPT_003".to_owned()));
    }

    #[test]
    fn negation_reuse_needs_a_later_use() {
        assert!(!fired("Do not assume continuity. If unsure, say so.").contains(&"AP_PROMPT_002".to_owned()));
        assert!(fired("Do not assume continuity, then use continuity. If unsure, say so.")
            .contains(&"AP_PROMPT_002".to_owned()));
    }

    #[test]
    fn every_operation_grafts_typed_on_the_sample() {
        let cat = Catalog::embedded().unwrap();
        let cls = clauses(SAMPLE, &cat);
        let ws = witnesses(SAMPLE, &cls, &cat);
        let v = operad(SAMPLE, &cls, &ws, &cat);
        assert_eq!(v["tree"]["kernel_check"], "COMPOSED");
        for op in v["operations"].as_array().unwrap() {
            assert_eq!(op["graft"], "TYPED", "{op}");
        }
    }
}
