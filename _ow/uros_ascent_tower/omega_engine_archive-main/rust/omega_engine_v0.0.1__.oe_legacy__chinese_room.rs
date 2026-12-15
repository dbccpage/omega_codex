
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SyntacticString(pub String);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Meaning(pub String);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteRule {
    pub input_pattern: String,
    pub output_pattern: String,
}

#[derive(Debug, Clone)]
pub struct ChineseRoom {
    pub rules: Vec<RewriteRule>,
}

#[derive(Debug, Clone)]
pub struct InterpretationFunctor {
    pub mappings: BTreeMap<SyntacticString, Meaning>,
}

#[derive(Debug, Clone)]
pub struct NaturalityVerdict {
    pub preserves_meaning: bool,
    pub meaning_failures: Vec<SyntacticString>,
    pub h1_obstruction: f64,
}

#[derive(Debug, Clone)]
pub struct KanExtensionVerdict {
    pub inclusion_is_dense: bool,
    pub emergent_semantics: bool,
    pub coverage_ratio: f64,
}

impl ChineseRoom {
    pub fn process(&self, input: &SyntacticString) -> SyntacticString {
        self.rules.iter().fold(input.clone(), |acc, rule| {
            SyntacticString(acc.0.replace(&rule.input_pattern, &rule.output_pattern))
        })
    }
}

pub fn verify_naturality(
    room: &ChineseRoom,
    interpretation: &InterpretationFunctor,
    test_strings: &[SyntacticString],
) -> NaturalityVerdict {
    let failures: Vec<SyntacticString> = test_strings
        .iter()
        .filter(|s| {
            let room_output = room.process(s);
            let meaning_of_input = interpretation.mappings.get(s);
            let meaning_of_output = interpretation.mappings.get(&room_output);
            meaning_of_input != meaning_of_output
        })
        .cloned()
        .collect();

    let preserves = failures.is_empty();
    let total = test_strings.len().max(1) as f64;
    let fail_ratio = failures.len() as f64 / total;

    NaturalityVerdict {
        preserves_meaning: preserves,
        meaning_failures: failures,
        h1_obstruction: fail_ratio,
    }
}

pub fn analyze_kan_extension(
    interpretation: &InterpretationFunctor,
    total_semantic_space: usize,
) -> KanExtensionVerdict {
    let covered = interpretation.mappings.len();
    let ratio = covered as f64 / total_semantic_space.max(1) as f64;

    KanExtensionVerdict {
        inclusion_is_dense: ratio > 0.99, // Dense iff nearly all meanings are covered
        emergent_semantics: ratio > 0.99,
        coverage_ratio: ratio,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn setup() -> (ChineseRoom, InterpretationFunctor) {
        let room = ChineseRoom {
            rules: vec![RewriteRule {
                input_pattern: "你好".into(),
                output_pattern: "你好!很高兴认识你".into(),
            }],
        };
        let interp = InterpretationFunctor {
            mappings: [
                (SyntacticString("你好".into()), Meaning("greeting".into())),
                (
                    SyntacticString("你好!很高兴认识你".into()),
                    Meaning("greeting_response".into()),
                ),
            ]
            .into_iter()
            .collect(),
        };
        (room, interp)
    }

    #[test]
    fn test_room_processes_syntactically() {
        let (room, _) = setup();
        let input = SyntacticString("你好".into());
        let output = room.process(&input);
        assert_ne!(output, input, "Room transforms the string");
    }

    #[test]
    fn test_meaning_not_preserved() {
        let (room, interp) = setup();
        let test = vec![SyntacticString("你好".into())];
        let v = verify_naturality(&room, &interp, &test);
        assert!(
            !v.preserves_meaning,
            "Chinese Room does NOT preserve meaning: η is not natural"
        );
        assert!(
            v.h1_obstruction > 0.0,
            "H¹ > 0: syntax-semantics obstruction"
        );
    }

    #[test]
    fn test_kan_extension_sparse() {
        let (_, interp) = setup();
        let v = analyze_kan_extension(&interp, 1000);
        assert!(
            !v.inclusion_is_dense,
            "Sparse interpretation → inclusion not dense → no emergent semantics"
        );
    }

    #[test]
    fn test_kan_extension_dense() {
        let mut mappings = BTreeMap::new();
        (0..100).for_each(|i| {
            mappings.insert(
                SyntacticString(format!("s{}", i)),
                Meaning(format!("m{}", i)),
            );
        });
        let interp = InterpretationFunctor { mappings };
        let v = analyze_kan_extension(&interp, 100);
        assert!(
            v.inclusion_is_dense,
            "Dense inclusion → Kan extension may produce emergent semantics"
        );
    }
}
