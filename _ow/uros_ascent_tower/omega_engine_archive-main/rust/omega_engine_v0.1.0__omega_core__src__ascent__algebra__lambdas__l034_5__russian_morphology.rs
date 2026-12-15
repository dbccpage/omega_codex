//! # L034_5 — Russian Language Morphology
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: PDA / Morphological Automata
//! substrate: Rust
//!
//! # Problem 17: Six-Case Declension PDA
//! Build a PDA that accepts noun-preposition-case agreement sequences
//! in Russian. Each preposition governs a specific case:
//!   в + Prep (location) / в + Acc (direction)
//!   на + Prep / на + Acc
//!   с + Gen (from) / с + Instr (with)
//!   к + Dat (toward)
//!   о + Prep (about)
//!
//! # Problem 18: Aspect Pair Morphism
//! Model Russian verbal aspect as a functorial mapping between
//! imperfective and perfective categories. The aspect morphism
//! preserves argument structure but transforms temporal semantics.
//!
//! # Problem 19: Fleeting Vowel Automaton
//! Build a finite transducer that handles the "беглый гласный"
//! (fleeting vowel) phenomenon: отец → отца, день → дня, etc.
//!
//! # Problem 20: Animacy Distinction in Accusative
//! Model the animate/inanimate accusative distinction as a fiber
//! over the gender category: for masculine singular, animate Acc = Gen
//! while inanimate Acc = Nom. This is a non-trivial sheaf condition.
//!
//! Tower bridges:
//!   down → L051 (formal languages: PDA, DFA)
//!   down → L050 (Cyrillic Fisher: Russian alphabet, unigram analysis)
//!   down → L034 (syntax trees: well-formedness checks)
//!   up   → L034_1 (comp-ling: evaluation of Russian NLP systems)

use std::collections::BTreeMap;

// ═══════════════════════════════════════════════════════════════════
// Problem 17: Russian Case System
// ═══════════════════════════════════════════════════════════════════

/// The six grammatical cases of Russian.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Case {
    /// Именительный (Nominative): subject
    Nom,
    /// Родительный (Genitive): possession, absence, partitive
    Gen,
    /// Дательный (Dative): indirect object, direction
    Dat,
    /// Винительный (Accusative): direct object, direction
    Acc,
    /// Творительный (Instrumental): instrument, accompaniment
    Instr,
    /// Предложный (Prepositional): location, topic
    Prep,
}

/// Russian grammatical gender.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Gender {
    /// Мужской род (Masculine)
    Masc,
    /// Женский род (Feminine)
    Fem,
    /// Средний род (Neuter)
    Neut,
}

/// Russian grammatical number.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Number {
    Singular,
    Plural,
}

/// Animacy distinction (relevant for accusative case).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Animacy {
    Animate,
    Inanimate,
}

/// A Russian preposition with its case governance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Preposition {
    /// The preposition text.
    pub text: String,
    /// Cases this preposition can govern (some govern multiple).
    pub governed_cases: Vec<(Case, String)>, // (case, semantic_role)
}

/// Build the standard Russian preposition-case governance table.
pub fn preposition_governance() -> Vec<Preposition> {
    vec![
        Preposition {
            text: "в".into(),
            governed_cases: vec![
                (Case::Prep, "location".into()),
                (Case::Acc, "direction".into()),
            ],
        },
        Preposition {
            text: "на".into(),
            governed_cases: vec![
                (Case::Prep, "surface_location".into()),
                (Case::Acc, "surface_direction".into()),
            ],
        },
        Preposition {
            text: "с".into(),
            governed_cases: vec![(Case::Gen, "from".into()), (Case::Instr, "with".into())],
        },
        Preposition {
            text: "к".into(),
            governed_cases: vec![(Case::Dat, "toward".into())],
        },
        Preposition {
            text: "о".into(),
            governed_cases: vec![(Case::Prep, "about".into())],
        },
        Preposition {
            text: "из".into(),
            governed_cases: vec![(Case::Gen, "out_of".into())],
        },
        Preposition {
            text: "без".into(),
            governed_cases: vec![(Case::Gen, "without".into())],
        },
        Preposition {
            text: "для".into(),
            governed_cases: vec![(Case::Gen, "for".into())],
        },
        Preposition {
            text: "по".into(),
            governed_cases: vec![(Case::Dat, "along".into()), (Case::Acc, "up_to".into())],
        },
    ]
}

/// Check if a preposition-case combination is grammatically valid.
pub fn is_valid_prep_case(prep: &str, case: Case) -> bool {
    preposition_governance()
        .iter()
        .any(|p| p.text == prep && p.governed_cases.iter().any(|(c, _)| *c == case))
}

// ═══════════════════════════════════════════════════════════════════
// Problem 18: Aspect Pair Morphism
// ═══════════════════════════════════════════════════════════════════

/// Russian verbal aspect.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aspect {
    /// Несовершенный вид (Imperfective): ongoing, habitual, repeated
    Imperfective,
    /// Совершенный вид (Perfective): completed, single, bounded
    Perfective,
}

/// A Russian verb with its aspect and conjugation information.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RussianVerb {
    /// Infinitive form.
    pub infinitive: String,
    /// Aspect (imperfective or perfective).
    pub aspect: Aspect,
    /// Aspect partner (if exists).
    pub aspect_partner: Option<String>,
    /// Argument structure: list of required cases for arguments.
    pub argument_cases: Vec<Case>,
}

/// An aspect pair: imperfective ↔ perfective correspondence.
///
/// This is a morphism in the verb category that preserves argument
/// structure but transforms temporal semantics.
#[derive(Debug, Clone)]
pub struct AspectPair {
    pub imperfective: RussianVerb,
    pub perfective: RussianVerb,
    /// Morphological pattern: how the perfective is formed.
    pub formation: AspectFormation,
}

/// How a perfective verb is formed from its imperfective partner.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AspectFormation {
    /// Prefix addition: писать → написать
    Prefixation,
    /// Suffix change: решать → решить
    Suffixation,
    /// Suppletion (different root): говорить → сказать
    Suppletion,
    /// Stress shift: разрéзать → разрезáть (impf) vs разрéзать (pf)
    StressShift,
}

impl AspectPair {
    /// Verify that the aspect morphism preserves argument structure.
    ///
    /// The functor Asp: VerbImpf → VerbPf must satisfy:
    ///   args(Asp(v)) = args(v) for all verbs v.
    pub fn preserves_argument_structure(&self) -> bool {
        self.imperfective.argument_cases == self.perfective.argument_cases
    }
}

/// Build standard Russian aspect pairs.
pub fn standard_aspect_pairs() -> Vec<AspectPair> {
    vec![
        AspectPair {
            imperfective: RussianVerb {
                infinitive: "писать".into(),
                aspect: Aspect::Imperfective,
                aspect_partner: Some("написать".into()),
                argument_cases: vec![Case::Acc], // transitive: Acc object
            },
            perfective: RussianVerb {
                infinitive: "написать".into(),
                aspect: Aspect::Perfective,
                aspect_partner: Some("писать".into()),
                argument_cases: vec![Case::Acc],
            },
            formation: AspectFormation::Prefixation,
        },
        AspectPair {
            imperfective: RussianVerb {
                infinitive: "решать".into(),
                aspect: Aspect::Imperfective,
                aspect_partner: Some("решить".into()),
                argument_cases: vec![Case::Acc],
            },
            perfective: RussianVerb {
                infinitive: "решить".into(),
                aspect: Aspect::Perfective,
                aspect_partner: Some("решать".into()),
                argument_cases: vec![Case::Acc],
            },
            formation: AspectFormation::Suffixation,
        },
        AspectPair {
            imperfective: RussianVerb {
                infinitive: "говорить".into(),
                aspect: Aspect::Imperfective,
                aspect_partner: Some("сказать".into()),
                argument_cases: vec![Case::Acc, Case::Dat], // say smth (Acc) to smn (Dat)
            },
            perfective: RussianVerb {
                infinitive: "сказать".into(),
                aspect: Aspect::Perfective,
                aspect_partner: Some("говорить".into()),
                argument_cases: vec![Case::Acc, Case::Dat],
            },
            formation: AspectFormation::Suppletion,
        },
    ]
}

// ═══════════════════════════════════════════════════════════════════
// Problem 19: Fleeting Vowel
// ═══════════════════════════════════════════════════════════════════

/// A fleeting vowel rule: the vowel that disappears in certain case forms.
///
/// Examples:
///   отец (Nom) → отца (Gen): е disappears
///   день (Nom) → дня (Gen): е disappears
///   сон (Nom) → сна (Gen): о disappears
///   рот (Nom) → рта (Gen): о disappears
#[derive(Debug, Clone)]
pub struct FleetingVowelEntry {
    /// Nominative form.
    pub nominative: String,
    /// Genitive form (with vowel removed).
    pub genitive: String,
    /// The fleeting vowel character.
    pub vowel: char,
    /// Position of the vowel in the nominative stem (0-indexed from end of stem).
    pub position_from_end: usize,
}

/// Apply fleeting vowel deletion to produce the oblique stem.
///
/// This is a finite transducer: it reads the nominative form and
/// outputs the oblique stem by removing the penultimate vowel.
pub fn apply_fleeting_vowel(nom: &str, vowel_pos_from_end: usize) -> String {
    let chars: Vec<char> = nom.chars().collect();
    let n = chars.len();
    match n > vowel_pos_from_end {
        true => {
            let remove_idx = n - 1 - vowel_pos_from_end;
            chars
                .iter()
                .enumerate()
                .filter(|&(i, _)| i != remove_idx)
                .map(|(_, &c)| c)
                .collect()
        }
        false => nom.to_string(),
    }
}

/// Standard fleeting vowel entries.
pub fn fleeting_vowel_entries() -> Vec<FleetingVowelEntry> {
    vec![
        FleetingVowelEntry {
            nominative: "отец".into(),
            genitive: "отца".into(),
            vowel: 'е',
            position_from_end: 1,
        },
        FleetingVowelEntry {
            nominative: "день".into(),
            genitive: "дня".into(),
            vowel: 'е',
            position_from_end: 1,
        },
        FleetingVowelEntry {
            nominative: "сон".into(),
            genitive: "сна".into(),
            vowel: 'о',
            position_from_end: 1,
        },
    ]
}

// ═══════════════════════════════════════════════════════════════════
// Problem 20: Animacy Distinction in Accusative
// ═══════════════════════════════════════════════════════════════════

/// Noun declension entry: a specific noun with its morphological properties.
#[derive(Debug, Clone)]
pub struct NounEntry {
    /// Dictionary form (Nominative singular).
    pub nominative: String,
    /// Gender.
    pub gender: Gender,
    /// Animacy.
    pub animacy: Animacy,
    /// Declension class (1, 2, or 3).
    pub declension: u8,
}

/// Determine which case form the accusative takes for a given noun.
///
/// This is the animacy sheaf condition:
///   Masc singular: animate Acc = Gen, inanimate Acc = Nom
///   Fem singular: Acc has its own form (not relevant here)
///   Neuter singular: Acc = Nom always
///   Plural: animate Acc = Gen, inanimate Acc = Nom
pub fn accusative_form_equals(noun: &NounEntry, number: Number) -> Case {
    match (noun.gender, noun.animacy, number) {
        // Masculine singular: the critical distinction
        (Gender::Masc, Animacy::Animate, Number::Singular) => Case::Gen,
        (Gender::Masc, Animacy::Inanimate, Number::Singular) => Case::Nom,
        // Neuter singular: always Nom-like
        (Gender::Neut, _, Number::Singular) => Case::Nom,
        // Feminine singular: has its own form (simplified: Nom-like here)
        (Gender::Fem, _, Number::Singular) => Case::Nom,
        // Plural: animate Acc = Gen for all genders
        (_, Animacy::Animate, Number::Plural) => Case::Gen,
        (_, Animacy::Inanimate, Number::Plural) => Case::Nom,
    }
}

/// Declension table: maps (gender, case, number) → ending.
///
/// Simplified first-declension (masculine hard stem, e.g., стол, дом).
pub fn masc_hard_declension() -> BTreeMap<(Case, Number), &'static str> {
    [
        ((Case::Nom, Number::Singular), ""),
        ((Case::Gen, Number::Singular), "а"),
        ((Case::Dat, Number::Singular), "у"),
        ((Case::Acc, Number::Singular), ""), // inanimate: = Nom; animate: = Gen
        ((Case::Instr, Number::Singular), "ом"),
        ((Case::Prep, Number::Singular), "е"),
        ((Case::Nom, Number::Plural), "ы"),
        ((Case::Gen, Number::Plural), "ов"),
        ((Case::Dat, Number::Plural), "ам"),
        ((Case::Acc, Number::Plural), "ы"), // inanimate: = Nom; animate: = Gen
        ((Case::Instr, Number::Plural), "ами"),
        ((Case::Prep, Number::Plural), "ах"),
    ]
    .into_iter()
    .collect()
}

/// Get the correct accusative ending for a masculine hard-stem noun.
pub fn masc_accusative_ending(animacy: Animacy, number: Number) -> &'static str {
    let table = masc_hard_declension();
    match (animacy, number) {
        (Animacy::Animate, Number::Singular) => table.get(&(Case::Gen, Number::Singular)).unwrap(),
        (Animacy::Inanimate, Number::Singular) => {
            table.get(&(Case::Nom, Number::Singular)).unwrap()
        }
        (Animacy::Animate, Number::Plural) => table.get(&(Case::Gen, Number::Plural)).unwrap(),
        (Animacy::Inanimate, Number::Plural) => table.get(&(Case::Nom, Number::Plural)).unwrap(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // ═══ Problem 17: Case Governance ═══

    #[test]
    fn test_preposition_v_prep_location() {
        assert!(
            is_valid_prep_case("в", Case::Prep),
            "в + Prep (location) must be valid: 'в доме' (in the house)"
        );
    }

    #[test]
    fn test_preposition_v_acc_direction() {
        assert!(
            is_valid_prep_case("в", Case::Acc),
            "в + Acc (direction) must be valid: 'в дом' (into the house)"
        );
    }

    #[test]
    fn test_preposition_v_dat_invalid() {
        assert!(
            !is_valid_prep_case("в", Case::Dat),
            "в + Dat is NOT valid in Russian"
        );
    }

    #[test]
    fn test_preposition_s_gen_and_instr() {
        assert!(
            is_valid_prep_case("с", Case::Gen),
            "с + Gen: 'с горы' (from the mountain)"
        );
        assert!(
            is_valid_prep_case("с", Case::Instr),
            "с + Instr: 'с другом' (with a friend)"
        );
        assert!(!is_valid_prep_case("с", Case::Dat), "с + Dat is NOT valid");
    }

    #[test]
    fn test_preposition_k_dat() {
        assert!(
            is_valid_prep_case("к", Case::Dat),
            "к + Dat: 'к дому' (toward the house)"
        );
        assert!(!is_valid_prep_case("к", Case::Acc), "к + Acc is NOT valid");
    }

    #[test]
    fn test_all_six_cases_have_prepositions() {
        let governance = preposition_governance();
        let governed_cases: std::collections::BTreeSet<Case> = governance
            .iter()
            .flat_map(|p| p.governed_cases.iter().map(|(c, _)| *c))
            .collect();

        // Nom is never governed by a preposition in standard Russian
        assert!(
            !governed_cases.contains(&Case::Nom),
            "Nom is not governed by prepositions"
        );
        // All other 5 cases should have at least one preposition
        assert!(governed_cases.contains(&Case::Gen));
        assert!(governed_cases.contains(&Case::Dat));
        assert!(governed_cases.contains(&Case::Acc));
        assert!(governed_cases.contains(&Case::Instr));
        assert!(governed_cases.contains(&Case::Prep));
    }

    // ═══ Problem 18: Aspect Pairs ═══

    #[test]
    fn test_aspect_pairs_preserve_arguments() {
        let pairs = standard_aspect_pairs();
        assert!(
            pairs.iter().all(|p| p.preserves_argument_structure()),
            "All aspect pairs must preserve argument structure"
        );
    }

    #[test]
    fn test_aspect_formation_types() {
        let pairs = standard_aspect_pairs();
        let formations: Vec<AspectFormation> = pairs.iter().map(|p| p.formation).collect();
        assert!(formations.contains(&AspectFormation::Prefixation));
        assert!(formations.contains(&AspectFormation::Suffixation));
        assert!(formations.contains(&AspectFormation::Suppletion));
    }

    #[test]
    fn test_aspect_partner_symmetry() {
        let pairs = standard_aspect_pairs();
        pairs.iter().for_each(|pair| {
            assert_eq!(
                pair.imperfective.aspect_partner.as_deref(),
                Some(pair.perfective.infinitive.as_str()),
                "Imperfective partner should point to perfective"
            );
            assert_eq!(
                pair.perfective.aspect_partner.as_deref(),
                Some(pair.imperfective.infinitive.as_str()),
                "Perfective partner should point to imperfective"
            );
        });
    }

    // ═══ Problem 19: Fleeting Vowel ═══

    #[test]
    fn test_fleeting_vowel_otets() {
        // отец → отц (remove е) + а → отца
        let result = apply_fleeting_vowel("отец", 1);
        assert_eq!(
            result, "отц",
            "Removing fleeting е from отец gives stem отц"
        );
    }

    #[test]
    fn test_fleeting_vowel_son() {
        // сон → сн (remove о)
        let result = apply_fleeting_vowel("сон", 1);
        assert_eq!(result, "сн", "Removing fleeting о from сон gives stem сн");
    }

    #[test]
    fn test_fleeting_vowel_entries_correct() {
        let entries = fleeting_vowel_entries();
        entries.iter().for_each(|entry| {
            let stem = apply_fleeting_vowel(&entry.nominative, entry.position_from_end);
            // The genitive should start with this stem
            assert!(
                entry.genitive.starts_with(&stem),
                "Genitive '{}' should start with fleeting-vowel stem '{}' (from '{}')",
                entry.genitive,
                stem,
                entry.nominative
            );
        });
    }

    // ═══ Problem 20: Animacy Accusative ═══

    #[test]
    fn test_animate_masc_acc_equals_gen() {
        let noun = NounEntry {
            nominative: "студент".into(),
            gender: Gender::Masc,
            animacy: Animacy::Animate,
            declension: 2,
        };
        assert_eq!(
            accusative_form_equals(&noun, Number::Singular),
            Case::Gen,
            "Animate masculine Acc = Gen: 'вижу студента' (not *студент)"
        );
    }

    #[test]
    fn test_inanimate_masc_acc_equals_nom() {
        let noun = NounEntry {
            nominative: "стол".into(),
            gender: Gender::Masc,
            animacy: Animacy::Inanimate,
            declension: 2,
        };
        assert_eq!(
            accusative_form_equals(&noun, Number::Singular),
            Case::Nom,
            "Inanimate masculine Acc = Nom: 'вижу стол' (not *стола)"
        );
    }

    #[test]
    fn test_neuter_acc_always_nom() {
        let animate_neut = NounEntry {
            nominative: "животное".into(),
            gender: Gender::Neut,
            animacy: Animacy::Animate,
            declension: 1,
        };
        // Note: for neuter singular, Acc = Nom regardless of animacy
        assert_eq!(
            accusative_form_equals(&animate_neut, Number::Singular),
            Case::Nom,
            "Neuter singular Acc = Nom"
        );
    }

    #[test]
    fn test_plural_animacy_distinction() {
        let animate = NounEntry {
            nominative: "студент".into(),
            gender: Gender::Masc,
            animacy: Animacy::Animate,
            declension: 2,
        };
        let inanimate = NounEntry {
            nominative: "стол".into(),
            gender: Gender::Masc,
            animacy: Animacy::Inanimate,
            declension: 2,
        };
        assert_eq!(
            accusative_form_equals(&animate, Number::Plural),
            Case::Gen,
            "Animate plural Acc = Gen: 'вижу студентов'"
        );
        assert_eq!(
            accusative_form_equals(&inanimate, Number::Plural),
            Case::Nom,
            "Inanimate plural Acc = Nom: 'вижу столы'"
        );
    }

    #[test]
    fn test_masc_accusative_endings() {
        assert_eq!(
            masc_accusative_ending(Animacy::Animate, Number::Singular),
            "а"
        );
        assert_eq!(
            masc_accusative_ending(Animacy::Inanimate, Number::Singular),
            ""
        );
        assert_eq!(
            masc_accusative_ending(Animacy::Animate, Number::Plural),
            "ов"
        );
        assert_eq!(
            masc_accusative_ending(Animacy::Inanimate, Number::Plural),
            "ы"
        );
    }

    #[test]
    fn test_declension_table_completeness() {
        let table = masc_hard_declension();
        // Should have 12 entries: 6 cases × 2 numbers
        assert_eq!(
            table.len(),
            12,
            "Declension table must cover all 6 cases × 2 numbers"
        );
    }
}
