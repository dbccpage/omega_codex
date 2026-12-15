//! # L034_9 — Russian Phonology: Voicing Assimilation Automaton
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Finite State Transducer
//! substrate: Rust
//!
//! # Problem 31: Voicing Assimilation FST
//! Russian obstruent consonants undergo regressive voicing assimilation:
//! a voiceless consonant becomes voiced before a voiced one, and vice versa.
//!   сделать → [зд']елать (с → з before д)
//!   водка → во[тк]а (д → т before к)
//!   отбросить → о[дб]росить (т → д before б)
//!
//! This is a finite-state transducer: input = orthographic consonant cluster,
//! output = phonetic realization.
//!
//! # Problem 32: Word-Final Devoicing
//! All voiced obstruents are devoiced word-finally in Russian:
//!   хлеб → хле[п], город → горо[т], нож → но[ш], друг → дру[к]
//!
//! This is a morphism from orthographic representation to phonetic
//! representation, applied as a right-boundary condition.
//!
//! # Problem 33: Vowel Reduction (Аканье)
//! Unstressed /o/ reduces to [a] in the syllable before stress (аканье).
//! Unstressed /o/ and /a/ reduce to [ə] (schwa) elsewhere.
//!   молоко → [мəлакó] (stressed last syllable)
//!   хорошо → [хəрашó]
//!   Москва → [маск'вá]
//!
//! Tower bridges:
//!   down → L051 (formal languages: FST, DFA)
//!   down → L034_5 (Russian morphology: stem-ending boundary)
//!   up   → L034_7 (prosody: stress determines reduction)
//!   up   → L050 (information geometry: Cyrillic entropy)

// ═══════════════════════════════════════════════════════════════════
// Core Types
// ═══════════════════════════════════════════════════════════════════

/// Russian consonant phoneme with voicing feature.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Voicing {
    Voiced,
    Voiceless,
    Sonorant, // м, н, л, р — not subject to assimilation
}

/// A consonant pair (voiced ↔ voiceless).
#[derive(Debug, Clone, Copy)]
pub struct ConsonantPair {
    pub voiced: char,
    pub voiceless: char,
}

/// The standard Russian voiced-voiceless pairs.
pub fn consonant_pairs() -> Vec<ConsonantPair> {
    vec![
        ConsonantPair {
            voiced: 'б',
            voiceless: 'п',
        },
        ConsonantPair {
            voiced: 'в',
            voiceless: 'ф',
        },
        ConsonantPair {
            voiced: 'г',
            voiceless: 'к',
        },
        ConsonantPair {
            voiced: 'д',
            voiceless: 'т',
        },
        ConsonantPair {
            voiced: 'ж',
            voiceless: 'ш',
        },
        ConsonantPair {
            voiced: 'з',
            voiceless: 'с',
        },
    ]
}

/// Classify a consonant's voicing.
pub fn classify_voicing(c: char) -> Voicing {
    let voiced: Vec<char> = consonant_pairs().iter().map(|p| p.voiced).collect();
    let voiceless: Vec<char> = consonant_pairs().iter().map(|p| p.voiceless).collect();
    let sonorants = ['м', 'н', 'л', 'р', 'й'];

    match () {
        _ if voiced.contains(&c) => Voicing::Voiced,
        _ if voiceless.contains(&c) => Voicing::Voiceless,
        _ if sonorants.contains(&c) => Voicing::Sonorant,
        _ => Voicing::Sonorant, // vowels and other chars treated as neutral
    }
}

/// Get the voiced counterpart of a voiceless consonant (or vice versa).
pub fn voice_counterpart(c: char) -> Option<char> {
    consonant_pairs().iter().find_map(|pair| match c {
        x if x == pair.voiced => Some(pair.voiceless),
        x if x == pair.voiceless => Some(pair.voiced),
        _ => None,
    })
}

// ═══════════════════════════════════════════════════════════════════
// Problem 31: Voicing Assimilation
// ═══════════════════════════════════════════════════════════════════

/// A phonological rule application.
#[derive(Debug, Clone)]
pub struct AssimilationResult {
    /// Input (orthographic).
    pub input: String,
    /// Output (phonetic).
    pub output: String,
    /// Positions where assimilation occurred.
    pub changes: Vec<(usize, char, char)>, // (position, from, to)
    /// Explanation in Russian.
    pub explanation_ru: String,
}

/// Apply regressive voicing assimilation to a consonant cluster.
///
/// Rules (regressive = right-to-left):
///   Before a voiced obstruent: voiceless → voiced
///   Before a voiceless obstruent: voiced → voiceless
///   Sonorants do not trigger assimilation.
///   Exception: в does not trigger voicing of preceding consonant in standard speech.
pub fn apply_voicing_assimilation(word: &str) -> AssimilationResult {
    let chars: Vec<char> = word.chars().collect();
    let len = chars.len();
    let mut output_chars = chars.clone();
    let mut changes = Vec::new();

    // Process right-to-left: each consonant assimilates to the voicing of the following one
    // We iterate from second-to-last to first
    (0..len.saturating_sub(1)).rev().for_each(|i| {
        let current = output_chars[i];
        let next = output_chars[i + 1];

        let current_voicing = classify_voicing(current);
        let next_voicing = classify_voicing(next);

        // Skip if either is sonorant or non-obstruent
        // Skip в as trigger (it doesn't cause assimilation of preceding consonant)
        let should_assimilate = match (current_voicing, next_voicing) {
            (Voicing::Voiceless, Voicing::Voiced) if next != 'в' => true,
            (Voicing::Voiced, Voicing::Voiceless) => true,
            _ => false,
        };

        match should_assimilate {
            true => {
                voice_counterpart(current).iter().for_each(|&new_c| {
                    output_chars[i] = new_c;
                    changes.push((i, current, new_c));
                });
            }
            false => {}
        }
    });

    let output: String = output_chars.iter().collect();
    let explanation = changes
        .iter()
        .map(|(pos, from, to)| format!("позиция {}: {} → {} (ассимиляция)", pos, from, to))
        .collect::<Vec<_>>()
        .join("; ");

    AssimilationResult {
        input: word.to_string(),
        output,
        changes,
        explanation_ru: match explanation.is_empty() {
            true => "Ассимиляция не произошла.".into(),
            false => explanation,
        },
    }
}

// ═══════════════════════════════════════════════════════════════════
// Problem 32: Word-Final Devoicing
// ═══════════════════════════════════════════════════════════════════

/// A devoicing result.
#[derive(Debug, Clone)]
pub struct DevoicingResult {
    pub input: String,
    pub output: String,
    pub devoiced_char: Option<(char, char)>, // (original, devoiced)
}

/// Apply word-final devoicing.
///
/// All voiced obstruents are devoiced at the end of a word.
///   хлеб → хле[п], город → горо[т], нож → но[ш]
pub fn apply_final_devoicing(word: &str) -> DevoicingResult {
    let chars: Vec<char> = word.chars().collect();
    let last = chars.last().copied();

    let (output, devoiced) = last
        .filter(|&c| classify_voicing(c) == Voicing::Voiced)
        .and_then(|c| voice_counterpart(c).map(|vc| (c, vc)))
        .map(|(orig, devoiced)| {
            let mut out = chars.clone();
            let len = out.len();
            out[len - 1] = devoiced;
            (out.iter().collect::<String>(), Some((orig, devoiced)))
        })
        .unwrap_or_else(|| (word.to_string(), None));

    DevoicingResult {
        input: word.to_string(),
        output,
        devoiced_char: devoiced,
    }
}

/// Standard examples of word-final devoicing for pedagogy.
pub fn devoicing_examples() -> Vec<(&'static str, &'static str, &'static str)> {
    // (word, phonetic, explanation)
    vec![
        ("хлеб", "хле[п]", "б → п в конце слова"),
        ("город", "горо[т]", "д → т в конце слова"),
        ("нож", "но[ш]", "ж → ш в конце слова"),
        ("друг", "дру[к]", "г → к в конце слова"),
        ("глаз", "гла[с]", "з → с в конце слова"),
        ("любовь", "любо[ф']", "в → ф в конце слова"),
        ("мороз", "моро[с]", "з → с в конце слова"),
        ("сад", "са[т]", "д → т в конце слова"),
    ]
}

// ═══════════════════════════════════════════════════════════════════
// Problem 33: Vowel Reduction (Аканье)
// ═══════════════════════════════════════════════════════════════════

/// Vowel reduction position relative to stress.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReductionPosition {
    /// The stressed syllable itself — no reduction
    Stressed,
    /// One syllable before stress (первый предударный) — partial reduction
    PreStress,
    /// All other unstressed positions — full reduction
    Other,
}

/// A vowel reduction example.
#[derive(Debug, Clone)]
pub struct VowelReductionExample {
    /// The word in orthographic form.
    pub orthographic: &'static str,
    /// The word in phonetic transcription.
    pub phonetic: &'static str,
    /// Position of stress (0-indexed syllable).
    pub stress_position: usize,
    /// Total syllable count.
    pub syllable_count: usize,
    /// Explanation in Russian.
    pub explanation_ru: &'static str,
}

/// Standard vowel reduction examples.
pub fn vowel_reduction_examples() -> Vec<VowelReductionExample> {
    vec![
        VowelReductionExample {
            orthographic: "молоко",
            phonetic: "[мəлакó]",
            stress_position: 2,
            syllable_count: 3,
            explanation_ru: "мо- → [мə] (полная редукция, 2 слога до ударения); \
                            -ло- → [ла] (аканье, 1 слог до ударения); \
                            -кó → [кó] (ударный, без редукции)",
        },
        VowelReductionExample {
            orthographic: "хорошо",
            phonetic: "[хəрашó]",
            stress_position: 2,
            syllable_count: 3,
            explanation_ru: "хо- → [хə] (полная редукция); \
                            -ро- → [ра] (аканье); \
                            -шó → [шó] (ударный)",
        },
        VowelReductionExample {
            orthographic: "Москва",
            phonetic: "[маск'вá]",
            stress_position: 1,
            syllable_count: 2,
            explanation_ru: "Мо- → [ма] (аканье, предударный); \
                            -сквá → [ск'вá] (ударный)",
        },
        VowelReductionExample {
            orthographic: "голова",
            phonetic: "[гəлавá]",
            stress_position: 2,
            syllable_count: 3,
            explanation_ru: "го- → [гə] (полная редукция); \
                            -ло- → [ла] (аканье); \
                            -вá → [вá] (ударный)",
        },
        VowelReductionExample {
            orthographic: "водá",
            phonetic: "[вадá]",
            stress_position: 1,
            syllable_count: 2,
            explanation_ru: "во- → [ва] (аканье, предударный); \
                            -дá → [дá] (ударный)",
        },
    ]
}

/// Build the complete phonology report.
pub fn russian_phonology_report() -> String {
    let mut r = String::new();

    r.push_str("═══════════════════════════════════════════════════════════════════\n");
    r.push_str("      РУССКАЯ ФОНОЛОГИЯ: АВТОМАТ АССИМИЛЯЦИИ (L034_9)\n");
    r.push_str("═══════════════════════════════════════════════════════════════════\n\n");

    // Problem 31: Voicing assimilation
    r.push_str("ЗАДАЧА 31: АССИМИЛЯЦИЯ ПО ЗВОНКОСТИ\n");
    r.push_str("─────────────────────────────────────────────────────────────────\n");
    r.push_str("  Правило: озвончение/оглушение перед следующим шумным.\n\n");

    let assimilation_tests = [
        ("сделать", "зделать"),
        ("отбросить", "одбросить"),
        ("водка", "вотка"),
        ("просьба", "прозьба"),
    ];

    assimilation_tests.iter().for_each(|(input, _expected)| {
        let result = apply_voicing_assimilation(input);
        r.push_str(&format!(
            "  {} → {} ({})\n",
            result.input, result.output, result.explanation_ru
        ));
    });

    // Problem 32: Final devoicing
    r.push_str("\nЗАДАЧА 32: ОГЛУШЕНИЕ В КОНЦЕ СЛОВА\n");
    r.push_str("─────────────────────────────────────────────────────────────────\n");
    r.push_str("  Правило: все звонкие шумные оглушаются в конце слова.\n\n");

    devoicing_examples()
        .iter()
        .for_each(|(word, phonetic, explanation)| {
            r.push_str(&format!("  {} → {} ({})\n", word, phonetic, explanation));
        });

    // Problem 33: Vowel reduction
    r.push_str("\nЗАДАЧА 33: РЕДУКЦИЯ ГЛАСНЫХ (АКАНЬЕ)\n");
    r.push_str("─────────────────────────────────────────────────────────────────\n");
    r.push_str("  Правило: безударные о и а редуцируются.\n");
    r.push_str("  • Предударный слог: о → [а] (аканье)\n");
    r.push_str("  • Прочие безударные: о, а → [ə] (шва)\n\n");

    vowel_reduction_examples().iter().for_each(|ex| {
        r.push_str(&format!(
            "  {} → {}\n    {}\n\n",
            ex.orthographic, ex.phonetic, ex.explanation_ru
        ));
    });

    r.push_str("ПЕДАГОГИЧЕСКОЕ ЗАМЕЧАНИЕ:\n");
    r.push_str("  Фонология русского языка организована иерархически:\n");
    r.push_str("  1. Ассимиляция по звонкости — регрессивная (← направление)\n");
    r.push_str("  2. Оглушение — контекстно-зависимое (конец слова)\n");
    r.push_str("  3. Редукция гласных — зависит от позиции ударения\n");
    r.push_str("  Каждое правило — морфизм из орфографической записи в фонетическую.\n");

    r.push_str("\n═══════════════════════════════════════════════════════════════════\n");
    r
}

#[cfg(test)]
mod tests {
    use super::*;

    // ═══ Problem 31: Voicing Assimilation ═══

    #[test]
    fn test_sdelat_voicing() {
        let result = apply_voicing_assimilation("сделать");
        assert!(
            result.output.starts_with("з"),
            "с → з before д in сделать, got: {}",
            result.output
        );
    }

    #[test]
    fn test_vodka_devoicing_cluster() {
        let result = apply_voicing_assimilation("водка");
        // д should devoice to т before к
        assert!(
            result.output.contains("тк"),
            "д → т before к in водка, got: {}",
            result.output
        );
    }

    #[test]
    fn test_otbrosit_voicing() {
        let result = apply_voicing_assimilation("отбросить");
        // т should voice to д before б
        assert!(
            result.output.starts_with("од"),
            "т → д before б in отбросить, got: {}",
            result.output
        );
    }

    #[test]
    fn test_no_assimilation_before_sonorant() {
        // с before м: no assimilation (м is sonorant)
        let result = apply_voicing_assimilation("смотреть");
        assert_eq!(result.changes.len(), 0, "No assimilation before sonorant м");
    }

    // ═══ Problem 32: Final Devoicing ═══

    #[test]
    fn test_final_devoicing_hleb() {
        let result = apply_final_devoicing("хлеб");
        assert_eq!(
            result.devoiced_char,
            Some(('б', 'п')),
            "хлеб: б → п word-finally"
        );
    }

    #[test]
    fn test_final_devoicing_gorod() {
        let result = apply_final_devoicing("город");
        assert_eq!(
            result.devoiced_char,
            Some(('д', 'т')),
            "город: д → т word-finally"
        );
    }

    #[test]
    fn test_final_devoicing_nozh() {
        let result = apply_final_devoicing("нож");
        assert_eq!(
            result.devoiced_char,
            Some(('ж', 'ш')),
            "нож: ж → ш word-finally"
        );
    }

    #[test]
    fn test_no_devoicing_voiceless_final() {
        // стол ends in л (sonorant) — no devoicing
        let result = apply_final_devoicing("стол");
        assert_eq!(
            result.devoiced_char, None,
            "стол: л is sonorant, no devoicing"
        );
    }

    #[test]
    fn test_no_devoicing_vowel_final() {
        let result = apply_final_devoicing("окно");
        assert_eq!(
            result.devoiced_char, None,
            "окно ends in vowel, no devoicing"
        );
    }

    // ═══ Problem 33: Vowel Reduction ═══

    #[test]
    fn test_vowel_reduction_examples_nonempty() {
        let examples = vowel_reduction_examples();
        assert!(
            examples.len() >= 4,
            "Should have multiple vowel reduction examples"
        );
    }

    #[test]
    fn test_moloko_three_syllables() {
        let examples = vowel_reduction_examples();
        let moloko = examples
            .iter()
            .find(|e| e.orthographic == "молоко")
            .unwrap();
        assert_eq!(moloko.syllable_count, 3);
        assert_eq!(
            moloko.stress_position, 2,
            "молоко stressed on last syllable"
        );
    }

    // ═══ General ═══

    #[test]
    fn test_consonant_pairs_complete() {
        let pairs = consonant_pairs();
        assert_eq!(pairs.len(), 6, "Russian has 6 voiced-voiceless pairs");
    }

    #[test]
    fn test_voice_counterpart_roundtrip() {
        consonant_pairs().iter().for_each(|pair| {
            assert_eq!(voice_counterpart(pair.voiced), Some(pair.voiceless));
            assert_eq!(voice_counterpart(pair.voiceless), Some(pair.voiced));
        });
    }

    #[test]
    fn test_report_nonempty() {
        let report = russian_phonology_report();
        assert!(report.contains("АССИМИЛЯЦИЯ"));
        assert!(report.contains("ОГЛУШЕНИЕ"));
        assert!(report.contains("АКАНЬЕ"));
    }
}
