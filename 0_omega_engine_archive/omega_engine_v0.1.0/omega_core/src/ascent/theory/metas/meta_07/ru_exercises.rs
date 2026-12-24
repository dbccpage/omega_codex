//! --- yaml
//! title: Russian Grammar and Math Exercise Generator
//! file_name: ru_exercises.rs
//! status: ACTIVE
//! invariance_level: Tier 13
//! logic_system: RU-TEXTBOOK
//! substrate: Rust
//! lambda: L142
//! engine: RU-TEXTBOOK
//! morphism_type: GENERATE
//! ---
//!
//! # L142 - Russian Grammar and Math Exercise Generator
//!
//! Generates dynamic exercises:
//! - Test 44: Russian grammar exercises (noun declension by number/gender/case)
//! - Test 45: Finite field algebra exercises with Cyrillic notation
//!
//! Tower bridges:
//!   down -> l033 (finite fields), l141 (theorem template)
//!   up   -> l151 (UROS verification)

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

// ===========================================================================
// Test 44: Russian Grammar Declension Exercises
// ===========================================================================

/// Russian grammatical case
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Case {
    Nominative,    // Именительный (кто? что?)
    Genitive,      // Родительный (кого? чего?)
    Dative,        // Дательный (кому? чему?)
    Accusative,    // Винительный (кого? что?)
    Instrumental,  // Творительный (кем? чем?)
    Prepositional, // Предложный (о ком? о чём?)
}

impl Case {
    pub fn ru_name(&self) -> &'static str {
        match self {
            Case::Nominative => "именительный",
            Case::Genitive => "родительный",
            Case::Dative => "дательный",
            Case::Accusative => "винительный",
            Case::Instrumental => "творительный",
            Case::Prepositional => "предложный",
        }
    }

    pub fn question(&self) -> &'static str {
        match self {
            Case::Nominative => "кто? что?",
            Case::Genitive => "кого? чего?",
            Case::Dative => "кому? чему?",
            Case::Accusative => "кого? что?",
            Case::Instrumental => "кем? чем?",
            Case::Prepositional => "о ком? о чём?",
        }
    }
}

/// Russian grammatical number
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Number {
    Singular, // Единственное число
    Plural,   // Множественное число
}

impl Number {
    pub fn ru_name(&self) -> &'static str {
        match self {
            Number::Singular => "единственное",
            Number::Plural => "множественное",
        }
    }
}

/// Russian grammatical gender
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Gender {
    Masculine, // Мужской род
    Feminine,  // Женский род
    Neuter,    // Средний род
}

impl Gender {
    pub fn ru_name(&self) -> &'static str {
        match self {
            Gender::Masculine => "мужской",
            Gender::Feminine => "женский",
            Gender::Neuter => "средний",
        }
    }
}

/// A Russian noun with its declension table
#[derive(Debug, Clone)]
pub struct DeclensionTable {
    pub nominative: String,
    pub gender: Gender,
    pub forms: HashMap<(Number, Case), String>,
}

/// Russian grammar exercise
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GrammarExercise {
    pub prompt_ru: String,
    pub base_word: String,
    pub target_case: Case,
    pub target_number: Number,
    pub correct_answer: String,
    pub context_phrase: String,
}

/// Build declension tables for common nouns
pub fn build_declension_tables() -> Vec<DeclensionTable> {
    let mut tables = Vec::new();

    // книга (book) - feminine, first declension
    let mut kniga_forms = HashMap::new();
    kniga_forms.insert((Number::Singular, Case::Nominative), "книга".to_string());
    kniga_forms.insert((Number::Singular, Case::Genitive), "книги".to_string());
    kniga_forms.insert((Number::Singular, Case::Dative), "книге".to_string());
    kniga_forms.insert((Number::Singular, Case::Accusative), "книгу".to_string());
    kniga_forms.insert((Number::Singular, Case::Instrumental), "книгой".to_string());
    kniga_forms.insert((Number::Singular, Case::Prepositional), "книге".to_string());
    kniga_forms.insert((Number::Plural, Case::Nominative), "книги".to_string());
    kniga_forms.insert((Number::Plural, Case::Genitive), "книг".to_string());
    kniga_forms.insert((Number::Plural, Case::Dative), "книгам".to_string());
    kniga_forms.insert((Number::Plural, Case::Accusative), "книги".to_string());
    kniga_forms.insert((Number::Plural, Case::Instrumental), "книгами".to_string());
    kniga_forms.insert((Number::Plural, Case::Prepositional), "книгах".to_string());
    tables.push(DeclensionTable {
        nominative: "книга".to_string(),
        gender: Gender::Feminine,
        forms: kniga_forms,
    });

    // стол (table) - masculine, second declension
    let mut stol_forms = HashMap::new();
    stol_forms.insert((Number::Singular, Case::Nominative), "стол".to_string());
    stol_forms.insert((Number::Singular, Case::Genitive), "стола".to_string());
    stol_forms.insert((Number::Singular, Case::Dative), "столу".to_string());
    stol_forms.insert((Number::Singular, Case::Accusative), "стол".to_string());
    stol_forms.insert((Number::Singular, Case::Instrumental), "столом".to_string());
    stol_forms.insert((Number::Singular, Case::Prepositional), "столе".to_string());
    stol_forms.insert((Number::Plural, Case::Nominative), "столы".to_string());
    stol_forms.insert((Number::Plural, Case::Genitive), "столов".to_string());
    stol_forms.insert((Number::Plural, Case::Dative), "столам".to_string());
    stol_forms.insert((Number::Plural, Case::Accusative), "столы".to_string());
    stol_forms.insert((Number::Plural, Case::Instrumental), "столами".to_string());
    stol_forms.insert((Number::Plural, Case::Prepositional), "столах".to_string());
    tables.push(DeclensionTable {
        nominative: "стол".to_string(),
        gender: Gender::Masculine,
        forms: stol_forms,
    });

    // окно (window) - neuter, second declension
    let mut okno_forms = HashMap::new();
    okno_forms.insert((Number::Singular, Case::Nominative), "окно".to_string());
    okno_forms.insert((Number::Singular, Case::Genitive), "окна".to_string());
    okno_forms.insert((Number::Singular, Case::Dative), "окну".to_string());
    okno_forms.insert((Number::Singular, Case::Accusative), "окно".to_string());
    okno_forms.insert((Number::Singular, Case::Instrumental), "окном".to_string());
    okno_forms.insert((Number::Singular, Case::Prepositional), "окне".to_string());
    okno_forms.insert((Number::Plural, Case::Nominative), "окна".to_string());
    okno_forms.insert((Number::Plural, Case::Genitive), "окон".to_string());
    okno_forms.insert((Number::Plural, Case::Dative), "окнам".to_string());
    okno_forms.insert((Number::Plural, Case::Accusative), "окна".to_string());
    okno_forms.insert((Number::Plural, Case::Instrumental), "окнами".to_string());
    okno_forms.insert((Number::Plural, Case::Prepositional), "окнах".to_string());
    tables.push(DeclensionTable {
        nominative: "окно".to_string(),
        gender: Gender::Neuter,
        forms: okno_forms,
    });

    // студент (student) - masculine, second declension (animate)
    let mut student_forms = HashMap::new();
    student_forms.insert((Number::Singular, Case::Nominative), "студент".to_string());
    student_forms.insert((Number::Singular, Case::Genitive), "студента".to_string());
    student_forms.insert((Number::Singular, Case::Dative), "студенту".to_string());
    student_forms.insert((Number::Singular, Case::Accusative), "студента".to_string()); // animate!
    student_forms.insert(
        (Number::Singular, Case::Instrumental),
        "студентом".to_string(),
    );
    student_forms.insert(
        (Number::Singular, Case::Prepositional),
        "студенте".to_string(),
    );
    student_forms.insert((Number::Plural, Case::Nominative), "студенты".to_string());
    student_forms.insert((Number::Plural, Case::Genitive), "студентов".to_string());
    student_forms.insert((Number::Plural, Case::Dative), "студентам".to_string());
    student_forms.insert((Number::Plural, Case::Accusative), "студентов".to_string()); // animate!
    student_forms.insert(
        (Number::Plural, Case::Instrumental),
        "студентами".to_string(),
    );
    student_forms.insert(
        (Number::Plural, Case::Prepositional),
        "студентах".to_string(),
    );
    tables.push(DeclensionTable {
        nominative: "студент".to_string(),
        gender: Gender::Masculine,
        forms: student_forms,
    });

    tables
}

/// Context phrase templates that require specific cases
pub fn context_templates() -> Vec<(Case, &'static str)> {
    vec![
        (Case::Genitive, "У меня нет ___."),
        (Case::Genitive, "Около ___ стоит дерево."),
        (Case::Dative, "Я дал ___ подарок."),
        (Case::Dative, "Мы идём к ___."),
        (Case::Accusative, "Я вижу ___."),
        (Case::Accusative, "Студент читает ___."),
        (Case::Instrumental, "Я пишу ___."),
        (Case::Instrumental, "Мы работаем с ___."),
        (Case::Prepositional, "Мы говорим о ___."),
        (Case::Prepositional, "Картина висит на ___."),
    ]
}

/// Generate Russian grammar exercises
pub fn generate_grammar_exercises(seed: u64, count: usize) -> Vec<GrammarExercise> {
    let tables = build_declension_tables();
    let contexts = context_templates();
    let mut exercises = Vec::new();
    let mut rng = seed;

    let numbers = [Number::Singular, Number::Plural];

    {
        let mut __iter = (0..count).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    // Pseudo-random selection
                    rng = rng
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(i as u64 + 1);
                    let table_idx = (rng >> 33) as usize % tables.len();
                    let table = &tables[table_idx];

                    rng = rng
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(i as u64 + 2);
                    let ctx_idx = (rng >> 33) as usize % contexts.len();
                    let (target_case, template) = contexts[ctx_idx];

                    rng = rng
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(i as u64 + 3);
                    let num_idx = (rng >> 33) as usize % 2;
                    let target_number = numbers[num_idx];

                    let correct_answer = table
                        .forms
                        .get(&(target_number, target_case))
                        .cloned()
                        .unwrap_or_else(|| table.nominative.clone());

                    let context_phrase = template.replace("___", &format!("({})", correct_answer));

                    let prompt_ru = format!(
                        "Поставьте слово «{}» в {} падеж, {} число.",
                        table.nominative,
                        target_case.ru_name(),
                        target_number.ru_name()
                    );

                    exercises.push(GrammarExercise {
                        prompt_ru,
                        base_word: table.nominative.clone(),
                        target_case,
                        target_number,
                        correct_answer,
                        context_phrase,
                    });
                }
                None => break,
            }
        }
    }

    exercises
}

/// Test 44: Generate Russian grammar declension exercises
pub fn test_44_grammar_exercises() -> (Vec<GrammarExercise>, String) {
    let exercises = generate_grammar_exercises(42, 5);

    let mut report = String::new();
    report.push_str("═══════════════════════════════════════════════════════════════\n");
    report.push_str("     ТЕСТ 44: ГЕНЕРАТОР УПРАЖНЕНИЙ — СКЛОНЕНИЕ (RU-TEXTBOOK L142)\n");
    report.push_str("═══════════════════════════════════════════════════════════════\n\n");

    {
        let mut __iter = (exercises.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, ex)) => {
                    report.push_str(&format!("Упражнение {}:\n", i + 1));
                    report.push_str(&format!("  Задание: {}\n", ex.prompt_ru));
                    report.push_str(&format!("  Ответ: {}\n", ex.correct_answer));
                    report.push_str(&format!("  Контекст: {}\n\n", ex.context_phrase));
                }
                None => break,
            }
        }
    }

    report.push_str("═══════════════════════════════════════════════════════════════\n");

    (exercises, report)
}

// ===========================================================================
// Test 45: Finite Field Algebra Exercises (Cyrillic)
// ===========================================================================

/// Finite field element
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GF(pub u32, pub u32); // (value, modulus q)

impl GF {
    pub fn new(val: u32, q: u32) -> Self {
        GF(val % q, q)
    }

    pub fn add(&self, other: &GF) -> GF {
        assert_eq!(self.1, other.1, "Field modulus mismatch");
        GF::new(self.0 + other.0, self.1)
    }

    pub fn mul(&self, other: &GF) -> GF {
        assert_eq!(self.1, other.1, "Field modulus mismatch");
        GF::new(self.0 * other.0, self.1)
    }

    pub fn neg(&self) -> GF {
        GF::new(self.1 - (self.0 % self.1), self.1)
    }

    /// Multiplicative inverse via extended Euclidean algorithm
    pub fn inv(&self) -> Option<GF> {
        if self.0 == 0 {
            return None;
        }
        // Extended Euclidean algorithm
        let (mut old_r, mut r) = (self.1 as i64, self.0 as i64);
        let (mut old_t, mut t) = (0i64, 1i64);

        loop {
            if !(r != 0) {
                break;
            }
            {
                let quotient = old_r / r;
                (old_r, r) = (r, old_r - quotient * r);
                (old_t, t) = (t, old_t - quotient * t);
            }
        }

        if old_r != 1 {
            return None; // Not invertible (shouldn't happen in prime field)
        }

        let inv = ((old_t % self.1 as i64) + self.1 as i64) % self.1 as i64;
        Some(GF::new(inv as u32, self.1))
    }
}

/// Finite field exercise in Cyrillic
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FiniteFieldExercise {
    pub prompt_ru: String,
    pub field_q: u32,
    pub operation: String,
    pub operand_a: u32,
    pub operand_b: Option<u32>,
    pub correct_answer: u32,
    pub explanation_ru: String,
}

/// Generate finite field algebra exercises with Cyrillic notation
pub fn generate_finite_field_exercises(
    q: u32,
    seed: u64,
    count: usize,
) -> Vec<FiniteFieldExercise> {
    let mut exercises = Vec::new();
    let mut rng = seed;

    let operations = ["сложение", "умножение", "вычитание", "обратный"];

    {
        let mut __iter = (0..count).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    rng = rng
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(i as u64 + 1);
                    let op_idx = (rng >> 33) as usize % operations.len();
                    let op = operations[op_idx];

                    rng = rng
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(i as u64 + 2);
                    let a = ((rng >> 33) as u32 % (q - 1)) + 1; // 1 to q-1

                    rng = rng
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(i as u64 + 3);
                    let b = ((rng >> 33) as u32 % (q - 1)) + 1;

                    let gf_a = GF::new(a, q);
                    let gf_b = GF::new(b, q);

                    let (prompt_ru, operand_b, correct_answer, explanation_ru) = match op {
                        "сложение" => {
                            let result = gf_a.add(&gf_b);
                            (
                                format!("Вычислите {} + {} в поле GF({}).", a, b, q),
                                Some(b),
                                result.0,
                                format!("{} + {} = {} (mod {}) = {}", a, b, a + b, q, result.0),
                            )
                        }
                        "умножение" => {
                            let result = gf_a.mul(&gf_b);
                            (
                                format!("Вычислите {} * {} в поле GF({}).", a, b, q),
                                Some(b),
                                result.0,
                                format!("{} * {} = {} (mod {}) = {}", a, b, a * b, q, result.0),
                            )
                        }
                        "вычитание" => {
                            let result = gf_a.add(&gf_b.neg());
                            (
                                format!("Вычислите {} - {} в поле GF({}).", a, b, q),
                                Some(b),
                                result.0,
                                format!(
                                    "{} - {} = {} (mod {}) = {}",
                                    a,
                                    b,
                                    (a as i64 - b as i64 + q as i64) % q as i64,
                                    q,
                                    result.0
                                ),
                            )
                        }
                        "обратный" => {
                            let result = gf_a.inv().unwrap_or(GF(0, q));
                            (
                    format!("Найдите мультипликативный обратный элемент {}^(-1) в поле GF({}).", a, q),
                    None,
                    result.0,
                    format!("{}^(-1) = {} (поскольку {} * {} = 1 (mod {}))", a, result.0, a, result.0, q),
                )
                        }
                        _ => continue,
                    };

                    exercises.push(FiniteFieldExercise {
                        prompt_ru,
                        field_q: q,
                        operation: op.to_string(),
                        operand_a: a,
                        operand_b,
                        correct_answer,
                        explanation_ru,
                    });
                }
                None => break,
            }
        }
    }

    exercises
}

/// Test 45: Generate finite field exercises with Cyrillic notation
pub fn test_45_finite_field_exercises() -> (Vec<FiniteFieldExercise>, String) {
    let exercises = generate_finite_field_exercises(7, 42, 5);

    let mut report = String::new();
    report.push_str("═══════════════════════════════════════════════════════════════\n");
    report.push_str("   ТЕСТ 45: ГЕНЕРАТОР УПРАЖНЕНИЙ — КОНЕЧНЫЕ ПОЛЯ (RU-TEXTBOOK L142)\n");
    report.push_str("═══════════════════════════════════════════════════════════════\n\n");

    report.push_str("Поле: GF(7) = {0, 1, 2, 3, 4, 5, 6}\n");
    report.push_str("Характеристика: 7 (простое число)\n\n");

    {
        let mut __iter = (exercises.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, ex)) => {
                    report.push_str(&format!("Упражнение {}:\n", i + 1));
                    report.push_str(&format!("  Задание: {}\n", ex.prompt_ru));
                    report.push_str(&format!("  Правильный ответ: {}\n", ex.correct_answer));
                    report.push_str(&format!("  Объяснение: {}\n\n", ex.explanation_ru));
                }
                None => break,
            }
        }
    }

    report.push_str("═══════════════════════════════════════════════════════════════\n");
    report.push_str("ПРИМЕЧАНИЕ:\n");
    report.push_str("  В конечном поле GF(q) арифметика ведётся по модулю q.\n");
    report.push_str("  Для q = 7: обратный элемент a^(-1) удовлетворяет a * a^(-1) = 1 (mod 7).\n");
    report.push_str("═══════════════════════════════════════════════════════════════\n");

    (exercises, report)
}

/// Verify student answer syntactically
pub fn verify_finite_field_answer(exercise: &FiniteFieldExercise, student_answer: &str) -> bool {
    // Parse student answer and compare
    if let Ok(answer) = student_answer.trim().parse::<u32>() {
        answer == exercise.correct_answer
    } else {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_44_generates_grammar_exercises() {
        let (exercises, _report) = test_44_grammar_exercises();

        assert_eq!(exercises.len(), 5, "Should generate 5 exercises");

        {
            let mut __iter = (&exercises).into_iter();
            loop {
                match __iter.next() {
                    Some(ex) => {
                        assert!(!ex.prompt_ru.is_empty());
                        assert!(!ex.correct_answer.is_empty());
                        assert!(!ex.context_phrase.is_empty());
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_44_varied_cases() {
        let exercises = generate_grammar_exercises(42, 20);

        let cases: std::collections::HashSet<_> = exercises.iter().map(|e| e.target_case).collect();

        // Should have at least 3 different cases
        assert!(
            cases.len() >= 3,
            "Should generate varied cases, got: {:?}",
            cases
        );
    }

    #[test]
    fn test_45_generates_finite_field_exercises() {
        let (exercises, _report) = test_45_finite_field_exercises();

        assert_eq!(exercises.len(), 5, "Should generate 5 exercises");

        {
            let mut __iter = (&exercises).into_iter();
            loop {
                match __iter.next() {
                    Some(ex) => {
                        assert!(!ex.prompt_ru.is_empty());
                        assert!(ex.correct_answer < ex.field_q, "Answer should be in field");
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_45_finite_field_arithmetic() {
        let gf = GF::new(3, 7);
        let gf2 = GF::new(5, 7);

        // 3 + 5 = 8 = 1 (mod 7)
        assert_eq!(gf.add(&gf2).0, 1);

        // 3 * 5 = 15 = 1 (mod 7)
        assert_eq!(gf.mul(&gf2).0, 1);

        // 3^(-1) = 5 (since 3*5 = 1 mod 7)
        assert_eq!(gf.inv().unwrap().0, 5);
    }

    #[test]
    fn test_45_verify_answer() {
        let ex = FiniteFieldExercise {
            prompt_ru: "test".to_string(),
            field_q: 7,
            operation: "сложение".to_string(),
            operand_a: 3,
            operand_b: Some(5),
            correct_answer: 1,
            explanation_ru: "test".to_string(),
        };

        assert!(verify_finite_field_answer(&ex, "1"));
        assert!(verify_finite_field_answer(&ex, " 1 "));
        assert!(!verify_finite_field_answer(&ex, "2"));
        assert!(!verify_finite_field_answer(&ex, "abc"));
    }

    #[test]
    fn test_declension_table_completeness() {
        let tables = build_declension_tables();

        {
            let mut __iter = (&tables).into_iter();
            loop {
                match __iter.next() {
                    Some(table) => {
                        // Each table should have all 12 forms (6 cases x 2 numbers)
                        assert_eq!(
                            table.forms.len(),
                            12,
                            "Table for {} should have 12 forms",
                            table.nominative
                        );
                    }
                    None => break,
                }
            }
        }
    }
}
