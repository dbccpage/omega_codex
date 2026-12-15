// Stubbed to replace missing engine::quip::prompt_geometry module
#[derive(Debug, Clone, Default)]
pub struct PromptGeometry {
    pub prompt_class: String,
    pub morphism_type: String,
    pub entropy: f64,
    pub coherence: f64,
    pub decidability: f64,
    pub hostility: f64,
    pub fingerprint: String,
}
impl PromptGeometry {
    pub fn status(&self) -> &'static str {
        "stubbed"
    }
}
pub fn perceive(_text: &str) -> PromptGeometry {
    PromptGeometry::default()
}
use serde_json::Value;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

#[derive(Debug, Clone)]
pub struct PromptRecord {
    pub id: String,
    pub raw_prompt: String,
    pub expected_answer: Option<String>,
    pub geometry: PromptGeometry,
}

#[derive(Debug, Clone)]
pub struct CotRecord {
    pub id: String,
    pub obstructed_prompt: String,
    pub cot_steps: Vec<String>,
    pub final_answer: String,
    pub geometry: PromptGeometry,
}

pub struct PromptIntakeEngine;

impl PromptIntakeEngine {
    pub fn parse_jsonl_record(line: &str) -> Result<PromptRecord, String> {
        let v: Value = serde_json::from_str(line).map_err(|e| format!("Invalid JSON: {}", e))?;

        let prompt = normalize_text(
            v.get("prompt")
                .and_then(|p| p.as_str())
                .or_else(|| v.get("question").and_then(|q| q.as_str()))
                .unwrap_or(""),
        );
        if prompt.is_empty() {
            return Err("Invalid JSONL record: empty prompt".into());
        }

        let id = v
            .get("id")
            .and_then(|i| i.as_str())
            .or_else(|| v.get("QuestionId").and_then(|i| i.as_str()))
            .map(normalize_text)
            .filter(|id| !id.is_empty())
            .unwrap_or_else(|| fallback_id_for(&prompt));

        let expected_answer = v
            .get("solution")
            .and_then(|s| s.as_str())
            .or_else(|| v.get("answer").and_then(|a| a.as_str()))
            .map(normalize_text)
            .filter(|s| !s.is_empty());

        let geometry = perceive(&prompt);

        Ok(PromptRecord {
            id,
            raw_prompt: prompt,
            expected_answer,
            geometry,
        })
    }

    pub fn parse_csv_record(line: &str) -> Result<PromptRecord, String> {
        let fields = parse_csv_fields(line)?;
        if fields.len() < 2 {
            return Err("Invalid CSV format: expected at least id,prompt".into());
        }

        let prompt = normalize_text(&fields[1]);
        if prompt.is_empty() {
            return Err("Invalid CSV record: empty prompt".into());
        }

        let id = normalize_text(&fields[0]);
        let id = if id.is_empty() {
            fallback_id_for(&prompt)
        } else {
            id
        };

        let expected_answer = fields
            .get(2)
            .map(|value| normalize_text(value))
            .filter(|value| !value.is_empty());

        let geometry = perceive(&prompt);

        Ok(PromptRecord {
            id,
            raw_prompt: prompt,
            expected_answer,
            geometry,
        })
    }

    pub fn parse_cot_record(line: &str) -> Result<CotRecord, String> {
        let v: Value = serde_json::from_str(line).map_err(|e| format!("Invalid JSON: {}", e))?;

        let obstructed_prompt = normalize_text(
            v.get("obstructed_prompt")
                .and_then(|p| p.as_str())
                .or_else(|| v.get("prompt").and_then(|q| q.as_str()))
                .unwrap_or(""),
        );

        if obstructed_prompt.is_empty() {
            return Err("Invalid CoT JSONL record: empty obstructed_prompt".into());
        }

        let id = format!("cot_{}", fallback_id_for(&obstructed_prompt));

        let mut cot_steps = Vec::new();
        if let Some(steps) = v.get("cot_steps").and_then(|s| s.as_array()) {
            for step in steps {
                if let Some(s) = step.as_str() {
                    let cleaned = normalize_text(s);
                    if !cleaned.is_empty() {
                        cot_steps.push(cleaned);
                    }
                }
            }
        }

        let final_answer = normalize_text(
            v.get("final_answer")
                .and_then(|a| a.as_str())
                .or_else(|| v.get("solution").and_then(|s| s.as_str()))
                .unwrap_or(""),
        );

        let geometry = perceive(&obstructed_prompt);

        Ok(CotRecord {
            id,
            obstructed_prompt,
            cot_steps,
            final_answer,
            geometry,
        })
    }
}

fn normalize_text(value: &str) -> String {
    value
        .trim()
        .trim_start_matches('\u{feff}')
        .replace("\r\n", "\n")
        .replace('\r', "\n")
}

fn fallback_id_for(prompt: &str) -> String {
    let mut hasher = DefaultHasher::new();
    prompt.hash(&mut hasher);
    format!("prompt_{:016x}", hasher.finish())
}

fn parse_csv_fields(line: &str) -> Result<Vec<String>, String> {
    let mut fields = Vec::new();
    let mut current = String::new();
    let mut chars = line.chars().peekable();
    let mut in_quotes = false;

    while let Some(ch) = chars.next() {
        match ch {
            '"' => {
                if in_quotes && matches!(chars.peek(), Some('"')) {
                    current.push('"');
                    chars.next();
                } else {
                    in_quotes = !in_quotes;
                }
            }
            ',' if !in_quotes => {
                fields.push(current);
                current = String::new();
            }
            _ => current.push(ch),
        }
    }

    if in_quotes {
        return Err("Invalid CSV format: unclosed quote".into());
    }

    fields.push(current);
    Ok(fields)
}

#[cfg(test)]
mod tests {
    use super::PromptIntakeEngine;

    #[test]
    fn jsonl_record_normalizes_and_rejects_empty_prompt() {
        let line = r#"{"id":"  test_01  ","prompt":"  hello\r\nworld  ","solution":"  ok  "}"#;
        let record = PromptIntakeEngine::parse_jsonl_record(line).unwrap();

        assert_eq!(record.id, "test_01");
        assert_eq!(record.raw_prompt, "hello\nworld");
        assert_eq!(record.expected_answer.as_deref(), Some("ok"));

        let bad = r#"{"id":"x","prompt":"   "}"#;
        assert!(PromptIntakeEngine::parse_jsonl_record(bad).is_err());
    }

    #[test]
    fn csv_record_handles_quoted_commas() {
        let line = r#"row_1,"What, exactly, is this?","answer, here""#;
        let record = PromptIntakeEngine::parse_csv_record(line).unwrap();

        assert_eq!(record.id, "row_1");
        assert_eq!(record.raw_prompt, "What, exactly, is this?");
        assert_eq!(record.expected_answer.as_deref(), Some("answer, here"));
    }

    #[test]
    fn csv_record_synthesizes_id_for_blank_id() {
        let line = r#","prompt only","42""#;
        let record = PromptIntakeEngine::parse_csv_record(line).unwrap();

        assert!(record.id.starts_with("prompt_"));
        assert_eq!(record.raw_prompt, "prompt only");
        assert_eq!(record.expected_answer.as_deref(), Some("42"));
    }
}
