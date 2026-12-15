use crate::authority::ExactVerdict;

#[derive(Clone, Copy, Debug)]
pub struct Budget {
    pub max_provider_calls: usize,
}

#[derive(Clone, Debug)]
pub struct InvestigationReport {
    pub title: String,
    pub domain: &'static str,
    pub narrative: Vec<String>,
    pub verdicts: Vec<ExactVerdict>,
    pub obligations: Vec<String>,
    pub retained_alternatives: Vec<String>,
    pub provider: &'static str,
    pub provider_calls: usize,
    pub receipts_digest: u64,
    pub receipts: String,
}

impl InvestigationReport {
    pub fn to_markdown(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!("# {}\n\n", self.title));
        out.push_str(&format!("**Domain:** {}\n", self.domain));
        out.push_str(&format!("**Provider:** {} ({} calls)\n\n", self.provider, self.provider_calls));
        out.push_str("## Phases\n\n");
        for phase in &self.narrative {
            out.push_str(&format!("- {}\n", phase));
        }
        out.push_str("\n## Exact verdicts\n\n");
        for v in &self.verdicts {
            out.push_str(&format!("- [VERIFIED] {}\n", v.describe()));
        }
        out.push_str("\n## Unresolved obligations\n\n");
        if self.obligations.is_empty() {
            out.push_str("- none\n");
        }
        for o in &self.obligations {
            out.push_str(&format!("- {}\n", o));
        }
        out.push_str("\n## Retained alternatives\n\n");
        if self.retained_alternatives.is_empty() {
            out.push_str("- none\n");
        }
        for a in &self.retained_alternatives {
            out.push_str(&format!("- {}\n", a));
        }
        out.push_str(&format!("\n## Receipts digest\n\n`{:016x}`\n", self.receipts_digest));
        out
    }
}

