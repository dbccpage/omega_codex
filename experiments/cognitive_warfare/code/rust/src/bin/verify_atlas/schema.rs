use serde::{Deserialize, Deserializer};
use std::collections::HashMap;

pub type Span = [usize; 2];
pub type SourceKey<'a> = (&'a str, Option<&'a str>);
pub type NodeIndex<'a> = HashMap<&'a str, &'a Node>;
pub type InventoryIndex<'a> = HashMap<SourceKey<'a>, &'a InventoryEntry>;

#[derive(Deserialize)]
pub struct Source {
    pub path: String,
    pub member: Option<String>,
    pub start: Option<usize>,
    pub end: Option<usize>,
    pub page: Option<usize>,
    pub paragraph: Option<usize>,
    #[serde(default, deserialize_with = "when_present")]
    pub paragraph_end: Option<usize>,
}

impl Source {
    pub fn key(&self) -> SourceKey<'_> {
        (&self.path, self.member.as_deref())
    }

    pub fn name(&self) -> String {
        match &self.member {
            Some(member) => format!("{} :: {member}", self.path),
            None => self.path.clone(),
        }
    }
}

fn when_present<'de, D, T>(deserializer: D) -> Result<Option<T>, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    T::deserialize(deserializer).map(Some)
}

#[derive(Deserialize)]
pub struct Graph {
    pub nodes: Vec<Node>,
    pub counts: Counts,
    pub source_groups: Vec<SourceGroup>,
    pub lean_inventory: LeanInventory,
    pub edges: Vec<Edge>,
    pub source_dependencies: Vec<Dependency>,
    pub atlas: Atlas,
    pub source_inventory: Vec<InventoryEntry>,
    pub archive_audit: ArchiveAudit,
    pub derivation_unit_taxonomy: DerivationUnitTaxonomy,
}

#[derive(Deserialize)]
pub struct DerivationUnitTaxonomy {
    pub policy: String,
    pub catalogue: String,
    pub source_claim_rows: usize,
    pub source_groups: usize,
    pub standalone_source_records: usize,
    pub classification_counts: HashMap<String, usize>,
    pub meaning: String,
}

#[derive(Deserialize)]
pub struct Node {
    pub id: String,
    pub sources: Vec<Source>,
    pub statement: String,
    pub required_derivation: String,
    pub explanation: String,
    pub bucket: String,
    pub kind: String,
    pub status_detail: String,
    #[serde(default, deserialize_with = "when_present")]
    pub source_group: Option<String>,
    pub component: Option<usize>,
    pub decomposition_rule: String,
    pub symbol: Option<String>,
    #[serde(default)]
    pub projection: Vec<String>,
    pub source_parent: Option<String>,
    pub direction: Option<String>,
    pub proof_basis: Option<String>,
    pub supersedes_statement: Option<String>,
}

#[derive(Deserialize)]
pub struct Counts {
    pub nodes: usize,
    pub by_bucket: HashMap<String, usize>,
    pub by_kind: HashMap<String, usize>,
    pub by_status: HashMap<String, usize>,
    pub source_groups: usize,
    pub decomposed_entries: usize,
    pub edges: usize,
    pub edge_kinds: HashMap<String, usize>,
    pub source_dependencies: usize,
}

#[derive(Deserialize)]
pub struct SourceGroup {
    pub previous_id: String,
    pub members: Vec<String>,
    pub source_statement: String,
}

#[derive(Deserialize)]
pub struct LeanInventory {
    pub kernel_projections: usize,
}

#[derive(Deserialize)]
pub struct Edge {
    pub from: String,
    pub to: String,
    pub kind: String,
}

#[derive(Deserialize)]
pub struct Dependency {
    pub from: String,
    pub to: String,
}

#[derive(Deserialize)]
pub struct Atlas {
    pub claim_ledger: String,
    pub manuscript: String,
    pub paper_chapters: Vec<String>,
    pub supplemental_manuscripts: Vec<String>,
}

#[derive(Deserialize)]
pub struct InventoryEntry {
    pub source: Source,
    pub git_blob: Option<String>,
    pub sha256: String,
    pub claims: usize,
    pub kind: String,
    #[serde(default, deserialize_with = "when_present")]
    pub pages: Option<usize>,
}

#[derive(Deserialize)]
pub struct ArchiveAudit {
    pub units: Vec<AuditUnit>,
    pub checked_equivalence_directions: usize,
    pub direct_review: DirectReview,
    pub queue_scan: QueueScan,
}

#[derive(Deserialize)]
pub struct AuditUnit {
    pub source: Source,
}

#[derive(Deserialize)]
pub struct DirectReview {
    pub pdf_editions: Vec<PdfEdition>,
    pub text_editions: Vec<LineEdition>,
    pub word_editions: Vec<WordEdition>,
    pub release_editions: Vec<LineEdition>,
    pub unindexed_release_members: Vec<Source>,
    pub pending_text_editions: Vec<PendingTextEdition>,
    pub pending_text_editions_by_kind: HashMap<String, usize>,
    pub pending_text_lines: usize,
    pub pending_release_editions: Vec<PendingReleaseEdition>,
    pub new_claims: usize,
    pub split_entries: Vec<String>,
    pub corrected_entries: Vec<String>,
    pub latest_line_review: LatestLineReview,
}

#[derive(Deserialize)]
pub struct Edition {
    pub source: Source,
    pub sha256: String,
    pub identical_copies: Vec<Source>,
}

impl Edition {
    pub fn sources(&self) -> impl Iterator<Item = &Source> {
        std::iter::once(&self.source).chain(&self.identical_copies)
    }
}

#[derive(Deserialize)]
pub struct PdfEdition {
    #[serde(flatten)]
    pub edition: Edition,
    pub page_count: usize,
    pub reviewed_pages: Vec<Span>,
    pub reviewed_page_overviews: Vec<Span>,
    pub reviewed_detail_pages: Vec<Span>,
}

#[derive(Deserialize)]
pub struct LineEdition {
    #[serde(flatten)]
    pub edition: Edition,
    pub line_count: usize,
    pub reviewed_lines: Vec<Span>,
}

#[derive(Deserialize)]
pub struct WordEdition {
    #[serde(flatten)]
    pub edition: Edition,
    pub paragraph_count: usize,
    pub reviewed_paragraphs: Vec<Span>,
    pub rendered_page_count: usize,
    pub reviewed_rendered_pages: Vec<Span>,
}

#[derive(Deserialize)]
pub struct PendingTextEdition {
    pub source: Source,
    pub sha256: String,
    pub kind: String,
    pub lines: usize,
}

#[derive(Deserialize)]
pub struct PendingReleaseEdition {
    #[serde(flatten)]
    pub edition: Edition,
    pub line_count: usize,
}

#[derive(Deserialize)]
pub struct LatestLineReview {
    pub completed_source_sha256: Vec<String>,
    pub partial_line_review: Vec<ReadingSlice>,
    pub revisited_editions: Vec<ReadingSlice>,
    pub line_alignment: Vec<Alignment>,
    pub multi_alignment: Vec<Alignment>,
    pub new_claim_ids: Vec<String>,
}

#[derive(Deserialize)]
pub struct ReadingSlice {
    pub source: Source,
    pub sha256: String,
    pub reviewed_lines: Vec<Span>,
}

#[derive(Deserialize)]
pub struct Alignment {
    pub source: Source,
    pub sha256: String,
    pub baseline_source: Option<Source>,
    pub baseline_sha256: Option<String>,
    pub unchanged: Vec<LineMatch>,
    pub read_changed: Vec<Span>,
}

#[derive(Deserialize)]
pub struct LineMatch {
    pub source: Span,
    pub baseline: Span,
    pub baseline_source: Option<Source>,
    pub baseline_sha256: Option<String>,
}

#[derive(Deserialize)]
pub struct QueueScan {
    pub sources: Vec<QueueSource>,
    pub new_claims: usize,
}

#[derive(Deserialize)]
pub struct QueueSource {
    #[serde(flatten)]
    pub edition: Edition,
    pub line_count: usize,
    pub scanned_lines: Vec<Span>,
    #[serde(default)]
    pub existing_locator_lines: Vec<Span>,
    #[serde(default)]
    pub candidate_lines_without_locator: Vec<Span>,
    #[serde(default)]
    pub claim_review_lines: Vec<Span>,
}
