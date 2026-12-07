use crate::{
    graph::same_counts,
    reading_log::{self, LineRecords},
    schema::{ArchiveAudit, DirectReview, InventoryIndex, NodeIndex, Source, SourceKey, Span},
    Result,
};
use std::{
    collections::{hash_map::Entry, HashMap, HashSet},
    fs::{self, File},
    io::{BufReader, Read},
    path::Path,
};
use zip::ZipArchive;

pub struct ArchiveReader<'a> {
    root: &'a Path,
    bundles: HashMap<String, ZipArchive<BufReader<File>>>,
}

impl<'a> ArchiveReader<'a> {
    fn new(root: &'a Path) -> Self {
        Self {
            root,
            bundles: HashMap::new(),
        }
    }

    pub fn read(&mut self, source: &Source) -> Result<Vec<u8>> {
        let path = self.root.join(&source.path);
        let Some(member) = source.member.as_deref() else {
            return fs::read(&path).map_err(|error| format!("{}: {error}", path.display()).into());
        };
        let bundle = match self.bundles.entry(source.path.clone()) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let file =
                    File::open(&path).map_err(|error| format!("{}: {error}", path.display()))?;
                entry.insert(
                    ZipArchive::new(BufReader::new(file))
                        .map_err(|error| format!("{}: {error}", path.display()))?,
                )
            }
        };
        let mut file = bundle
            .by_name(member)
            .map_err(|error| format!("{}: {error}", source.name()))?;
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes)
            .map_err(|error| format!("{}: {error}", source.name()))?;
        Ok(bytes)
    }
}

pub fn verify_ranges(ranges: &[Span], extent: usize, source: &Source) -> Result<()> {
    let mut previous = 0;
    for &[first, last] in ranges {
        if first <= previous || last < first || last > extent {
            return Err(format!("Invalid direct-review range: {}", source.name()).into());
        }
        previous = last;
    }
    Ok(())
}

pub fn covers(ranges: &[Span], first: usize, last: usize) -> bool {
    ranges
        .iter()
        .any(|&[lower, upper]| lower <= first && first <= last && last <= upper)
}

#[derive(Copy, Clone, Eq, PartialEq)]
enum ReviewUnit {
    Page,
    Line,
    Paragraph,
}

type ReviewIndex<'a> = HashMap<SourceKey<'a>, (ReviewUnit, &'a [Span])>;

struct Bindings<'a> {
    inventory: &'a InventoryIndex<'a>,
    reviewed: ReviewIndex<'a>,
}

impl<'a> Bindings<'a> {
    fn bind(
        &mut self,
        source: &'a Source,
        verified_release: bool,
        sha256: &str,
        unit: ReviewUnit,
        extent: usize,
        ranges: &'a [Span],
    ) -> Result<()> {
        let key = source.key();
        let inventory_entry = self.inventory.get(&key);
        if self.reviewed.contains_key(&key)
            || (!verified_release
                && inventory_entry.map(|entry| entry.sha256.as_str()) != Some(sha256))
        {
            return Err(format!("Invalid direct-review source binding: {}", source.name()).into());
        }
        if unit == ReviewUnit::Page
            && inventory_entry
                .and_then(|entry| entry.pages)
                .is_some_and(|pages| pages != extent)
        {
            return Err(format!("PDF page count disagrees for {}", source.name()).into());
        }
        self.reviewed.insert(key, (unit, ranges));
        Ok(())
    }

    fn check_claim(&self, source: &Source, id: &str) -> Result<()> {
        let Some(&(unit, ranges)) = self.reviewed.get(&source.key()) else {
            return Err(format!("Direct-review claim is outside the reviewed ranges: {id}").into());
        };
        let interval = match unit {
            ReviewUnit::Page => source.page.zip(source.page),
            ReviewUnit::Line => source.start.zip(source.end),
            ReviewUnit::Paragraph => source
                .paragraph
                .zip(source.paragraph_end.or(source.paragraph)),
        };
        if !interval.is_some_and(|(first, last)| covers(ranges, first, last)) {
            return Err(format!("Direct-review claim is outside the reviewed ranges: {id}").into());
        }
        Ok(())
    }
}

fn release_key(source: &Source) -> Result<SourceKey<'_>> {
    let key = source.key();
    if key.1.is_none() {
        return Err(format!("Missing release member name: {}", source.path).into());
    }
    Ok(key)
}

fn verify_retained_statements(
    nodes: &NodeIndex<'_>,
    ids: &[String],
    rule: &str,
    operation: &str,
) -> Result<()> {
    for id in ids {
        if !nodes.get(id.as_str()).is_some_and(|node| {
            node.decomposition_rule == rule
                && node
                    .supersedes_statement
                    .as_deref()
                    .is_some_and(|statement| !statement.is_empty())
        }) {
            return Err(format!(
                "The original statement of a directly reviewed {operation} is missing: {id}"
            )
            .into());
        }
    }
    Ok(())
}

pub fn verify_review<'a>(
    root: &Path,
    review: &'a DirectReview,
    nodes: &NodeIndex<'a>,
    inventory: &InventoryIndex<'a>,
) -> Result<()> {
    let mut bindings = Bindings {
        inventory,
        reviewed: HashMap::new(),
    };
    for item in &review.pdf_editions {
        for ranges in [
            &item.reviewed_pages,
            &item.reviewed_page_overviews,
            &item.reviewed_detail_pages,
        ] {
            verify_ranges(ranges, item.page_count, &item.edition.source)?;
        }
        for source in item.edition.sources() {
            bindings.bind(
                source,
                false,
                &item.edition.sha256,
                ReviewUnit::Page,
                item.page_count,
                &item.reviewed_pages,
            )?;
        }
    }
    for item in &review.word_editions {
        verify_ranges(
            &item.reviewed_paragraphs,
            item.paragraph_count,
            &item.edition.source,
        )?;
        verify_ranges(
            &item.reviewed_rendered_pages,
            item.rendered_page_count,
            &item.edition.source,
        )?;
        for source in item.edition.sources() {
            bindings.bind(
                source,
                false,
                &item.edition.sha256,
                ReviewUnit::Paragraph,
                item.paragraph_count,
                &item.reviewed_paragraphs,
            )?;
        }
    }

    let mut archive_reader = ArchiveReader::new(root);
    let mut line_records = LineRecords::new();
    let mut fully_read = HashSet::new();
    let release_members = review
        .unindexed_release_members
        .iter()
        .map(release_key)
        .collect::<Result<HashSet<_>>>()?;
    let mut release_seen = HashSet::new();
    for (editions, is_release) in [
        (&review.text_editions, false),
        (&review.release_editions, true),
    ] {
        for item in editions {
            verify_ranges(&item.reviewed_lines, item.line_count, &item.edition.source)?;
            if item.reviewed_lines.as_slice() == [[1, item.line_count]] {
                fully_read.insert(item.edition.sha256.as_str());
            }
            for source in item.edition.sources() {
                let key = source.key();
                let unindexed = is_release && release_members.contains(&key);
                let record = reading_log::checked_record(&mut archive_reader, source, item)?;
                bindings.bind(
                    source,
                    unindexed,
                    &item.edition.sha256,
                    ReviewUnit::Line,
                    item.line_count,
                    &item.reviewed_lines,
                )?;
                line_records.insert(key, record);
                if unindexed {
                    release_seen.insert(key);
                }
            }
        }
    }
    for (kind, message) in [
        ("pdf", "An inventoried PDF has no direct-review record"),
        (
            "docx",
            "An inventoried Word document has no direct-review record",
        ),
    ] {
        if inventory
            .iter()
            .any(|(key, item)| item.kind == kind && !bindings.reviewed.contains_key(key))
        {
            return Err(message.into());
        }
    }
    for item in &review.pending_release_editions {
        for source in item.edition.sources() {
            let key = release_key(source)?;
            if !release_members.contains(&key) || !release_seen.insert(key) {
                return Err(format!("Invalid pending release member: {}", source.name()).into());
            }
        }
    }
    if release_seen != release_members {
        return Err("A release member is missing from the review queue".into());
    }
    let pending_text = &review.pending_text_editions;
    let pending_lines = pending_text
        .iter()
        .try_fold(0usize, |count, item| count.checked_add(item.lines));
    if !same_counts(
        pending_text.iter().map(|item| item.kind.as_str()),
        &review.pending_text_editions_by_kind,
    ) || pending_lines != Some(review.pending_text_lines)
    {
        return Err("Pending text counts disagree with the review queue".into());
    }

    let additions: NodeIndex<'_> = nodes
        .values()
        .filter(|node| node.decomposition_rule == "direct_archive_review")
        .map(|&node| (node.id.as_str(), node))
        .collect();
    if additions.len() != review.new_claims {
        return Err("The direct-review claim count disagrees".into());
    }
    let latest = &review.latest_line_review;
    let completed: HashSet<_> = latest
        .completed_source_sha256
        .iter()
        .map(String::as_str)
        .collect();
    if completed.len() != latest.completed_source_sha256.len() || !completed.is_subset(&fully_read)
    {
        return Err("The latest direct review lists an incomplete or duplicate source".into());
    }
    if latest
        .new_claim_ids
        .iter()
        .any(|id| !additions.contains_key(id.as_str()))
    {
        return Err("The latest direct review names an unknown claim".into());
    }
    for node in additions.values() {
        for source in &node.sources {
            bindings.check_claim(source, &node.id)?;
        }
    }
    verify_retained_statements(
        nodes,
        &review.split_entries,
        "direct_archive_review_split",
        "split",
    )?;
    verify_retained_statements(
        nodes,
        &review.corrected_entries,
        "direct_archive_review_correction",
        "correction",
    )?;
    reading_log::verify(latest, &line_records)
}

pub fn verify_queue(archive: &ArchiveAudit, nodes: &NodeIndex<'_>) -> Result<()> {
    let scan = &archive.queue_scan;
    let review = &archive.direct_review;
    let pending: HashMap<_, _> = review
        .pending_text_editions
        .iter()
        .map(|item| (item.source.key(), (item.sha256.as_str(), item.lines)))
        .chain(review.pending_release_editions.iter().map(|item| {
            (
                item.edition.source.key(),
                (item.edition.sha256.as_str(), item.line_count),
            )
        }))
        .collect();
    let mut inspected = HashMap::new();
    for item in &scan.sources {
        let source = &item.edition.source;
        let extent = item.line_count;
        if extent == 0 || item.scanned_lines.as_slice() != [[1, extent]] {
            return Err(format!("Incomplete archive queue scan: {}", source.name()).into());
        }
        for ranges in [
            &item.existing_locator_lines,
            &item.candidate_lines_without_locator,
            &item.claim_review_lines,
        ] {
            verify_ranges(ranges, extent, source)?;
        }
        for alias in item.edition.sources() {
            if inspected.insert(alias.key(), item).is_some() {
                return Err(format!("Repeated archive queue source: {}", alias.name()).into());
            }
        }
    }
    for (key, identity) in pending {
        if inspected
            .get(&key)
            .map(|item| (item.edition.sha256.as_str(), item.line_count))
            != Some(identity)
        {
            return Err(format!("Pending archive source lacks a matching scan: {key:?}").into());
        }
    }
    let mut additions = 0;
    for node in nodes
        .values()
        .filter(|node| node.decomposition_rule == "archive_queue_review")
    {
        additions += 1;
        for loc in &node.sources {
            let ranges = inspected
                .get(&loc.key())
                .map(|item| item.claim_review_lines.as_slice())
                .unwrap_or_default();
            if !loc
                .start
                .zip(loc.end)
                .is_some_and(|(first, last)| covers(ranges, first, last))
            {
                return Err(format!(
                    "Archive queue claim is outside the reviewed ranges: {}",
                    node.id
                )
                .into());
            }
        }
    }
    if additions != scan.new_claims {
        return Err("The archive queue claim count disagrees".into());
    }
    Ok(())
}
