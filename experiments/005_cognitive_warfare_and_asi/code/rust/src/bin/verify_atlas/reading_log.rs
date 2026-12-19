use crate::{
    archive::{covers, verify_ranges, ArchiveReader},
    schema::{Alignment, LatestLineReview, LineEdition, ReadingSlice, Source, SourceKey, Span},
    Result,
};
use sha2::{Digest, Sha256};
use std::collections::{hash_map::Entry, HashMap, HashSet};

pub type LineRecords<'a> = HashMap<SourceKey<'a>, LineRecord<'a>>;
type LineAddress<'a> = (SourceKey<'a>, usize);
type InheritedLines<'a> = HashMap<LineAddress<'a>, LineAddress<'a>>;

pub struct LineRecord<'a> {
    data: Vec<u8>,
    offsets: Vec<Span>,
    reviewed: &'a [Span],
    digest: &'a str,
}

impl LineRecord<'_> {
    fn extent(&self) -> usize {
        self.offsets.len()
    }

    fn range(&self, [first, last]: Span) -> impl Iterator<Item = &[u8]> {
        self.offsets[first - 1..last]
            .iter()
            .map(|&[start, end]| &self.data[start..end])
    }
}

fn byte_lines(data: &[u8]) -> Vec<Span> {
    let mut offsets = Vec::new();
    let mut start = 0;
    let mut at = 0;
    while at < data.len() {
        match data[at] {
            b'\r' if data.get(at + 1) == Some(&b'\n') => {
                offsets.push([start, at]);
                at += 2;
                start = at;
            }
            b'\r' | b'\n' => {
                offsets.push([start, at]);
                at += 1;
                start = at;
            }
            _ => at += 1,
        }
    }
    if start < data.len() {
        offsets.push([start, data.len()]);
    }
    offsets
}

fn sha256(data: &[u8]) -> String {
    format!("{:x}", Sha256::digest(data))
}

pub fn checked_record<'a>(
    reader: &mut ArchiveReader<'_>,
    source: &Source,
    item: &'a LineEdition,
) -> Result<LineRecord<'a>> {
    let mut data = reader.read(source)?;
    let mut observed = sha256(&data);
    let digest = item.edition.sha256.as_str();
    // Only worktree files may use checkout newline conversion. ZIP member bytes are fixed.
    if source.member.is_none() && observed != digest {
        data = data
            .iter()
            .enumerate()
            .filter_map(|(at, &byte)| {
                (byte != b'\r' || data.get(at + 1) != Some(&b'\n')).then_some(byte)
            })
            .collect();
        observed = sha256(&data);
    }
    let offsets = byte_lines(&data);
    if observed != digest || offsets.len() != item.line_count {
        return Err(format!(
            "Archived text differs from its reading record: {}",
            source.name()
        )
        .into());
    }
    Ok(LineRecord {
        data,
        offsets,
        reviewed: &item.reviewed_lines,
        digest,
    })
}

fn span([first, last]: Span) -> String {
    format!("{first}–{last}")
}

fn verify_slices(slices: &[ReadingSlice], records: &LineRecords<'_>) -> Result<()> {
    let mut seen = HashSet::new();
    for item in slices {
        let name = item.source.name();
        if !seen.insert(item.source.key()) {
            return Err(format!("Duplicate reviewed source slice: {name}").into());
        }
        let record = records
            .get(&item.source.key())
            .ok_or_else(|| format!("Unknown reviewed source: {name}"))?;
        verify_ranges(&item.reviewed_lines, record.extent(), &item.source)?;
        if item.sha256 != record.digest
            || item
                .reviewed_lines
                .iter()
                .any(|&[first, last]| !covers(record.reviewed, first, last))
        {
            return Err(format!("Slice is outside the reviewed source: {name}").into());
        }
    }
    Ok(())
}

fn no_inherited_cycles(inherited: &InheritedLines<'_>) -> bool {
    let mut finished = HashMap::new();
    for &start in inherited.keys() {
        let mut trail = Vec::new();
        let mut line = start;
        while let Some(&origin) = inherited.get(&line) {
            match finished.entry(line) {
                Entry::Vacant(entry) => {
                    entry.insert(false);
                    trail.push(line);
                    line = origin;
                }
                Entry::Occupied(entry) if *entry.get() => break,
                Entry::Occupied(_) => return false,
            }
        }
        for line in trail {
            finished.insert(line, true);
        }
    }
    true
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum AlignmentType {
    SingleBaseline,
    MultipleBaselines,
}

struct Alignments<'a, 'r> {
    records: &'r LineRecords<'a>,
    sources: HashSet<SourceKey<'a>>,
    inherited: InheritedLines<'a>,
}

impl<'a> Alignments<'a, '_> {
    fn check(&mut self, alignment: &'a Alignment, kind: AlignmentType) -> Result<()> {
        let source = &alignment.source;
        let key = source.key();
        let name = source.name();
        let record = self
            .records
            .get(&key)
            .ok_or_else(|| format!("Unknown aligned source: {name}"))?;
        if !self.sources.insert(key)
            || record.digest != alignment.sha256
            || record.reviewed != [[1, record.extent()]]
        {
            return Err(format!("Invalid aligned source: {name}").into());
        }
        let mut covered = alignment.read_changed.clone();
        for matched in &alignment.unchanged {
            let reference = match kind {
                AlignmentType::SingleBaseline => alignment
                    .baseline_source
                    .as_ref()
                    .zip(alignment.baseline_sha256.as_deref()),
                AlignmentType::MultipleBaselines => matched
                    .baseline_source
                    .as_ref()
                    .zip(matched.baseline_sha256.as_deref()),
            };
            let (reference, reference_digest) =
                reference.ok_or_else(|| format!("Missing baseline identity: {name}"))?;
            let origin_key = reference.key();
            let origin = self
                .records
                .get(&origin_key)
                .ok_or_else(|| format!("Unknown baseline source: {}", reference.name()))?;
            let [first, last] = matched.source;
            let [ref_first, ref_last] = matched.baseline;
            verify_ranges(&[matched.source], record.extent(), source)?;
            if origin.digest != reference_digest
                || !covers(origin.reviewed, ref_first, ref_last)
                || !record
                    .range(matched.source)
                    .eq(origin.range(matched.baseline))
            {
                return Err(
                    format!("Mismatched archived lines {}: {name}", span(matched.source)).into(),
                );
            }
            covered.push(matched.source);
            for (line, from) in (first..=last).zip(ref_first..=ref_last) {
                self.inherited.insert((key, line), (origin_key, from));
            }
        }
        covered.sort_unstable();
        let mut previous = 0usize;
        for [first, last] in covered {
            if previous.checked_add(1) != Some(first) || last < first {
                return Err(format!("Reading alignment has a gap or overlap: {name}").into());
            }
            previous = last;
        }
        if previous != record.extent() {
            return Err(format!("Reading alignment does not reach the end: {name}").into());
        }
        Ok(())
    }
}

pub fn verify<'a>(latest: &'a LatestLineReview, records: &LineRecords<'a>) -> Result<()> {
    verify_slices(&latest.partial_line_review, records)?;
    verify_slices(&latest.revisited_editions, records)?;

    let mut alignments = Alignments {
        records,
        sources: HashSet::new(),
        inherited: HashMap::new(),
    };
    for item in &latest.line_alignment {
        alignments.check(item, AlignmentType::SingleBaseline)?;
    }
    for item in &latest.multi_alignment {
        alignments.check(item, AlignmentType::MultipleBaselines)?;
    }
    if !no_inherited_cycles(&alignments.inherited) {
        return Err("The source review contains a cycle of inherited lines".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn byte_line_boundaries_are_identical_across_newline_conventions() {
        let data = b"alpha\r\n\r\nbeta\rgamma\n";
        let entries: Vec<_> = byte_lines(data)
            .into_iter()
            .map(|[start, end]| &data[start..end])
            .collect();
        assert_eq!(entries, [b"alpha".as_slice(), b"", b"beta", b"gamma"]);
        assert!(byte_lines(b"").is_empty());
    }

    #[test]
    fn inherited_lines_cannot_certify_each_other() {
        let first = (("first.md", None), 1);
        let second = (("second.md", None), 1);
        let third = (("third.md", None), 1);
        assert!(no_inherited_cycles(&HashMap::from([
            (first, second),
            (second, third)
        ])));
        assert!(!no_inherited_cycles(&HashMap::from([
            (first, second),
            (second, first)
        ])));
    }
}
