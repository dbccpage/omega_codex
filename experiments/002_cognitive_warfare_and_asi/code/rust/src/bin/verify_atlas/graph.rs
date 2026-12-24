use crate::{
    archive,
    markdown::read_text,
    schema::{Graph, InventoryIndex, NodeIndex, SourceKey},
    Result,
};
use regex::Regex;
use std::{
    collections::{HashMap, HashSet},
    fs,
    path::Path,
};

type EdgeIndex<'a> = HashSet<(&'a str, &'a str, &'a str)>;

pub fn same_counts<'a>(
    keys: impl IntoIterator<Item = &'a str>,
    expected: &HashMap<String, usize>,
) -> bool {
    let mut counts = HashMap::<&str, usize>::new();
    for key in keys {
        *counts.entry(key).or_default() += 1;
    }
    counts.len() == expected.len()
        && counts
            .into_iter()
            .all(|(key, count)| expected.get(key) == Some(&count))
}

fn index_nodes(graph: &Graph) -> Result<NodeIndex<'_>> {
    let nodes: NodeIndex<'_> = graph
        .nodes
        .iter()
        .map(|node| (node.id.as_str(), node))
        .collect();
    if nodes.len() != graph.nodes.len() || nodes.len() != graph.counts.nodes {
        return Err("Derivation DAG node IDs or count are inconsistent".into());
    }
    for node in nodes.values() {
        if node.sources.is_empty()
            || node.statement.trim().is_empty()
            || node.required_derivation.trim().is_empty()
            || node.explanation.trim().is_empty()
        {
            return Err(format!(
                "Derivation DAG node lacks a source, explanation or required derivation: {}",
                node.id
            )
            .into());
        }
    }
    for (name, matches) in [
        (
            "bucket",
            same_counts(
                nodes.values().map(|node| node.bucket.as_str()),
                &graph.counts.by_bucket,
            ),
        ),
        (
            "kind",
            same_counts(
                nodes.values().map(|node| node.kind.as_str()),
                &graph.counts.by_kind,
            ),
        ),
        (
            "status_detail",
            same_counts(
                nodes.values().map(|node| node.status_detail.as_str()),
                &graph.counts.by_status,
            ),
        ),
    ] {
        if !matches {
            return Err(format!("Derivation DAG totals for {name} disagree").into());
        }
    }
    Ok(nodes)
}

fn verify_groups(graph: &Graph, nodes: &NodeIndex<'_>) -> Result<()> {
    let previous_ids: HashSet<_> = graph
        .source_groups
        .iter()
        .map(|group| &group.previous_id)
        .collect();
    if previous_ids.len() != graph.source_groups.len()
        || previous_ids.len() != graph.counts.source_groups
    {
        return Err("Repeated source group or inconsistent source group count".into());
    }
    let mut split_ids = HashSet::new();
    let mut split_count = 0;
    for group in &graph.source_groups {
        let previous = group.previous_id.as_str();
        if group.members.first().map(String::as_str) != Some(previous)
            || group.source_statement.trim().is_empty()
        {
            return Err(format!("Invalid source group: {previous}").into());
        }
        if group.members.len() == 1 {
            if !nodes.contains_key(previous) {
                return Err(format!("Source group has no retained entry: {previous}").into());
            }
            continue;
        }
        split_count += 1;
        for (index, member) in group.members.iter().enumerate() {
            let position = index + 1;
            if !split_ids.insert(member.as_str())
                || !nodes.get(member.as_str()).is_some_and(|node| {
                    node.source_group.as_deref() == Some(previous)
                        && node.component == Some(position)
                })
            {
                return Err(
                    format!("Invalid component {position} in source group {previous}").into(),
                );
            }
        }
    }
    if split_count != graph.counts.decomposed_entries
        || split_ids
            != nodes
                .values()
                .filter(|node| node.source_group.is_some())
                .map(|node| node.id.as_str())
                .collect()
    {
        return Err("Source group membership or split count is inconsistent".into());
    }
    Ok(())
}

fn verify_derivation_unit_taxonomy(
    root: &Path,
    graph: &Graph,
    nodes: &NodeIndex<'_>,
) -> Result<()> {
    let taxonomy = &graph.derivation_unit_taxonomy;
    if taxonomy.meaning.trim().is_empty() || !root.join(&taxonomy.policy).is_file() {
        return Err("Derivation-unit taxonomy lacks its policy document".into());
    }
    let source_claims: Vec<_> = nodes
        .values()
        .filter(|node| node.status_detail == "SOURCE_CLAIM_OWED_REVIEW")
        .collect();
    let source_groups: HashSet<_> = source_claims
        .iter()
        .filter_map(|node| node.source_group.as_deref())
        .collect();
    let standalone = source_claims
        .iter()
        .filter(|node| node.source_group.is_none())
        .count();
    if source_claims.len() != taxonomy.source_claim_rows
        || source_groups.len() != taxonomy.source_groups
        || standalone != taxonomy.standalone_source_records
    {
        return Err("Derivation-unit taxonomy counts disagree with current source claims".into());
    }
    let path_refs: Vec<Vec<&str>> = graph
        .nodes
        .iter()
        .map(|node| {
            node.sources
                .iter()
                .map(|source| source.path.as_str())
                .collect()
        })
        .collect();
    let recorded: Vec<crate::taxonomy::RecordedNode> = graph
        .nodes
        .iter()
        .zip(&path_refs)
        .map(|(node, paths)| crate::taxonomy::RecordedNode {
            id: &node.id,
            statement: Some(&node.statement),
            status_detail: &node.status_detail,
            source_group: node.source_group.as_deref(),
            paths: paths.clone(),
        })
        .collect();
    let groups: Vec<_> = graph
        .source_groups
        .iter()
        .map(|group| crate::taxonomy::RecordedGroup {
            previous_id: &group.previous_id,
            source_statement: &group.source_statement,
        })
        .collect();
    let edges: Vec<_> = graph
        .edges
        .iter()
        .map(|edge| crate::taxonomy::RecordedEdge {
            from: &edge.from,
            to: &edge.to,
        })
        .collect();
    let expected = crate::taxonomy::build(&recorded, &groups, &edges)?;
    let catalogue_path = root.join(&taxonomy.catalogue);
    let catalogue: crate::taxonomy::Catalogue = serde_json::from_slice(&fs::read(&catalogue_path)?)
        .map_err(|error| format!("{}: {error}", catalogue_path.display()))?;
    ensure_same_catalogue(&expected, &catalogue)?;
    check_catalogue_totals(
        &expected,
        taxonomy.source_claim_rows,
        taxonomy.source_groups,
        taxonomy.standalone_source_records,
        &taxonomy.classification_counts,
    )
}

fn ensure_same_catalogue(
    expected: &crate::taxonomy::Catalogue,
    actual: &crate::taxonomy::Catalogue,
) -> Result<()> {
    if actual.groups.len() != expected.groups.len() {
        return Err("Catalogue row count differs from the source graph".into());
    }
    for (index, (expected, actual)) in expected.groups.iter().zip(&actual.groups).enumerate() {
        if expected != actual {
            return Err(format!(
                "Catalogue row {} differs for source unit {} (found {})",
                index + 1,
                expected.source_group,
                actual.source_group,
            )
            .into());
        }
    }
    if expected != actual {
        return Err("Catalogue metadata differs from the regenerated catalogue".into());
    }
    Ok(())
}

fn check_catalogue_totals(
    catalogue: &crate::taxonomy::Catalogue,
    source_claim_rows: usize,
    source_groups: usize,
    standalone_source_records: usize,
    classification_counts: &HashMap<String, usize>,
) -> Result<()> {
    let catalogue_groups = catalogue.groups.len();
    let catalogue_rows: usize = catalogue.groups.iter().map(|group| group.members).sum();
    let catalogue_source_groups = catalogue
        .unit_counts
        .get("source_group")
        .copied()
        .unwrap_or_default();
    let catalogue_standalone = catalogue
        .unit_counts
        .get("standalone")
        .copied()
        .unwrap_or_default();
    if catalogue_rows != source_claim_rows
        || catalogue_source_groups != source_groups
        || catalogue_standalone != standalone_source_records
        || catalogue_groups != catalogue_source_groups + catalogue_standalone
    {
        return Err("Derivation-unit catalogue unit counts disagree".into());
    }
    let same_classes = catalogue.counts.len() == classification_counts.len()
        && catalogue
            .counts
            .iter()
            .all(|(key, count)| classification_counts.get(key) == Some(count));
    if !same_classes || catalogue.counts.values().sum::<usize>() != catalogue_groups {
        return Err("Derivation-unit catalogue classification counts disagree".into());
    }
    Ok(())
}

#[cfg(test)]
mod taxonomy_tests {
    use super::*;
    use crate::taxonomy::{Catalogue, Group};

    fn row(source_group: &str, member: &str, classification: &str) -> Group {
        Group {
            source_group: source_group.to_owned(),
            unit_kind: "standalone".to_owned(),
            members: 1,
            member_ids: vec![member.to_owned()],
            classification: classification.to_owned(),
            signals: vec!["signal".to_owned()],
            source_types: Vec::new(),
            graph_links: 0,
        }
    }

    fn catalogue(groups: Vec<Group>) -> Catalogue {
        Catalogue {
            schema_version: "1.1.0".to_owned(),
            generated_from: "dag".to_owned(),
            policy: "shape-only".to_owned(),
            counts: std::collections::BTreeMap::new(),
            unit_counts: std::collections::BTreeMap::new(),
            groups,
        }
    }

    #[test]
    fn rejects_row_substitution_and_wrong_members_with_unchanged_totals() {
        let expected = catalogue(vec![
            row("one", "a", "expository_context"),
            row("two", "b", "derivation_candidate"),
        ]);
        ensure_same_catalogue(&expected, &expected).unwrap();
        let duplicate = catalogue(vec![
            row("one", "a", "expository_context"),
            row("one", "a", "expository_context"),
        ]);
        assert!(ensure_same_catalogue(&expected, &duplicate).is_err());
        let mut wrong_member = expected.clone();
        wrong_member.groups[1].member_ids[0] = "c".to_owned();
        assert!(ensure_same_catalogue(&expected, &wrong_member).is_err());
        let mut wrong_class = expected.clone();
        wrong_class.groups[1].classification = "model_contract".to_owned();
        assert!(ensure_same_catalogue(&expected, &wrong_class).is_err());
    }
}

fn verify_projections(graph: &Graph, nodes: &NodeIndex<'_>) -> Result<()> {
    let mut projection_count = 0;
    for node in nodes
        .values()
        .filter(|node| node.decomposition_rule == "kernel_conjunction")
    {
        if node.bucket != "DERIVED"
            || node.kind != "lean_projection"
            || node.symbol.as_deref().is_none_or(str::is_empty)
            || node.projection.is_empty()
            || node
                .projection
                .iter()
                .any(|step| !matches!(step.as_str(), "left" | "right"))
        {
            return Err(format!("Invalid Lean conjunction projection: {}", node.id).into());
        }
        projection_count += 1;
    }
    if projection_count != graph.lean_inventory.kernel_projections {
        return Err("Lean projection count is inconsistent".into());
    }
    Ok(())
}

fn verify_edges<'a>(graph: &'a Graph, nodes: &NodeIndex<'a>) -> Result<EdgeIndex<'a>> {
    let edges: EdgeIndex<'_> = graph
        .edges
        .iter()
        .map(|edge| (edge.from.as_str(), edge.to.as_str(), edge.kind.as_str()))
        .collect();
    if edges.len() != graph.edges.len() || edges.len() != graph.counts.edges {
        return Err("Derivation DAG edges or count are inconsistent".into());
    }
    if !same_counts(
        edges.iter().map(|&(_, _, kind)| kind),
        &graph.counts.edge_kinds,
    ) {
        return Err("Derivation DAG edge kind counts disagree".into());
    }
    if graph.source_dependencies.len() != graph.counts.source_dependencies
        || graph.source_dependencies.iter().any(|edge| {
            !nodes.contains_key(edge.from.as_str()) || !nodes.contains_key(edge.to.as_str())
        })
    {
        return Err("Invalid retained source dependency".into());
    }

    let mut indegrees: HashMap<_, usize> = nodes.keys().map(|&id| (id, 0)).collect();
    let mut successors = HashMap::<&str, Vec<&str>>::new();
    for &(source, target, kind) in &edges {
        let Some((source_node, target_node)) = nodes.get(source).zip(nodes.get(target)) else {
            return Err(
                format!("Derivation DAG edge has an unknown endpoint: {source}, {target}").into(),
            );
        };
        if kind == "requires_theorem"
            && (source_node.bucket != "DERIVED" || target_node.bucket != "DERIVED")
        {
            return Err(format!(
                "Checked dependency has an unverified endpoint: {source}, {target}"
            )
            .into());
        }
        *indegrees.get_mut(target).expect("known target") += 1;
        successors.entry(source).or_default().push(target);
    }
    let mut ready: Vec<_> = indegrees
        .iter()
        .filter_map(|(&id, &count)| (count == 0).then_some(id))
        .collect();
    let mut visited = 0;
    while let Some(id) = ready.pop() {
        visited += 1;
        if let Some(children) = successors.get(id) {
            for &child in children {
                let degree = indegrees.get_mut(child).expect("known child");
                *degree -= 1;
                if *degree == 0 {
                    ready.push(child);
                }
            }
        }
    }
    if visited != nodes.len() {
        return Err("Derivation DAG contains a cycle".into());
    }
    Ok(edges)
}

fn verify_manuscript(root: &Path, graph: &Graph, nodes: &NodeIndex<'_>) -> Result<()> {
    let expected: HashSet<_> = nodes
        .keys()
        .map(|node| format!("claim-{}", node.to_lowercase().replace(['.', '_'], "-")))
        .collect();
    let ledger = read_text(&root.join(&graph.atlas.claim_ledger))?;
    let atlas = read_text(&root.join(&graph.atlas.manuscript))?;
    let appendix = atlas
        .split_once("\n## Appendix C. Claim-by-claim commentary\n")
        .ok_or("The Atlas has no claim commentary appendix")?
        .1;
    let note_pattern = Regex::new(
        r#"(?m)^- <a id="atlas-note-(claim-[\p{L}\p{N}_-]+)"></a>\[[^\]]+\]\(atlas_claim_ledger\.md#(claim-[\p{L}\p{N}_-]+)\)"#,
    )?;
    let anchor_pattern = Regex::new(r#"<a id="(claim-[\p{L}\p{N}_-]+)"></a>"#)?;
    let link_pattern = Regex::new(r"atlas\.md#atlas-note-(claim-[\p{L}\p{N}_-]+)\)")?;
    let notes: Vec<_> = note_pattern
        .captures_iter(appendix)
        .map(|note| {
            (
                note.get(1).expect("anchor group").as_str(),
                note.get(2).expect("link group").as_str(),
            )
        })
        .collect();
    let anchors: Vec<_> = anchor_pattern
        .captures_iter(&ledger)
        .map(|anchor| anchor.get(1).expect("anchor group").as_str())
        .collect();
    let note_links: Vec<_> = link_pattern
        .captures_iter(&ledger)
        .map(|link| link.get(1).expect("link group").as_str())
        .collect();
    let expected: HashSet<_> = expected.iter().map(String::as_str).collect();
    if anchors.len() != nodes.len()
        || notes.len() != nodes.len()
        || note_links.len() != nodes.len()
        || anchors.into_iter().collect::<HashSet<_>>() != expected
        || note_links.into_iter().collect::<HashSet<_>>() != expected
        || notes
            .iter()
            .map(|&(anchor, _)| anchor)
            .collect::<HashSet<_>>()
            != expected
        || notes.iter().any(|(anchor, link)| anchor != link)
    {
        return Err("The Atlas, claim ledger and derivation DAG disagree".into());
    }

    let source_hashes: HashMap<_, _> = graph
        .source_inventory
        .iter()
        .filter(|entry| {
            entry
                .git_blob
                .as_deref()
                .is_some_and(|blob| !blob.is_empty())
        })
        .map(|entry| (entry.source.path.as_str(), entry.sha256.as_str()))
        .collect();
    let manuscripts: HashSet<_> = graph
        .atlas
        .paper_chapters
        .iter()
        .chain(&graph.atlas.supplemental_manuscripts)
        .map(String::as_str)
        .collect();
    let marker = Regex::new(r"(?m)^<!-- atlas-source (.+) sha256 ([0-9a-f]{64}) -->$")?;
    let carried: HashMap<_, _> = marker
        .captures_iter(&atlas)
        .map(|marker| {
            (
                marker.get(1).expect("path group").as_str(),
                marker.get(2).expect("hash group").as_str(),
            )
        })
        .collect();
    if manuscripts != carried.keys().copied().collect() {
        return Err("The Atlas manuscript list and body markers disagree".into());
    }
    if manuscripts
        .iter()
        .any(|path| !path.contains("::") && carried.get(path) != source_hashes.get(path))
    {
        return Err("An Atlas manuscript marker differs from the archived source inventory".into());
    }
    Ok(())
}

fn verify_source_inventory<'a>(
    graph: &'a Graph,
    nodes: &NodeIndex<'a>,
    edges: &EdgeIndex<'a>,
) -> Result<InventoryIndex<'a>> {
    let inventory: InventoryIndex<'_> = graph
        .source_inventory
        .iter()
        .map(|entry| (entry.source.key(), entry))
        .collect();
    let scanned: HashSet<_> = graph
        .archive_audit
        .units
        .iter()
        .map(|unit| unit.source.key())
        .collect();
    if inventory.len() != graph.source_inventory.len()
        || graph.archive_audit.units.len() != inventory.len()
        || scanned != inventory.keys().copied().collect()
    {
        return Err("The archive audit does not cover the declared source inventory".into());
    }
    let mut occurrences = HashMap::<SourceKey<'_>, usize>::new();
    let mut checked_directions = 0;
    for node in nodes.values() {
        let mut locations = HashSet::new();
        for source in &node.sources {
            let key = source.key();
            locations.insert(key);
            if key.1.is_some_and(|member| !member.is_empty()) {
                locations.insert((key.0, None));
            }
        }
        for key in locations {
            if inventory.contains_key(&key) {
                *occurrences.entry(key).or_default() += 1;
            }
        }
        if node.decomposition_rule == "equivalence_direction" {
            let parent = node.source_parent.as_deref().and_then(|id| nodes.get(id));
            let Some(parent) = parent.filter(|parent| {
                parent.kind == "lean_theorem"
                    && edges.contains(&(parent.id.as_str(), node.id.as_str(), "cites_theorem"))
                    && matches!(node.direction.as_deref(), Some("forward" | "reverse"))
            }) else {
                return Err(format!("Invalid directional theorem entry: {}", node.id).into());
            };
            if node.bucket == "DERIVED" {
                if parent.bucket != "DERIVED"
                    || node.proof_basis.as_deref().is_none_or(str::is_empty)
                {
                    return Err(format!(
                        "Directional theorem lacks verified evidence: {}",
                        node.id
                    )
                    .into());
                }
                checked_directions += 1;
            }
        }
    }
    if checked_directions != graph.archive_audit.checked_equivalence_directions {
        return Err("The checked directional theorem count disagrees".into());
    }
    if inventory
        .iter()
        .any(|(key, entry)| occurrences.get(key).copied().unwrap_or(0) != entry.claims)
    {
        return Err("The archive source occurrence counts disagree".into());
    }
    Ok(inventory)
}

pub fn verify_graph(root: &Path, graph: &Graph) -> Result<(usize, usize)> {
    let nodes = index_nodes(graph)?;
    verify_groups(graph, &nodes)?;
    verify_derivation_unit_taxonomy(root, graph, &nodes)?;
    verify_projections(graph, &nodes)?;
    let edges = verify_edges(graph, &nodes)?;
    verify_manuscript(root, graph, &nodes)?;
    let inventory = verify_source_inventory(graph, &nodes, &edges)?;
    archive::verify_review(root, &graph.archive_audit.direct_review, &nodes, &inventory)?;
    archive::verify_queue(&graph.archive_audit, &nodes)?;
    Ok((nodes.len(), edges.len()))
}
