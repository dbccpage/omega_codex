use serde::{de::IgnoredAny, Deserialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

const GROUPS: usize = 8_526;
const MEMBERS: usize = 27_073;
const SPINE_REVIEWED: usize = 27_109;

const CLASSES: [(&str, usize); 6] = [
    ("archive_administration", 1129),
    ("derivation_candidate", 2079),
    ("executable_evidence", 937),
    ("expository_context", 3487),
    ("literature_scope", 233),
    ("model_contract", 661),
];
const KINDS: [(&str, usize); 2] = [("source_group", 5271), ("standalone", 3255)];
const PREFIXES: [(&str, usize); 4] =
    [("SRC", 26_970), ("REV", 60), ("AUD", 41), ("CLAIM", 2)];

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Catalogue {
    schema_version: String,
    #[serde(rename = "generated_from")]
    _generated_from: IgnoredAny,
    #[serde(rename = "policy")]
    _policy: IgnoredAny,
    counts: BTreeMap<String, usize>,
    unit_counts: BTreeMap<String, usize>,
    groups: Vec<Group>,
}

// Other group fields are covered by the byte pin, not interpreted by this test.
#[derive(Deserialize)]
struct Group {
    source_group: String,
    unit_kind: String,
    classification: String,
    members: usize,
    member_ids: Vec<String>,
    graph_links: usize,
}

fn pinned_catalogue() -> Catalogue {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../dag/derivations/cw_migration/source/derivation_unit_catalogue.json");
    let bytes = fs::read(&path).expect("read M17 catalogue");
    assert_eq!(bytes.len(), 3_951_242, "catalogue byte length");
    assert_eq!(
        format!("{:x}", Sha256::digest(&bytes)),
        "d383e851190f0904dab69d6685054f0191804286e0efb25adec09cb94d646fdb",
        "catalogue SHA-256"
    );
    serde_json::from_slice(&bytes).expect("decode pinned M17 catalogue")
}

#[derive(Debug, PartialEq, Eq)]
enum Bad {
    Version,
    GroupCount,
    Class(usize),
    Kind(usize),
    Arity(usize),
    Standalone(usize),
    Links(usize),
    Duplicate(usize),
    Prefix(usize),
    ClassCounts,
    KindCounts,
    MemberTotal,
    PrefixCounts,
    GroupSingletons,
    SnapshotGap,
}

fn slot<const N: usize>(spec: &[(&str, usize); N], label: &str) -> Option<usize> {
    spec.iter().position(|&(name, _)| name == label)
}

// Compare three things: the exact key set, each row tally, and each pinned value.
fn header_matches<const N: usize>(
    header: &BTreeMap<String, usize>,
    spec: &[(&str, usize); N],
    tally: &[usize; N],
) -> bool {
    header.len() == N
        && spec.iter().zip(tally.iter()).all(|(&(name, pin), &actual)| {
            actual == pin && header.get(name) == Some(&actual)
        })
}

// Read the leading letter token, not a partial match such as SRC in SRCX.
fn id_prefix(id: &str) -> &str {
    let end = id.find(|c: char| !c.is_ascii_alphabetic()).unwrap_or(id.len());
    &id[..end]
}

fn validate(c: &Catalogue) -> Result<(), Bad> {
    if c.schema_version != "1.1.0" {
        return Err(Bad::Version);
    }
    if c.groups.len() != GROUPS {
        return Err(Bad::GroupCount);
    }

    let mut classes = [0usize; CLASSES.len()];
    let mut kinds = [0usize; KINDS.len()];
    let mut prefixes = [0usize; PREFIXES.len()];
    let mut seen = BTreeSet::<&str>::new();
    let mut member_sum = 0usize;
    let mut group_singletons = 0usize;

    for (i, r) in c.groups.iter().enumerate() {
        classes[slot(&CLASSES, &r.classification).ok_or(Bad::Class(i))?] += 1;
        kinds[slot(&KINDS, &r.unit_kind).ok_or(Bad::Kind(i))?] += 1;

        if r.members == 0 || r.members != r.member_ids.len() {
            return Err(Bad::Arity(i));
        }
        if r.graph_links != 0 {
            return Err(Bad::Links(i));
        }
        if r.unit_kind == "standalone" {
            if r.members != 1
                || r.member_ids.as_slice() != std::slice::from_ref(&r.source_group)
            {
                return Err(Bad::Standalone(i));
            }
        } else if r.members == 1 {
            // The only other accepted kind is source_group.
            group_singletons += 1;
        }

        member_sum = member_sum.checked_add(r.members).ok_or(Bad::MemberTotal)?;
        for id in &r.member_ids {
            if !seen.insert(id.as_str()) {
                return Err(Bad::Duplicate(i));
            }
            prefixes[slot(&PREFIXES, id_prefix(id)).ok_or(Bad::Prefix(i))?] += 1;
        }
    }

    if !header_matches(&c.counts, &CLASSES, &classes) {
        return Err(Bad::ClassCounts);
    }
    if !header_matches(&c.unit_counts, &KINDS, &kinds) {
        return Err(Bad::KindCounts);
    }
    if member_sum != MEMBERS || seen.len() != member_sum {
        return Err(Bad::MemberTotal);
    }
    if prefixes != PREFIXES.map(|(_, n)| n) || prefixes.iter().sum::<usize>() != member_sum {
        return Err(Bad::PrefixCounts);
    }
    if group_singletons != 259 {
        return Err(Bad::GroupSingletons);
    }
    if SPINE_REVIEWED.checked_sub(seen.len()) != Some(36) {
        return Err(Bad::SnapshotGap);
    }
    Ok(())
}

#[test]
fn pinned_catalogue_shape() {
    assert_eq!(validate(&pinned_catalogue()), Ok(()));
}

#[test]
fn rejects_changed_counts() {
    let mut c = pinned_catalogue();

    // The classification header still sums to 8526.
    let saved = c.counts.clone();
    *c.counts.get_mut("archive_administration").unwrap() += 1;
    *c.counts.get_mut("derivation_candidate").unwrap() -= 1;
    assert_eq!(validate(&c), Err(Bad::ClassCounts));
    c.counts = saved;

    let saved = c.unit_counts.clone();
    *c.unit_counts.get_mut("source_group").unwrap() -= 1;
    *c.unit_counts.get_mut("standalone").unwrap() += 1;
    assert_eq!(validate(&c), Err(Bad::KindCounts));
    c.unit_counts = saved;

    c.groups[0].members += 1;
    assert_eq!(validate(&c), Err(Bad::Arity(0)));
}

#[test]
fn rejects_cross_group_duplicate() {
    let mut c = pinned_catalogue();
    // Select one SRC position per source group, in file order.
    let (from, to) = {
        let mut positions = c.groups.iter().enumerate()
            .filter(|(_, r)| r.unit_kind == "source_group")
            .filter_map(|(i, r)| {
                r.member_ids.iter().position(|id| id_prefix(id) == "SRC")
                    .map(|j| (i, j))
            });
        (positions.next().expect("first SRC group"),
         positions.next().expect("second SRC group"))
    };

    // Lengths, prefix tallies, kind tags and standalone rows are unchanged.
    let repeated = c.groups[from.0].member_ids[from.1].clone();
    c.groups[to.0].member_ids[to.1] = repeated;
    assert_eq!(validate(&c), Err(Bad::Duplicate(to.0)));
}

#[test]
fn rejects_link_and_wrong_standalone_id() {
    let mut c = pinned_catalogue();
    c.groups[0].graph_links = 1;
    assert_eq!(validate(&c), Err(Bad::Links(0)));
    c.groups[0].graph_links = 0;

    let i = c.groups.iter().position(|r| r.unit_kind == "standalone").unwrap();
    c.groups[i].source_group.push('!');
    assert_eq!(validate(&c), Err(Bad::Standalone(i)));
}

