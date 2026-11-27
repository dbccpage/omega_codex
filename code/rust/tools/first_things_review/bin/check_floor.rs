use serde_json::json;

const INSCRIPTION: &[u8] = b"<>";

fn recognizes_seed(raw: &[u8]) -> bool {
    raw == INSCRIPTION
}

fn free(map: &[usize]) -> bool {
    map.iter().enumerate().all(|(x, &y)| x != y)
}

fn covers(map: &[usize]) -> bool {
    map.iter()
        .enumerate()
        .any(|(a, &b)| (0..map.len()).all(|x| x == a || x == b))
}

fn involution(map: &[usize]) -> bool {
    map.iter().enumerate().all(|(x, &y)| map[y] == x)
}

fn interpretation(raw: &[u8], map: &[usize]) -> Option<Vec<usize>> {
    if !recognizes_seed(raw) || map.iter().any(|&y| y >= map.len()) || !free(map) || !covers(map) {
        return None;
    }
    // The vector records the quotient class. This indexing order is presentation data.
    Some((0..map.len()).collect())
}

fn covering_relations(size: usize) -> (usize, usize) {
    let total = 1 << (size * size);
    let mut accepted = 0;
    for mask in 0..total {
        let related = |a, b| mask & (1usize << (a * size + b)) != 0;
        let irreflexive = (0..size).all(|a| !related(a, a));
        let symmetric = (0..size).all(|a| (0..size).all(|b| related(a, b) == related(b, a)));
        let edge_covers = (0..size)
            .any(|a| (0..size).any(|b| related(a, b) && (0..size).all(|x| x == a || x == b)));
        if irreflexive && symmetric && edge_covers {
            assert!((0..size).all(|a| (0..size).all(|b| related(a, b) == (a != b))));
            accepted += 1;
        }
    }
    (total, accepted)
}

fn main() {
    let mut census = Vec::new();
    let mut functions_checked = 0;
    let mut relations_checked = 0;
    for size in 0usize..=4 {
        let functions = size.pow(size as u32);
        let mut free_involutions = 0;
        let mut free_single_orbits = 0;
        let mut coverage_only = 0;
        for mut code in 0..functions {
            let map: Vec<_> = (0..size)
                .map(|_| {
                    let value = code % size;
                    code /= size;
                    value
                })
                .collect();
            free_involutions += usize::from(free(&map) && involution(&map));
            coverage_only += usize::from(covers(&map));
            if let Some(orbit) = interpretation(INSCRIPTION, &map) {
                assert!(involution(&map));
                assert_eq!(orbit.len(), 2);
                assert!(orbit.iter().all(|&end| map[end] != end));
                free_single_orbits += 1;
            }
        }
        assert_eq!(free_single_orbits, usize::from(size == 2));
        assert_eq!(coverage_only, [0, 1, 3, 0, 0][size]);
        let (relations, symmetric_covering_edges) = covering_relations(size);
        assert_eq!(symmetric_covering_edges, free_single_orbits);
        functions_checked += functions;
        relations_checked += relations;
        census.push(json!({
            "size": size, "functions": functions,
            "free_involutions": free_involutions, "free_single_orbits": free_single_orbits,
            "coverage_only": coverage_only, "relations": relations,
            "symmetric_covering_edges": symmetric_covering_edges,
        }));
    }

    assert!(recognizes_seed(INSCRIPTION));
    for different in [b"".as_slice(), b"><", b"< >", b"<> "] {
        assert!(interpretation(different, &[1, 0]).is_none());
    }
    assert!(interpretation(INSCRIPTION, &[0]).is_none());
    assert!(interpretation(INSCRIPTION, &[1, 0, 3, 2]).is_none());
    assert_eq!(interpretation(INSCRIPTION, &[1, 0]), Some(vec![0, 1]));
    println!(
        "{}",
        serde_json::to_string_pretty(&json!({
            "schema": "omega-codex.first-things-floor/1",
            "tag": "<>",
            "functions_checked": functions_checked,
            "relations_checked": relations_checked,
            "census": census,
            "same_tag_singleton_rejected": true,
            "same_tag_two_ends_accepted": true,
            "free_two_orbits_rejected": true,
            "distinct_raw_spellings_rejected": 4,
        }))
        .unwrap()
    );
}
