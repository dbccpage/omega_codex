use serde_json::Value;
use std::collections::HashSet;

const CHALLENGES: &str = include_str!(
    "../../../../../../dag/derivations/integration/grade2_agent3/challenge_replay.json"
);

fn pauli(word: &str) -> (u32, u32) {
    let mut x = 0;
    let mut z = 0;
    for (i, ch) in word.trim_start_matches('+').bytes().enumerate() {
        assert!(b"IXYZ".contains(&ch));
        if ch == b'X' || ch == b'Y' {
            x |= 1 << i;
        }
        if ch == b'Z' || ch == b'Y' {
            z |= 1 << i;
        }
    }
    (x, z)
}

#[test]
fn stabilizer_distances_and_dimensions() {
    let packet: Value = serde_json::from_str(CHALLENGES).unwrap();
    let mut results = Vec::new();
    for row in packet["cases"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|r| r["generators"].is_array())
    {
        let n = row["qubits"].as_u64().unwrap() as u32;
        let generators: Vec<_> = row["generators"]
            .as_array()
            .unwrap()
            .iter()
            .map(|g| pauli(g.as_str().unwrap()))
            .collect();
        let mut group = HashSet::from([(0, 0)]);
        for &(gx, gz) in &generators {
            let translated: Vec<_> = group.iter().map(|&(x, z)| (x ^ gx, z ^ gz)).collect();
            group.extend(translated);
        }
        let commutes = |x: u32, z: u32| {
            generators
                .iter()
                .all(|&(gx, gz)| ((x & gz) ^ (z & gx)).count_ones() % 2 == 0)
        };
        assert!(group.iter().all(|&(x, z)| commutes(x, z)));
        let mut distance = n + 1;
        for x in 0..1 << n {
            for z in 0..1 << n {
                if commutes(x, z) && !group.contains(&(x, z)) {
                    distance = distance.min((x | z).count_ones());
                }
            }
        }
        let (x, z) = pauli(row["logical"].as_str().unwrap());
        assert!(commutes(x, z) && !group.contains(&(x, z)));
        assert_eq!((x | z).count_ones(), distance);
        assert_eq!(u64::from(distance), row["distance"].as_u64().unwrap());
        if n == 9 {
            assert!(group.contains(&pauli("ZZIIIIIII")));
        }
        results.push((n, n - group.len().ilog2(), distance));
    }
    assert_eq!(results, [(5, 1, 3), (7, 1, 3), (9, 1, 3), (8, 3, 2)]);
}

fn cut_rank(n: usize, edges: &[Value], subset: &[Value]) -> usize {
    let mut rows = vec![0u32; n];
    let side = subset
        .iter()
        .fold(0, |mask, x| mask | (1 << x.as_u64().unwrap()));
    for e in edges {
        let i = e[0].as_u64().unwrap() as usize;
        let j = e[1].as_u64().unwrap() as usize;
        rows[i] |= 1 << j;
        rows[j] |= 1 << i;
    }
    let mut basis = vec![0; n];
    for x in subset {
        let mut row = rows[x.as_u64().unwrap() as usize] & !side;
        while row != 0 {
            let i = row.ilog2() as usize;
            if basis[i] == 0 {
                basis[i] = row;
                break;
            }
            row ^= basis[i];
        }
    }
    basis.iter().filter(|&&r| r != 0).count()
}

#[test]
fn every_negative_graph_pair_has_a_labelled_cut() {
    let packet: Value = serde_json::from_str(CHALLENGES).unwrap();
    let mut witnesses = 0;
    for r in packet["cases"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|r| r["witness"] == "cut_rank")
    {
        let (g, cert) = (&r["case"], &r["certificate"]);
        let n = g["num_vertices"].as_u64().unwrap() as usize;
        let side = cert["subset"].as_array().unwrap();
        let left = cut_rank(n, g["g"].as_array().unwrap(), side);
        let right = cut_rank(n, g["g_prime"].as_array().unwrap(), side);
        assert_ne!(left, right);
        assert_eq!(left as u64, cert["rank_g"].as_u64().unwrap());
        assert_eq!(right as u64, cert["rank_g_prime"].as_u64().unwrap());
        assert_eq!(
            (&r["exact"], &r["independent"]),
            (&Value::Bool(true), &Value::Bool(true))
        );
        witnesses += 1;
    }
    assert_eq!(witnesses, 14);
}

#[test]
fn ray_budget_applies_to_the_refutation_branch() {
    let packet: Value = serde_json::from_str(CHALLENGES).unwrap();
    let rows: Vec<_> = packet["cases"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|r| r["file"].as_str().unwrap().starts_with("c027_"))
        .collect();
    assert_eq!(rows.len(), 32);
    assert!(rows.iter().all(|r| r["exact"] == true));
    let unavailable: Vec<_> = rows
        .iter()
        .filter(|r| r["independent"] == "C027_INDEPENDENT_ENUMERATION_UNAVAILABLE")
        .collect();
    assert_eq!(unavailable.len(), 6);
    assert!(unavailable
        .iter()
        .all(|r| r["witness"] == "refutation" && r["merged_rays"].as_u64().unwrap() > 20));
    assert!(rows
        .iter()
        .any(|r| r["merged_rays"] == 59 && r["witness"] == "parity" && r["independent"] == true));
    assert!(rows
        .iter()
        .any(|r| r["merged_rays"] == 32 && r["colourable"] == true && r["independent"] == true));
}
