//! Distinct global-incidence and zero-sum-local overlap maps, exact over F2.
use engine_number_theory::gf2::{F2Matrix, F2Vector};
#[derive(Debug,Clone,PartialEq,Eq)]
pub struct Certificate {
 pub incidence:Vec<Vec<u8>>, pub overlaps:Vec<Vec<usize>>, pub local_dimension:usize,
 pub delta0:Vec<Vec<u8>>, pub discrepancy:Vec<u8>, pub incidence_rank:usize,
 pub incidence_augmented_rank:usize, pub delta0_rank:usize, pub delta0_augmented_rank:usize,
 pub h1_dimension:usize, pub character_on_columns:Vec<u8>,pub obstruction_pairing:u8,
 pub global_section:Option<Vec<u8>>,
}
pub fn rank(rows: &[Vec<u8>], columns: usize) -> Result<usize, &'static str> {
    if rows.iter().any(|row| row.len() != columns) {
        return Err("binary rectangular matrix required");
    }
    F2Matrix::from_rows(rows)
        .map(|matrix| matrix.rank())
        .map_err(|_| "binary rectangular matrix required")
}

fn validate_contexts(n: usize, contexts: &[Vec<usize>]) -> Result<(), &'static str> {
    for c in contexts {
        let mut copy = c.clone();
        copy.sort();
        copy.dedup();
        if c.len() < 2 || copy.len() != c.len() || c.iter().any(|&r| r >= n) {
            return Err("distinct in-range context variables required");
        }
    }
    if (0..n).any(|r| contexts.iter().filter(|c| c.contains(&r)).count() != 2) {
        return Err("degree-two cover required");
    }
    Ok(())
}

fn validate_inputs(
    n: usize,
    contexts: &[Vec<usize>],
    targets: &[u8],
) -> Result<(), &'static str> {
    if n == 0
        || contexts.is_empty()
        || contexts.len() != targets.len()
        || targets.iter().any(|&x| x > 1)
    {
        return Err("nonempty binary context system required");
    }
    validate_contexts(n, contexts)
}

fn compute_context_offsets(contexts: &[Vec<usize>]) -> (Vec<usize>, usize) {
    let mut offsets = vec![0];
    for c in contexts {
        let prev = *offsets.last().unwrap();
        offsets.push(prev + c.len() - 1);
    }
    let dim = *offsets.last().unwrap();
    (offsets, dim)
}

fn process_overlap_variable(
    r: usize,
    ctx: &[usize],
    offset: usize,
    target: u8,
    row: &mut [u8],
    b: &mut u8,
) {
    let pos = ctx.iter().position(|&x| x == r).unwrap();
    for u in 1..ctx.len() {
        if pos == 0 || pos == u {
            row[offset + u - 1] ^= 1;
        }
    }
    if pos == 0 {
        *b ^= target;
    }
}

fn build_overlap_row(
    i: usize,
    j: usize,
    r: usize,
    dim: usize,
    contexts: &[Vec<usize>],
    offsets: &[usize],
    targets: &[u8],
) -> (Vec<u8>, u8) {
    let mut row = vec![0; dim];
    let mut b = 0;
    process_overlap_variable(r, &contexts[i], offsets[i], targets[i], &mut row, &mut b);
    process_overlap_variable(r, &contexts[j], offsets[j], targets[j], &mut row, &mut b);
    (row, b)
}

fn build_delta0_and_overlaps(
    contexts: &[Vec<usize>],
    offsets: &[usize],
    dim: usize,
    targets: &[u8],
) -> (Vec<Vec<usize>>, Vec<Vec<u8>>, Vec<u8>) {
    let mut overlaps = vec![];
    let mut delta0 = vec![];
    let mut discrepancy = vec![];
    for i in 0..contexts.len() {
        for j in i + 1..contexts.len() {
            let mut common: Vec<_> = contexts[i]
                .iter()
                .filter(|r| contexts[j].contains(r))
                .copied()
                .collect();
            common.sort();
            for r in common {
                overlaps.push(vec![i, j, r]);
                let (row, b) = build_overlap_row(i, j, r, dim, contexts, offsets, targets);
                delta0.push(row);
                discrepancy.push(b);
            }
        }
    }
    (overlaps, delta0, discrepancy)
}

fn augment_matrix(a: &[Vec<u8>], b: &[u8]) -> Vec<Vec<u8>> {
    a.iter()
        .zip(b)
        .map(|(r, &y)| {
            let mut x = r.clone();
            x.push(y);
            x
        })
        .collect()
}

pub fn certify(
    n: usize,
    contexts: &[Vec<usize>],
    targets: &[u8],
) -> Result<Certificate, &'static str> {
    validate_inputs(n, contexts, targets)?;
    let (offsets, dim) = compute_context_offsets(contexts);
    let (overlaps, delta0, discrepancy) =
        build_delta0_and_overlaps(contexts, &offsets, dim, targets);

    let incidence: Vec<Vec<u8>> = contexts
        .iter()
        .map(|c| (0..n).map(|r| u8::from(c.contains(&r))).collect())
        .collect();

    let incidence_matrix = F2Matrix::from_rows(&incidence).map_err(|_| "invalid binary incidence")?;
    let ri = incidence_matrix.rank();
    let ria = rank(&augment_matrix(&incidence, targets), n + 1)?;
    let rd = rank(&delta0, dim)?;
    let ra = rank(&augment_matrix(&delta0, &discrepancy), dim + 1)?;

    let character_on_columns: Vec<_> = (0..dim)
        .map(|j| delta0.iter().fold(0, |a, r| a ^ r[j]))
        .collect();
    if character_on_columns.iter().any(|&x| x != 0) {
        return Err("character does not annihilate image");
    }
    let obstruction_pairing = discrepancy.iter().fold(0, |a, &b| a ^ b);
    let binary_targets = F2Vector::from_bits(targets).map_err(|_| "invalid binary targets")?;
    let global_section = incidence_matrix.solve(&binary_targets)
        .map_err(|_| "invalid global section system")?
        .map(|space| space.particular().to_bits());

    Ok(Certificate {
        incidence,
        overlaps,
        local_dimension: dim,
        delta0,
        discrepancy,
        incidence_rank: ri,
        incidence_augmented_rank: ria,
        delta0_rank: rd,
        delta0_augmented_rank: ra,
        h1_dimension: n - rd,
        character_on_columns,
        obstruction_pairing,
        global_section,
    })
}
#[cfg(test)]mod tests{use super::*;fn m()->Vec<Vec<usize>>{vec![vec![0,1,2],vec![3,4,5],vec![6,7,8],vec![0,3,6],vec![1,4,7],vec![2,5,8]]}
 #[test]fn maps_have_different_ranks(){let c=certify(9,&m(),&[0,0,0,0,0,1]).unwrap();assert_eq!((c.incidence_rank,c.delta0_rank,c.delta0_augmented_rank),(5,8,9));assert_eq!(c.obstruction_pairing,1);}
 #[test]fn actual_zero_section_control(){let c=certify(9,&m(),&[0;6]).unwrap();assert_eq!(c.global_section,Some(vec![0;9]));assert_eq!(c.obstruction_pairing,0);assert_eq!(c.delta0_rank,c.delta0_augmented_rank);}
 #[test]fn malformed_cover_refused(){let mut c=m();c[0][0]=1;assert!(certify(9,&c,&[0;6]).is_err());assert!(rank(&[vec![2]],1).is_err());}
}
