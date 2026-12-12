//! Topological simplex normal form (TSNF) on a cell complex up to dimension
//! three: canonical simplex order, boundary nilpotency, Smith invariant
//! factors, Betti numbers and the Euler-Poincare check. AuthorityEffect: None.
//!
//! Integer arithmetic is checked; an overflow is a refusal, not a wrap.

use super::pyrepr::int_tuple_repr;
use super::{Outcome, Refusal};
use std::collections::{BTreeMap, BTreeSet};

type Matrix = Vec<Vec<i128>>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TsnfResult {
    pub is_tsnf: bool,
    pub status: &'static str,
    pub canonical_vertex_order: bool,
    pub stokes_nilpotent: bool,
    pub smith_invariant_divisibility: bool,
    pub euler_poincare_consistent: bool,
    pub betti_numbers: BTreeMap<String, i64>,
    pub torsion_coefficients: Vec<i64>,
    pub euler_characteristic: i64,
    pub defects: Vec<String>,
}

fn overflow() -> Refusal {
    Refusal::new(
        "TSNF_INTEGER_OVERFLOW",
        "integer arithmetic left the checked range",
    )
}

fn floor_div(a: i128, b: i128) -> Outcome<i128> {
    let q = a.checked_div(b).ok_or_else(overflow)?;
    Ok(if (a % b != 0) && ((a < 0) != (b < 0)) {
        q - 1
    } else {
        q
    })
}

fn find_pivot(a: &Matrix, k: usize, m: usize, n: usize) -> Option<(usize, usize)> {
    let mut best: Option<(i128, usize, usize)> = None;
    for (row, line) in a.iter().enumerate().take(m).skip(k) {
        for (column, &value) in line.iter().enumerate().take(n).skip(k) {
            if value != 0 {
                let candidate = (value.abs(), row, column);
                if best.map_or(true, |b| candidate < b) {
                    best = Some(candidate);
                }
            }
        }
    }
    best.map(|(_, r, c)| (r, c))
}

fn eliminate(a: &mut Matrix, k: usize, m: usize, n: usize) -> Outcome<bool> {
    let mut changed = false;
    let pivot = a[k][k];
    for r in k + 1..m {
        if a[r][k] != 0 {
            let q = floor_div(a[r][k], pivot)?;
            for c in k..n {
                let sub = q.checked_mul(a[k][c]).ok_or_else(overflow)?;
                a[r][c] = a[r][c].checked_sub(sub).ok_or_else(overflow)?;
            }
            changed |= a[r][k] != 0;
        }
    }
    for c in k + 1..n {
        if a[k][c] != 0 {
            let q = floor_div(a[k][c], pivot)?;
            for r in k..m {
                let sub = q.checked_mul(a[r][k]).ok_or_else(overflow)?;
                a[r][c] = a[r][c].checked_sub(sub).ok_or_else(overflow)?;
            }
            changed |= a[k][c] != 0;
        }
    }
    Ok(changed)
}

fn repair_divisibility(a: &mut Matrix, k: usize, m: usize, n: usize) -> Outcome<bool> {
    let pivot = a[k][k];
    let violating = (k + 1..m).find(|&row| (k + 1..n).any(|column| a[row][column] % pivot != 0));
    let Some(row) = violating else {
        return Ok(false);
    };
    for column in k..n {
        a[k][column] = a[k][column]
            .checked_add(a[row][column])
            .ok_or_else(overflow)?;
    }
    Ok(true)
}

/// Positive diagonal invariant factors, sorted ascending.
pub fn smith_normal_form(matrix: &Matrix) -> Outcome<Vec<i128>> {
    if matrix.is_empty() || matrix[0].is_empty() {
        return Ok(Vec::new());
    }
    let mut a = matrix.clone();
    let (m, n) = (a.len(), a[0].len());
    for k in 0..m.min(n) {
        while let Some((p_r, p_c)) = find_pivot(&a, k, m, n) {
            a.swap(k, p_r);
            if p_c != k {
                for row in a.iter_mut() {
                    row.swap(k, p_c);
                }
            }
            if !eliminate(&mut a, k, m, n)? && !repair_divisibility(&mut a, k, m, n)? {
                break;
            }
        }
        if a[k][k] < 0 {
            for c in k..n {
                a[k][c] = -a[k][c];
            }
        }
    }
    let mut diag: Vec<i128> = (0..m.min(n))
        .map(|i| a[i][i].abs())
        .filter(|d| *d != 0)
        .collect();
    diag.sort_unstable();
    Ok(diag)
}

fn strictly_increasing(cell: &[i64]) -> bool {
    cell.windows(2).all(|w| w[0] < w[1])
}

fn ordering_defects(cells: [&[Vec<i64>]; 3], vertices: &[i64], defects: &mut Vec<String>) -> bool {
    let mut canonical = true;
    let unique: BTreeSet<i64> = vertices.iter().copied().collect();
    if vertices.len() != unique.len() || vertices.iter().copied().ne(unique.iter().copied()) {
        canonical = false;
        let inner: Vec<String> = vertices.iter().map(i64::to_string).collect();
        defects.push(format!(
            "Non-canonical vertex list (unsorted or duplicates): [{}]",
            inner.join(", ")
        ));
    }
    let names = [
        "edges declared in 1-skeleton",
        "faces declared in 2-skeleton",
        "tetrahedra declared in 3-skeleton",
    ];
    for (list, name) in cells.iter().zip(names) {
        let distinct: BTreeSet<&Vec<i64>> = list.iter().collect();
        if distinct.len() != list.len() {
            canonical = false;
            defects.push(format!("Duplicate {name}"));
        }
    }
    let labels = ["edge", "face", "tetrahedron"];
    for (dim, (list, label)) in cells.iter().zip(labels).enumerate() {
        for cell in list.iter() {
            if cell.len() != dim + 2 || !strictly_increasing(cell) {
                canonical = false;
                defects.push(format!(
                    "Non-canonical {label} orientation or duplicate: {}",
                    int_tuple_repr(cell)
                ));
            }
        }
    }
    canonical
}

fn index_of(cells: &[Vec<i64>]) -> BTreeMap<&Vec<i64>, usize> {
    cells.iter().enumerate().map(|(i, c)| (c, i)).collect()
}

fn boundaries(
    vertices: &[i64],
    cells: [&[Vec<i64>]; 3],
    defects: &mut Vec<String>,
) -> Outcome<[Matrix; 3]> {
    let [edges, faces, tets] = cells;
    let v_map: BTreeMap<i64, usize> = vertices
        .iter()
        .copied()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .enumerate()
        .map(|(i, v)| (v, i))
        .collect();
    let mut d1 = vec![vec![0i128; edges.len()]; vertices.len()];
    for (j, e) in edges.iter().enumerate() {
        let [u, v] = e.as_slice() else {
            return Err(Refusal::new(
                "TSNF_SIMPLEX_ARITY",
                "an edge needs exactly two vertices",
            ));
        };
        if let (Some(&iu), Some(&iv)) = (v_map.get(u), v_map.get(v)) {
            d1[iu][j] = -1;
            d1[iv][j] = 1;
        }
    }
    let e_map = index_of(edges);
    let mut d2 = vec![vec![0i128; faces.len()]; edges.len()];
    for (column, f) in faces.iter().enumerate() {
        let [u, v, w] = f.as_slice() else {
            return Err(Refusal::new(
                "TSNF_SIMPLEX_ARITY",
                "a face needs exactly three vertices",
            ));
        };
        for ((a, b), sign) in [((*v, *w), 1i128), ((*u, *w), -1), ((*u, *v), 1)] {
            if let Some(&row) = e_map.get(&vec![a, b]) {
                d2[row][column] += sign;
            } else if let Some(&row) = e_map.get(&vec![b, a]) {
                d2[row][column] -= sign;
            } else {
                defects.push(format!(
                    "Face boundary edge ({a}, {b}) not present in edge list"
                ));
            }
        }
    }
    let f_map = index_of(faces);
    let mut d3 = vec![vec![0i128; tets.len()]; faces.len()];
    for (m, t) in tets.iter().enumerate() {
        let [u, v, w, x] = t.as_slice() else {
            return Err(Refusal::new(
                "TSNF_SIMPLEX_ARITY",
                "a tetrahedron needs exactly four vertices",
            ));
        };
        for (face, sign) in [
            (vec![*v, *w, *x], 1i128),
            (vec![*u, *w, *x], -1),
            (vec![*u, *v, *x], 1),
            (vec![*u, *v, *w], -1),
        ] {
            if let Some(&row) = f_map.get(&face) {
                d3[row][m] += sign;
            } else {
                defects.push(format!(
                    "Tetrahedron boundary face {} not present in face list",
                    int_tuple_repr(&face)
                ));
            }
        }
    }
    Ok([d1, d2, d3])
}

fn first_nonzero_product(
    left: &Matrix,
    right: &Matrix,
    rows: usize,
    inner: usize,
    columns: usize,
) -> Outcome<Option<(usize, usize, i128)>> {
    for row in 0..rows {
        for column in 0..columns {
            let mut sum: i128 = 0;
            for k in 0..inner {
                let p = left[row][k]
                    .checked_mul(right[k][column])
                    .ok_or_else(overflow)?;
                sum = sum.checked_add(p).ok_or_else(overflow)?;
            }
            if sum != 0 {
                return Ok(Some((row, column, sum)));
            }
        }
    }
    Ok(None)
}

fn small(value: i128) -> Outcome<i64> {
    i64::try_from(value).map_err(|_| overflow())
}

pub fn verify_tsnf(
    vertices: &[i64],
    edges: &[Vec<i64>],
    faces: &[Vec<i64>],
    tets: &[Vec<i64>],
) -> Outcome<TsnfResult> {
    let cells = [edges, faces, tets];
    let mut defects = Vec::new();
    let canonical = ordering_defects(cells, vertices, &mut defects);
    let (n_v, n_e, n_f, n_t) = (vertices.len(), edges.len(), faces.len(), tets.len());
    let [d1, d2, d3] = boundaries(vertices, cells, &mut defects)?;
    let mut stokes = true;
    if let Some((row, column, product)) = first_nonzero_product(&d1, &d2, n_v, n_e, n_f)? {
        defects.push(format!(
            "Stokes nilpotency failure at d1.d2 (vertex {row}, face {column}): prod={product}"
        ));
        stokes = false;
    } else if let Some((row, column, product)) = first_nonzero_product(&d2, &d3, n_e, n_f, n_t)? {
        defects.push(format!(
            "Stokes nilpotency failure at d2.d3 (edge {row}, tetrahedron {column}): prod={product}"
        ));
        stokes = false;
    }
    let snf1 = smith_normal_form(&d1)?;
    let snf2 = smith_normal_form(&d2)?;
    let snf3 = if n_t > 0 {
        smith_normal_form(&d3)?
    } else {
        Vec::new()
    };
    let mut divisible = true;
    for s in [&snf1, &snf2, &snf3] {
        for pair in s.windows(2) {
            if pair[1] % pair[0] != 0 {
                divisible = false;
                defects.push(format!(
                    "Invariant factor divisibility violated: {} does not divide {}",
                    pair[0], pair[1]
                ));
            }
        }
    }
    let torsion = snf1
        .iter()
        .chain(&snf2)
        .chain(&snf3)
        .filter(|d| **d > 1)
        .map(|d| small(*d))
        .collect::<Outcome<Vec<_>>>()?;
    let count = |n: usize| i64::try_from(n).map_err(|_| overflow());
    let (nv, ne, nf, nt) = (count(n_v)?, count(n_e)?, count(n_f)?, count(n_t)?);
    let (r1, r2, r3) = (count(snf1.len())?, count(snf2.len())?, count(snf3.len())?);
    let mut betti = BTreeMap::new();
    let b0 = nv - r1;
    let b1 = ne - r1 - r2;
    betti.insert("b0".to_owned(), b0);
    betti.insert("b1".to_owned(), b1);
    let (chi_cells, chi_homology) = if n_t > 0 {
        let (b2, b3) = (nf - r2 - r3, nt - r3);
        betti.insert("b2".to_owned(), b2);
        betti.insert("b3".to_owned(), b3);
        (nv - ne + nf - nt, b0 - b1 + b2 - b3)
    } else {
        let b2 = nf - r2;
        betti.insert("b2".to_owned(), b2);
        (nv - ne + nf, b0 - b1 + b2)
    };
    let euler = chi_cells == chi_homology;
    if !euler {
        defects.push(format!(
            "Euler-Poincare mismatch: chi_cells={chi_cells} != chi_homology={chi_homology}"
        ));
    }
    let is_tsnf = canonical && stokes && divisible && euler && defects.is_empty();
    let status = if is_tsnf {
        "Accept"
    } else if !canonical {
        "Reject"
    } else {
        "Refuse"
    };
    Ok(TsnfResult {
        is_tsnf,
        status,
        canonical_vertex_order: canonical,
        stokes_nilpotent: stokes,
        smith_invariant_divisibility: divisible,
        euler_poincare_consistent: euler,
        betti_numbers: betti,
        torsion_coefficients: torsion,
        euler_characteristic: chi_cells,
        defects,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn filled_triangle_is_contractible() {
        let res = verify_tsnf(
            &[0, 1, 2],
            &[vec![0, 1], vec![1, 2], vec![0, 2]],
            &[vec![0, 1, 2]],
            &[],
        )
        .unwrap();
        assert!(res.is_tsnf, "{:?}", res.defects);
        assert_eq!(res.betti_numbers["b0"], 1);
        assert_eq!(res.betti_numbers["b1"], 0);
        assert_eq!(res.euler_characteristic, 1);
    }

    #[test]
    fn hollow_triangle_has_a_loop() {
        let res = verify_tsnf(&[0, 1, 2], &[vec![0, 1], vec![1, 2], vec![0, 2]], &[], &[]).unwrap();
        assert_eq!(res.betti_numbers["b1"], 1);
    }

    #[test]
    fn unsorted_edge_is_rejected() {
        let res = verify_tsnf(&[0, 1], &[vec![1, 0]], &[], &[]).unwrap();
        assert_eq!(res.status, "Reject");
        assert!(res.defects[0].contains("(1, 0)"));
    }

    #[test]
    fn snf_of_two() {
        assert_eq!(
            smith_normal_form(&vec![vec![2, 4], vec![6, 8]]).unwrap(),
            vec![2, 4]
        );
    }
}
