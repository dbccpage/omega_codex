use super::ring::{ExactRing, Field, Ring, Semiring};
use crate::obstruction_engine::types::gf2::{CochainVector, Gf2Matrix, Gf2Row};

/// Marker trait for rings with characteristic 2.
pub trait CharacteristicTwo: Ring {}

/// The exact Galois field of 2 elements.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Gf2(pub u8);

impl Gf2 {
    pub const fn new(val: u8) -> Self {
        Self(val & 1)
    }
}

impl Semiring for Gf2 {
    fn zero() -> Self {
        Gf2(0)
    }
    fn one() -> Self {
        Gf2(1)
    }
    fn add(&self, rhs: &Self) -> Self {
        Gf2(self.0 ^ rhs.0)
    }
    fn mul(&self, rhs: &Self) -> Self {
        Gf2(self.0 & rhs.0)
    }
    fn is_zero(&self) -> bool {
        self.0 == 0
    }
}

impl Ring for Gf2 {
    fn neg(&self) -> Self {
        *self
    } // Characteristic 2: -x = x
}

impl Field for Gf2 {
    fn try_inv(&self) -> Option<Self> {
        if self.0 == 0 {
            None
        } else {
            Some(Gf2(1))
        }
    }
}

impl ExactRing for Gf2 {}
impl CharacteristicTwo for Gf2 {}

pub struct Gf2Arithmetic;

impl Gf2Arithmetic {
    pub fn empty_row() -> Gf2Row {
        Gf2Row { cols: Vec::new() }
    }

    pub fn from_cols(mut cols: Vec<usize>) -> Gf2Row {
        cols.sort_unstable();
        cols.dedup();
        Gf2Row { cols }
    }

    pub fn is_zero_row(row: &Gf2Row) -> bool {
        row.cols.is_empty()
    }

    pub fn leading(row: &Gf2Row) -> Option<usize> {
        row.cols.first().copied()
    }

    pub fn weight(row: &Gf2Row) -> usize {
        row.cols.len()
    }

    pub fn xor(a: &Gf2Row, b: &Gf2Row) -> Gf2Row {
        type State<'a> = (Vec<usize>, &'a [usize], &'a [usize]);
        let initial: State = (Vec::new(), &a.cols, &b.cols);

        let (result, _, _) = std::iter::successors(Some(initial), |&(ref result, a, b)| {
            match (a.first(), b.first()) {
                (Some(&va), Some(&vb)) => {
                    let mut new_result = result.clone();
                    match va.cmp(&vb) {
                        std::cmp::Ordering::Less => {
                            new_result.push(va);
                            Some((new_result, &a[1..], b))
                        }
                        std::cmp::Ordering::Greater => {
                            new_result.push(vb);
                            Some((new_result, a, &b[1..]))
                        }
                        std::cmp::Ordering::Equal => Some((new_result, &a[1..], &b[1..])),
                    }
                }
                (Some(_), None) => {
                    let mut new_result = result.clone();
                    new_result.extend_from_slice(a);
                    Some((new_result, &[][..], &[][..]))
                }
                (None, Some(_)) => {
                    let mut new_result = result.clone();
                    new_result.extend_from_slice(b);
                    Some((new_result, &[][..], &[][..]))
                }
                (None, None) => None,
            }
        })
        .last()
        .unwrap_or((Vec::new(), &[][..], &[][..]));

        Gf2Row { cols: result }
    }

    pub fn contains(row: &Gf2Row, col: usize) -> bool {
        row.cols.binary_search(&col).is_ok()
    }

    pub fn zero_cochain(n_edges: usize) -> CochainVector {
        CochainVector {
            n_edges,
            support: Self::empty_row(),
        }
    }

    pub fn from_edges(n_edges: usize, edges: Vec<usize>) -> CochainVector {
        CochainVector {
            n_edges,
            support: Self::from_cols(edges),
        }
    }

    pub fn cochain_weight(cv: &CochainVector) -> usize {
        Self::weight(&cv.support)
    }

    pub fn cochain_add(a: &CochainVector, b: &CochainVector) -> CochainVector {
        assert_eq!(a.n_edges, b.n_edges);
        CochainVector {
            n_edges: a.n_edges,
            support: Self::xor(&a.support, &b.support),
        }
    }

    pub fn is_zero_cochain(cv: &CochainVector) -> bool {
        Self::is_zero_row(&cv.support)
    }

    pub fn get_cochain(cv: &CochainVector, edge: usize) -> u8 {
        if Self::contains(&cv.support, edge) {
            1
        } else {
            0
        }
    }

    pub fn new_matrix(n_cols: usize) -> Gf2Matrix {
        Gf2Matrix {
            rows: Vec::new(),
            n_cols,
        }
    }

    pub fn add_row(mat: &mut Gf2Matrix, row: Gf2Row) {
        mat.rows.push(row);
    }

    pub fn n_rows(mat: &Gf2Matrix) -> usize {
        mat.rows.len()
    }

    pub fn row_echelon(mat: &Gf2Matrix) -> (usize, Vec<Gf2Row>) {
        let n_rows = mat.rows.len();
        let mut rows = mat.rows.clone();
        let mut history: Vec<Gf2Row> = (0..n_rows).map(|i| Self::from_cols(vec![i])).collect();

        let pivot_row = (0..mat.n_cols).fold(0usize, |pivot_row, col| {
            let found = (pivot_row..rows.len()).find(|&r| Self::leading(&rows[r]) == Some(col));

            match found {
                Some(r) => {
                    rows.swap(pivot_row, r);
                    history.swap(pivot_row, r);

                    let pivot = rows[pivot_row].clone();
                    let pivot_hist = history[pivot_row].clone();

                    (0..rows.len())
                        .filter(|&r| r != pivot_row && Self::contains(&rows[r], col))
                        .collect::<Vec<_>>()
                        .into_iter()
                        .for_each(|r| {
                            rows[r] = Self::xor(&rows[r], &pivot);
                            history[r] = Self::xor(&history[r], &pivot_hist);
                        });

                    pivot_row + 1
                }
                None => pivot_row,
            }
        });

        let rank = pivot_row;
        let kernel: Vec<Gf2Row> = (rank..n_rows)
            .filter(|&r| Self::is_zero_row(&rows[r]))
            .map(|r| history[r].clone())
            .filter(|h| !Self::is_zero_row(h))
            .collect();

        (rank, kernel)
    }

    pub fn kernel(mat: &Gf2Matrix) -> Vec<CochainVector> {
        let (_rank, ker_basis) = Self::row_echelon(mat);
        ker_basis
            .into_iter()
            .map(|row| Self::from_edges(Self::n_rows(mat), row.cols))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gf2_field_axioms_on_all_elements() {
        let elements = [Gf2::new(0), Gf2::new(1)];

        for a in elements {
            assert_eq!(a.add(&Gf2::zero()), a);
            assert_eq!(a.mul(&Gf2::one()), a);
            assert_eq!(a.add(&a), Gf2::zero());
            assert_eq!(a.neg(), a);
            assert_eq!(a.mul(&a), a);
        }

        assert_eq!(Gf2::new(1).try_inv(), Some(Gf2::one()));
        assert_eq!(Gf2::new(0).try_inv(), None);
    }

    #[test]
    fn gf2_row_xor_is_symmetric_difference() {
        let a = Gf2Arithmetic::from_cols(vec![3, 1, 3, 2]);
        let b = Gf2Arithmetic::from_cols(vec![2, 4]);
        let sum = Gf2Arithmetic::xor(&a, &b);
        assert_eq!(a.cols, vec![1, 2, 3]);
        assert_eq!(sum.cols, vec![1, 3, 4]);
    }

    #[test]
    fn gf2_cochain_addition_has_characteristic_two() {
        let a = Gf2Arithmetic::from_edges(5, vec![0, 2, 4]);
        assert!(Gf2Arithmetic::cochain_add(&a, &a).support.cols.is_empty());
        assert_eq!(Gf2Arithmetic::cochain_weight(&a), 3);
    }
}
