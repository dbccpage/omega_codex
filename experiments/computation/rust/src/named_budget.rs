#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Budget {
    Empty,
    Leaf(Vec<bool>),
    Node(Box<Budget>, Box<Budget>),
}

impl Budget {
    pub fn debit(&mut self, name: &[bool]) -> bool {
        let mut cursor = self;
        for bit in name {
            match cursor {
                Self::Node(left, right) => cursor = if *bit { right } else { left },
                _ => return false,
            }
        }
        let Self::Leaf(word) = cursor else {
            return false;
        };
        let Some(pivot) = word.iter().position(|&bit| bit) else {
            return false;
        };
        word[..pivot].fill(true);
        word[pivot] = false;
        true
    }

    fn zero(&self) -> bool {
        match self {
            Self::Empty => true,
            Self::Leaf(word) => word.iter().all(|bit| !bit),
            Self::Node(left, right) => left.zero() && right.zero(),
        }
    }

    pub fn exact(&self, bill: &[Vec<bool>]) -> bool {
        let mut budget = self.clone();
        bill.iter().all(|p| budget.debit(p)) && budget.zero()
    }
}

pub fn frame(name: &[bool]) -> Vec<bool> {
    let mut result = Vec::new();
    for &bit in name {
        result.extend([true, bit]);
    }
    result.push(false);
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    fn node(left: Budget, right: Budget) -> Budget {
        Budget::Node(Box::new(left), Box::new(right))
    }
    fn leaf(n: u8) -> Budget {
        Budget::Leaf((0..2).map(|i| n & (1 << i) != 0).collect())
    }

    fn all_bills(names: &[Vec<bool>], bound: usize) -> Vec<Vec<Vec<bool>>> {
        let mut items = vec![vec![]];
        let mut first = 0;
        for _ in 0..bound {
            let end = items.len();
            for index in first..end {
                for name in names {
                    let mut next = items[index].clone();
                    next.push(name.clone());
                    items.push(next);
                }
            }
            first = end;
        }
        items
    }

    #[test]
    fn exact_use_matches_multiplicity() {
        let names = vec![vec![], vec![false], vec![true], vec![false, true]];
        let bills = all_bills(&names, 4);
        for l in 0..4 {
            for r in 0..4 {
                let budget = node(leaf(l), leaf(r));
                for bill in &bills {
                    let mut table = BTreeMap::new();
                    for p in bill {
                        *table.entry(p.clone()).or_insert(0) += 1;
                    }
                    let expected = table.get(&vec![false]).copied().unwrap_or(0) == l
                        && table.get(&vec![true]).copied().unwrap_or(0) == r
                        && !table.contains_key(&vec![])
                        && !table.contains_key(&vec![false, true]);
                    assert_eq!(budget.exact(bill), expected);
                }
            }
        }
    }

    #[test]
    fn failed_debit_preserves_digits_and_topology() {
        let mut budget = node(leaf(0), Budget::Leaf(vec![false, false, true, false]));
        for p in [vec![], vec![false], vec![true, false]] {
            let original = budget.clone();
            assert!(!budget.debit(&p));
            assert_eq!(budget, original);
        }
        assert!(budget.debit(&[true]));
        assert_eq!(
            budget,
            node(leaf(0), Budget::Leaf(vec![true, true, false, false]))
        );
        assert!(Budget::Empty.exact(&[]));
    }

    #[test]
    fn framed_names_recover_overlapping_raw_names() {
        let raw = vec![vec![], vec![false], vec![false]];
        let encoded: Vec<_> = raw.iter().map(|p| frame(p)).collect();
        let budget = node(leaf(1), node(node(leaf(2), Budget::Empty), Budget::Empty));
        assert!(budget.exact(&encoded));
        assert!(!budget.exact(&raw));
        assert!(!budget.exact(&encoded[..2]));
        let mut reversed = encoded;
        reversed.reverse();
        assert!(budget.exact(&reversed));
        for p in all_bills(&[vec![false], vec![true]], 5) {
            let name: Vec<_> = p.into_iter().flatten().collect();
            assert_eq!(frame(&name).len(), 2 * name.len() + 1);
        }
    }
}
