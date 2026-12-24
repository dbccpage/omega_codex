
use std::fmt;

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Permutation {
    pub data: Vec<usize>,
}

impl Permutation {
    pub fn new(data: Vec<usize>) -> Self {
        Self { data }
    }

    pub fn identity(n: usize) -> Self {
        Self {
            data: (0..n).collect(),
        }
    }

    pub fn degree(&self) -> usize {
        self.data.len()
    }

    pub fn apply(&self, i: usize) -> usize {
        self.data.get(i).copied().unwrap_or(i)
    }

    pub fn compose(&self, other: &Permutation) -> Permutation {
        let n = self.degree().max(other.degree());
        let data: Vec<usize> = (0..n).map(|i| self.apply(other.apply(i))).collect();
        Permutation::new(data)
    }

    pub fn inverse(&self) -> Permutation {
        let mut inv = vec![0; self.degree()];
        for (i, &j) in self.data.iter().enumerate() {
            if j < inv.len() {
                inv[j] = i;
            }
        }
        Permutation::new(inv)
    }

    pub fn cycle_notation(&self) -> String {
        let n = self.degree();
        let mut visited = vec![false; n];
        let mut cycles = Vec::new();

        for start in 0..n {
            if visited[start] {
                continue;
            }
            let mut cycle = Vec::new();
            let mut i = start;
            loop {
                if visited[i] {
                    break;
                }
                visited[i] = true;
                cycle.push(i + 1); // 1-indexed for display
                i = self.apply(i);
            }
            if cycle.len() > 1 {
                cycles.push(format!(
                    "({})",
                    cycle
                        .iter()
                        .map(|x| x.to_string())
                        .collect::<Vec<_>>()
                        .join(" ")
                ));
            }
        }

        if cycles.is_empty() {
            "e".to_string()
        } else {
            cycles.join("")
        }
    }

    pub fn is_identity(&self) -> bool {
        self.data.iter().enumerate().all(|(i, &j)| i == j)
    }

    pub fn order(&self) -> usize {
        let e = Permutation::identity(self.degree());
        let mut power = self.clone();
        for k in 1..=1000 {
            if power == e {
                return k;
            }
            power = power.compose(self);
        }
        usize::MAX
    }
}

impl fmt::Debug for Permutation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.cycle_notation())
    }
}

impl fmt::Display for Permutation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.cycle_notation())
    }
}

pub fn symmetric_group(n: usize) -> Vec<Permutation> {
    let mut perms = Vec::new();
    let data: Vec<usize> = (0..n).collect();
    generate_permutations(data, 0, &mut perms);
    perms
}

fn generate_permutations(mut data: Vec<usize>, start: usize, result: &mut Vec<Permutation>) {
    if start == data.len() {
        result.push(Permutation::new(data.clone()));
        return;
    }
    for i in start..data.len() {
        data.swap(start, i);
        generate_permutations(data.clone(), start + 1, result);
        data.swap(start, i);
    }
}

pub fn cyclic_subgroup(generator: &Permutation) -> Vec<Permutation> {
    let e = Permutation::identity(generator.degree());
    let mut subgroup = vec![e.clone()];
    let mut current = generator.clone();

    while current != e {
        subgroup.push(current.clone());
        current = current.compose(generator);
    }

    subgroup
}

pub fn cycle_123() -> Permutation {
    Permutation::new(vec![1, 2, 0])
}

pub fn cycle_132() -> Permutation {
    Permutation::new(vec![2, 0, 1])
}

pub fn left_cosets(g: &[Permutation], h: &[Permutation]) -> Vec<(Permutation, Vec<Permutation>)> {
    let mut cosets = Vec::new();
    let mut covered = std::collections::HashSet::new();

    for g_elem in g {
        if covered.contains(g_elem) {
            continue;
        }

        let coset: Vec<Permutation> = h.iter().map(|h_elem| g_elem.compose(h_elem)).collect();

        for member in &coset {
            covered.insert(member.clone());
        }

        cosets.push((g_elem.clone(), coset));
    }

    cosets
}

pub fn enumerate_z3_cosets_in_s3() -> Vec<(Permutation, Vec<Permutation>)> {
    let s3 = symmetric_group(3);
    let z3 = cyclic_subgroup(&cycle_123());

    left_cosets(&s3, &z3)
}

pub fn verify_lagrange(g: &[Permutation], h: &[Permutation]) -> bool {
    let cosets = left_cosets(g, h);
    g.len() == h.len() * cosets.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_24_lagrange_z3_in_s3() {

        let s3 = symmetric_group(3);
        let z3 = cyclic_subgroup(&cycle_123());

        assert_eq!(s3.len(), 6, "S_3 should have 6 elements");
        assert_eq!(z3.len(), 3, "Z/3Z should have 3 elements");

        let cosets = enumerate_z3_cosets_in_s3();
        assert_eq!(cosets.len(), 2, "There should be 2 cosets (6/3 = 2)");

        for (rep, coset) in &cosets {
            assert_eq!(
                coset.len(),
                3,
                "Each coset should have 3 elements, rep = {}",
                rep
            );
        }

        assert!(
            verify_lagrange(&s3, &z3),
            "|S_3| = 6 should equal |Z/3Z| * |cosets| = 3 * 2"
        );
    }

    #[test]
    fn test_symmetric_group_s3() {
        let s3 = symmetric_group(3);
        assert_eq!(s3.len(), 6); // 3! = 6

        assert!(s3.iter().any(|p| p.is_identity()));
    }

    #[test]
    fn test_cycle_notation() {
        let e = Permutation::identity(3);
        assert_eq!(e.cycle_notation(), "e");

        let c123 = cycle_123();
        assert_eq!(c123.cycle_notation(), "(1 2 3)");

        let c132 = cycle_132();
        assert_eq!(c132.cycle_notation(), "(1 3 2)");

        let t12 = Permutation::new(vec![1, 0, 2]);
        assert_eq!(t12.cycle_notation(), "(1 2)");
    }

    #[test]
    fn test_cyclic_subgroup() {
        let z3 = cyclic_subgroup(&cycle_123());
        assert_eq!(z3.len(), 3);

        let e = Permutation::identity(3);
        assert!(z3.contains(&e));
        assert!(z3.contains(&cycle_123()));
        assert!(z3.contains(&cycle_132()));
    }

    #[test]
    fn test_composition() {
        let c123 = cycle_123();
        let c132 = cycle_132();
        let composed = c123.compose(&c123);
        assert_eq!(composed, c132);
    }

    #[test]
    fn test_inverse() {
        let c123 = cycle_123();
        let c132 = cycle_132();
        assert_eq!(c123.inverse(), c132);
        assert_eq!(c132.inverse(), c123);
    }

    #[test]
    fn test_order() {
        let e = Permutation::identity(3);
        assert_eq!(e.order(), 1);

        let c123 = cycle_123();
        assert_eq!(c123.order(), 3);

        let t12 = Permutation::new(vec![1, 0, 2]);
        assert_eq!(t12.order(), 2);
    }

    #[test]
    fn test_cosets_partition() {
        let s3 = symmetric_group(3);
        let z3 = cyclic_subgroup(&cycle_123());
        let cosets = left_cosets(&s3, &z3);

        let mut all_elements: Vec<Permutation> =
            cosets.iter().flat_map(|(_, c)| c.clone()).collect();
        all_elements.sort_by(|a, b| format!("{:?}", a).cmp(&format!("{:?}", b)));

        let mut s3_sorted = s3.clone();
        s3_sorted.sort_by(|a, b| format!("{:?}", a).cmp(&format!("{:?}", b)));

        assert_eq!(all_elements.len(), s3.len());
    }
}
