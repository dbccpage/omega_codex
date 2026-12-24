
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KripkeFrame {
    pub name: String,
    pub worlds: Vec<usize>,
    pub access: HashMap<usize, HashSet<usize>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FrameProperty {
    Reflexive,  // ∀w: wRw
    Symmetric,  // ∀w,v: wRv → vRw
    Transitive, // ∀w,v,u: wRv ∧ vRu → wRu
    Serial,     // ∀w: ∃v: wRv
    Euclidean,  // ∀w,v,u: wRv ∧ wRu → vRu
    Functional, // ∀w: ∃!v: wRv
    Convergent, // ∀w,v,u: wRv ∧ wRu → ∃x: vRx ∧ uRx
    Dense,      // ∀w,v: wRv → ∃u: wRu ∧ uRv
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum ModalSystem {
    K,  // No constraints
    T,  // Reflexive
    K4, // Transitive
    S4, // Reflexive + Transitive
    S5, // Equivalence relation
    D,  // Serial
    B,  // Reflexive + Symmetric (Brouwerian)
    GL, // Transitive + converse well-founded (Gödel-Löb)
}

impl KripkeFrame {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            worlds: Vec::new(),
            access: HashMap::new(),
        }
    }

    pub fn add_world(&mut self, w: usize) {
        if !self.worlds.contains(&w) {
            self.worlds.push(w);
            self.access.entry(w).or_default();
        }
    }

    pub fn add_access(&mut self, w: usize, v: usize) {
        self.access.entry(w).or_default().insert(v);
    }

    pub fn accessible(&self, w: usize) -> &HashSet<usize> {
        use std::sync::OnceLock;
        static EMPTY: OnceLock<HashSet<usize>> = OnceLock::new();
        self.access
            .get(&w)
            .unwrap_or(EMPTY.get_or_init(HashSet::new))
    }

    pub fn is_reflexive(&self) -> bool {
        self.worlds.iter().all(|&w| self.accessible(w).contains(&w))
    }

    pub fn is_symmetric(&self) -> bool {
        self.worlds.iter().all(|&w| {
            self.accessible(w)
                .iter()
                .all(|&v| self.accessible(v).contains(&w))
        })
    }

    pub fn is_transitive(&self) -> bool {
        self.worlds.iter().all(|&w| {
            let acc_w = self.accessible(w).clone();
            acc_w.iter().all(|&v| {
                self.accessible(v)
                    .iter()
                    .all(|&u| self.accessible(w).contains(&u))
            })
        })
    }

    pub fn is_serial(&self) -> bool {
        self.worlds.iter().all(|&w| !self.accessible(w).is_empty())
    }

    pub fn is_equivalence(&self) -> bool {
        self.is_reflexive() && self.is_symmetric() && self.is_transitive()
    }

    pub fn classify(&self) -> ModalSystem {
        if self.is_equivalence() {
            return ModalSystem::S5;
        }
        let r = self.is_reflexive();
        let s = self.is_symmetric();
        let t = self.is_transitive();
        match (r, s, t) {
            (true, true, _) => ModalSystem::B,
            (true, _, true) => ModalSystem::S4,
            (true, _, _) => ModalSystem::T,
            (_, _, true) => ModalSystem::K4,
            _ if self.is_serial() => ModalSystem::D,
            _ => ModalSystem::K,
        }
    }

    pub fn transitive_closure(&self) -> KripkeFrame {
        let mut closed = self.clone();
        closed.name = format!("{}⁺", self.name);
        let mut changed = true;
        while changed {
            changed = false;
            for &w in &self.worlds {
                let acc: Vec<usize> = closed.accessible(w).iter().copied().collect();
                for v in acc {
                    let next: Vec<usize> = closed.accessible(v).iter().copied().collect();
                    for u in next {
                        if closed.access.entry(w).or_default().insert(u) {
                            changed = true;
                        }
                    }
                }
            }
        }
        closed
    }

    pub fn reflexive_closure(&self) -> KripkeFrame {
        let mut closed = self.clone();
        closed.name = format!("{}ʳ", self.name);
        for &w in &self.worlds {
            closed.access.entry(w).or_default().insert(w);
        }
        closed
    }

    pub fn equivalence_classes(&self) -> Vec<HashSet<usize>> {
        let mut visited: HashSet<usize> = HashSet::new();
        let mut classes = Vec::new();
        for &w in &self.worlds {
            if visited.contains(&w) {
                continue;
            }
            let mut class = HashSet::new();
            let mut stack = vec![w];
            while let Some(v) = stack.pop() {
                if class.insert(v) {
                    for &u in self.accessible(v) {
                        stack.push(u);
                    }
                }
            }
            visited.extend(&class);
            classes.push(class);
        }
        classes
    }
}

pub fn arrow_frame() -> KripkeFrame {
    let mut f = KripkeFrame::new("→");
    f.add_world(0);
    f.add_world(1);
    f.add_access(0, 1);
    f
}

pub fn chain_frame(n: usize) -> KripkeFrame {
    let mut f = KripkeFrame::new(&format!("[{}]", n));
    for i in 0..=n {
        f.add_world(i);
        f.add_access(i, i);
    }
    for i in 0..n {
        f.add_access(i, i + 1);
    }
    f
}

pub fn s5_frame(n: usize) -> KripkeFrame {
    let mut f = KripkeFrame::new(&format!("S5({})", n));
    for i in 0..n {
        f.add_world(i);
    }
    for i in 0..n {
        for j in 0..n {
            f.add_access(i, j);
        }
    }
    f
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_arrow_frame_properties() {
        let f = arrow_frame();
        assert!(!f.is_reflexive());
        assert!(!f.is_symmetric());
        assert_eq!(f.classify(), ModalSystem::K);
    }

    #[test]
    fn test_chain_is_s4() {
        let f = chain_frame(3).transitive_closure();
        assert!(f.is_reflexive());
        assert!(f.is_transitive());
        assert_eq!(f.classify(), ModalSystem::S4);
    }

    #[test]
    fn test_s5_frame() {
        let f = s5_frame(4);
        assert!(f.is_equivalence());
        assert_eq!(f.classify(), ModalSystem::S5);
    }

    #[test]
    fn test_equivalence_classes() {
        let f = s5_frame(3);
        let classes = f.equivalence_classes();
        assert_eq!(classes.len(), 1); // All in one class
    }

    #[test]
    fn test_reflexive_closure() {
        let f = arrow_frame();
        let fc = f.reflexive_closure();
        assert!(fc.is_reflexive());
    }
}
