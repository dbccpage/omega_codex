// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l083__stacks.rs bytes=1676 sha256=71afe77f326fc0fdea1c540f8efe94c67426c55168e8d8dad99982525e43c18b
//! # L083 — Stacks & ∞-Stacks
//! status: Coal
//! A stack: sheaf of groupoids (= sheaf of 1-truncated ∞-groupoids).
//! ∞-stacks: sheaves of ∞-groupoids on a site.
//! Used in derived algebraic geometry and BRST/BV formalism.
//! Tower: down → l082 (sheaves), l072 (∞-groupoids), up → l171 (derived geometry)

/// A groupoid: a category where every morphism is invertible.
#[derive(Debug)]
pub struct Groupoid {
    pub objects: Vec<usize>,
    pub morphisms: Vec<(usize, usize, String)>,
}
impl Groupoid {
    pub fn has_inverse(&self, src: usize, tgt: usize) -> bool {
        self.morphisms
            .iter()
            .any(|(s, t, _)| *s == tgt && *t == src)
    }
    pub fn is_connected(&self) -> bool {
        if self.objects.is_empty() {
            return true;
        }
        let first = self.objects[0];
        self.objects.iter().all(|&o| {
            o == first
                || self
                    .morphisms
                    .iter()
                    .any(|(s, t, _)| (*s == first && *t == o) || (*s == o && *t == first))
        })
    }
}

/// BG: the classifying stack of group G. A G-torsor over X is a map X → BG.
pub fn classifying_stack_description(group_name: &str) -> String {
    format!(
        "B{}: classifying stack for {}-torsors",
        group_name, group_name
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_groupoid_connected() {
        let g = Groupoid {
            objects: vec![0, 1],
            morphisms: vec![(0, 1, "f".into()), (1, 0, "f_inv".into())],
        };
        assert!(g.is_connected());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l083__stacks.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__stacks.rs bytes=1199 sha256=c0dd29af4e093a9f17c31e6a596f912bf58da126a4b5057d4fff3dfa83cabcda

#[derive(Debug)]
pub struct Groupoid {
    pub objects: Vec<usize>,
    pub morphisms: Vec<(usize, usize, String)>,
}
impl Groupoid {
    pub fn has_inverse(&self, src: usize, tgt: usize) -> bool {
        self.morphisms
            .iter()
            .any(|(s, t, _)| *s == tgt && *t == src)
    }
    pub fn is_connected(&self) -> bool {
        if self.objects.is_empty() {
            return true;
        }
        let first = self.objects[0];
        self.objects.iter().all(|&o| {
            o == first
                || self
                    .morphisms
                    .iter()
                    .any(|(s, t, _)| (*s == first && *t == o) || (*s == o && *t == first))
        })
    }
}

pub fn classifying_stack_description(group_name: &str) -> String {
    format!(
        "B{}: classifying stack for {}-torsors",
        group_name, group_name
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_groupoid_connected() {
        let g = Groupoid {
            objects: vec![0, 1],
            morphisms: vec![(0, 1, "f".into()), (1, 0, "f_inv".into())],
        };
        assert!(g.is_connected());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__stacks.rs
