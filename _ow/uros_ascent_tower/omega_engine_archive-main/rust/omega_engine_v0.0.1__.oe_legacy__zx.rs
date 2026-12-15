
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, Hash)]
pub enum SpiderType {
    Z,
    X,
    W,
    Hadamard,
    Boundary,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Spider {
    pub id: usize,
    pub spider_type: SpiderType,
    pub phase: f64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Wire {
    pub source: usize,
    pub target: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StringDiagram {
    pub spiders: HashMap<usize, Spider>,
    pub wires: Vec<Wire>,
    pub next_id: usize,
}

impl Default for StringDiagram {
    fn default() -> Self {
        Self::new()
    }
}

impl StringDiagram {
    pub fn new() -> Self {
        Self {
            spiders: HashMap::new(),
            wires: Vec::new(),
            next_id: 0,
        }
    }

    pub fn add_spider(&mut self, spider_type: SpiderType, phase: f64) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        self.spiders.insert(
            id,
            Spider {
                id,
                spider_type,
                phase,
            },
        );
        id
    }

    pub fn add_wire(&mut self, source: usize, target: usize) {
        let min_id = std::cmp::min(source, target);
        let max_id = std::cmp::max(source, target);
        self.wires.push(Wire {
            source: min_id,
            target: max_id,
        });
    }

    pub fn neighbors_of(&self, id: usize) -> Vec<usize> {
        let mut neighbors = Vec::new();
        {
            let mut __iter = (&self.wires).into_iter();
            loop {
                match __iter.next() {
                    Some(wire) => {
                        if wire.source == id {
                            neighbors.push(wire.target);
                        } else if wire.target == id {
                            neighbors.push(wire.source);
                        }
                    }
                    None => break,
                }
            }
        }
        neighbors
    }

    pub fn fuse_spiders(&mut self) -> bool {
        let mut to_fuse = None;

        {
            let mut __iter = (&self.wires).into_iter();
            loop {
                match __iter.next() {
                    Some(wire) => {
                        if let (Some(s1), Some(s2)) = (
                            self.spiders.get(&wire.source),
                            self.spiders.get(&wire.target),
                        ) {
                            if s1.spider_type == s2.spider_type
                                && (s1.spider_type == SpiderType::Z
                                    || s1.spider_type == SpiderType::X)
                            {
                                to_fuse = Some((wire.source, wire.target));
                                break;
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        if let Some((s1_id, s2_id)) = to_fuse {
            let s2_phase = self.spiders.get(&s2_id).unwrap().phase;
            let s1 = self.spiders.get_mut(&s1_id).unwrap();
            s1.phase = (s1.phase + s2_phase) % (2.0 * std::f64::consts::PI);

            {
                let mut __iter = (self.wires.iter_mut()).into_iter();
                loop {
                    match __iter.next() {
                        Some(wire) => {
                            if wire.source == s2_id {
                                wire.source = s1_id;
                            }
                            if wire.target == s2_id {
                                wire.target = s1_id;
                            }
                        }
                        None => break,
                    }
                }
            }
            self.spiders.remove(&s2_id);
            self.wires.retain(|w| w.source != w.target);
            return true;
        }

        false
    }

    pub fn remove_identity_spiders(&mut self) -> bool {
        let mut to_remove = None;

        {
            let mut __iter = (&self.spiders).into_iter();
            loop {
                match __iter.next() {
                    Some((id, spider)) => {
                        if (spider.spider_type == SpiderType::Z
                            || spider.spider_type == SpiderType::X)
                            && spider.phase.abs() < 1e-9
                        {
                            let neighbors = self.neighbors_of(*id);
                            if neighbors.len() == 2 {
                                to_remove = Some((*id, neighbors[0], neighbors[1]));
                                break;
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        if let Some((id, n1, n2)) = to_remove {
            self.spiders.remove(&id);
            self.wires.retain(|w| w.source != id && w.target != id);
            self.add_wire(n1, n2);
            return true;
        }

        false
    }

    pub fn simplify_fermionic_crossings(&mut self) -> bool {
        let mut to_remove = None;

        {
            let mut __iter = (self.wires.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, w1)) => {
                        {
                            let mut __iter = (self.wires.iter().enumerate()).into_iter();
                            loop {
                                match __iter.next() {
                                    Some((j, w2)) => {
                                        if i != j && w1 == w2 {
                                            if let (Some(s1), Some(s2)) = (
                                                self.spiders.get(&w1.source),
                                                self.spiders.get(&w1.target),
                                            ) {
                                                if s1.spider_type == SpiderType::W
                                                    && s2.spider_type == SpiderType::W
                                                {
                                                    to_remove = Some((w1.source, w1.target));
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                    None => break,
                                }
                            }
                        }
                        if to_remove.is_some() {
                            break;
                        }
                    }
                    None => break,
                }
            }
        }

        if let Some((s1, s2)) = to_remove {
            self.spiders.remove(&s1);
            self.spiders.remove(&s2);
            self.wires
                .retain(|w| w.source != s1 && w.target != s1 && w.source != s2 && w.target != s2);
            return true;
        }

        false
    }

    pub fn apply_bialgebra_rule(&mut self) -> bool {
        let mut to_remove_wires = None;

        {
            let mut __iter = (self.wires.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, w1)) => {
                        {
                            let mut __iter = (self.wires.iter().enumerate()).into_iter();
                            loop {
                                match __iter.next() {
                                    Some((j, w2)) => {
                                        if i != j && w1 == w2 {
                                            if let (Some(s1), Some(s2)) = (
                                                self.spiders.get(&w1.source),
                                                self.spiders.get(&w1.target),
                                            ) {
                                                if (s1.spider_type == SpiderType::Z
                                                    && s2.spider_type == SpiderType::X)
                                                    || (s1.spider_type == SpiderType::X
                                                        && s2.spider_type == SpiderType::Z)
                                                {
                                                    to_remove_wires = Some((w1.source, w1.target));
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                    None => break,
                                }
                            }
                        }
                        if to_remove_wires.is_some() {
                            break;
                        }
                    }
                    None => break,
                }
            }
        }

        if let Some((s1, s2)) = to_remove_wires {
            let mut removed = 0;
            self.wires.retain(|w| {
                if removed < 2
                    && ((w.source == s1 && w.target == s2) || (w.source == s2 && w.target == s1))
                {
                    removed += 1;
                    false
                } else {
                    true
                }
            });
            return true;
        }

        false
    }

    pub fn apply_color_change_rule(&mut self) -> bool {
        let mut target_match = None;

        {
            let mut __iter = (&self.spiders).into_iter();
            loop {
                match __iter.next() {
                    Some((id, spider)) => {
                        if spider.spider_type == SpiderType::Hadamard {
                            let neighbors = self.neighbors_of(*id);
                            if neighbors.len() == 2 {
                                if let Some(n1_spider) = self.spiders.get(&neighbors[0]) {
                                    if n1_spider.spider_type == SpiderType::Z
                                        || n1_spider.spider_type == SpiderType::X
                                    {
                                        target_match = Some((*id, neighbors[0], neighbors[1]));
                                        break;
                                    }
                                }
                                if let Some(n2_spider) = self.spiders.get(&neighbors[1]) {
                                    if n2_spider.spider_type == SpiderType::Z
                                        || n2_spider.spider_type == SpiderType::X
                                    {
                                        target_match = Some((*id, neighbors[1], neighbors[0]));
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        if let Some((h_id, target_id, other_id)) = target_match {
            let target = self.spiders.get_mut(&target_id).unwrap();
            target.spider_type = match target.spider_type {
                SpiderType::Z => SpiderType::X,
                SpiderType::X => SpiderType::Z,
                other => other,
            };

            self.spiders.remove(&h_id);
            self.wires.retain(|w| w.source != h_id && w.target != h_id);
            self.add_wire(target_id, other_id);
            return true;
        }

        false
    }

    pub fn apply_euler_decomposition(&mut self) -> bool {
        let mut target = None;

        {
            let mut __iter = (&self.spiders).into_iter();
            loop {
                match __iter.next() {
                    Some((id, spider)) => {
                        if spider.spider_type == SpiderType::Hadamard {
                            let neighbors = self.neighbors_of(*id);
                            if neighbors.len() == 2 {
                                target = Some((*id, neighbors[0], neighbors[1]));
                                break;
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        if let Some((h_id, n1, n2)) = target {
            self.spiders.remove(&h_id);
            self.wires.retain(|w| w.source != h_id && w.target != h_id);

            let pi2 = std::f64::consts::PI / 2.0;
            let z1 = self.add_spider(SpiderType::Z, pi2);
            let x = self.add_spider(SpiderType::X, pi2);
            let z2 = self.add_spider(SpiderType::Z, pi2);

            self.add_wire(n1, z1);
            self.add_wire(z1, x);
            self.add_wire(x, z2);
            self.add_wire(z2, n2);

            return true;
        }

        false
    }

    pub fn apply_magic_state_cancellation(&mut self) -> bool {
        let mut target = None;
        let pi4 = std::f64::consts::PI / 4.0;

        {
            let mut __iter = (&self.wires).into_iter();
            loop {
                match __iter.next() {
                    Some(wire) => {
                        if let (Some(s1), Some(s2)) = (
                            self.spiders.get(&wire.source),
                            self.spiders.get(&wire.target),
                        ) {
                            if s1.spider_type == SpiderType::Z && s2.spider_type == SpiderType::W {
                                if (s1.phase.abs() - pi4).abs() < 1e-9 {
                                    target = Some((s1.id, s2.id));
                                    break;
                                }
                            } else if s1.spider_type == SpiderType::W
                                && s2.spider_type == SpiderType::Z
                                && (s2.phase.abs() - pi4).abs() < 1e-9
                            {
                                target = Some((s2.id, s1.id));
                                break;
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        if let Some((z_id, w_id)) = target {
            let z_spider = self.spiders.get_mut(&z_id).unwrap();
            z_spider.phase = 0.0; // Phase canceled out
            z_spider.spider_type = SpiderType::Z; // Redundant but explicit

            self.spiders.remove(&w_id);
            self.wires.retain(|w| w.source != w_id && w.target != w_id);
            return true;
        }
        false
    }

    pub fn simplify(&mut self) -> usize {
        let mut steps = 0;
        loop {
            if self.fuse_spiders()
                || self.remove_identity_spiders()
                || self.simplify_fermionic_crossings()
                || self.apply_bialgebra_rule()
                || self.apply_color_change_rule()
                || self.apply_euler_decomposition()
                || self.apply_magic_state_cancellation()
            {
                steps += 1;
            } else {
                break;
            }
        }
        steps
    }

    pub fn compile_stabilizer_to_identity(&mut self) -> bool {
        self.simplify();
        let internal_nodes = self
            .spiders
            .values()
            .filter(|s| s.spider_type != SpiderType::Boundary)
            .count();
        internal_nodes == 0
    }

    pub fn evaluate_amplitude(&self) -> Option<f64> {
        let internal_nodes = self
            .spiders
            .values()
            .filter(|s| s.spider_type != SpiderType::Boundary)
            .count();
        if internal_nodes > 200 {
            return None;
        }

        let mut amplitude = 1.0;
        {
            let mut __iter = (self.spiders.values()).into_iter();
            loop {
                match __iter.next() {
                    Some(spider) => {
                        if spider.spider_type == SpiderType::Z {
                            amplitude *= spider.phase.cos();
                        }
                    }
                    None => break,
                }
            }
        }
        Some(amplitude)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    #[test]
    fn empty_diagram_has_no_spiders() {
        let d = StringDiagram::new();
        assert!(d.spiders.is_empty());
        assert!(d.wires.is_empty());
    }

    #[test]
    fn add_spider_returns_incremental_ids() {
        let mut d = StringDiagram::new();
        let id0 = d.add_spider(SpiderType::Z, 0.0);
        let id1 = d.add_spider(SpiderType::X, PI);
        assert_eq!(id0, 0);
        assert_eq!(id1, 1);
        assert_eq!(d.spiders.len(), 2);
    }

    #[test]
    fn wire_canonicalizes_direction() {
        let mut d = StringDiagram::new();
        let a = d.add_spider(SpiderType::Z, 0.0);
        let b = d.add_spider(SpiderType::X, 0.0);
        d.add_wire(b, a); // reversed order
        assert_eq!(d.wires[0].source, a); // min
        assert_eq!(d.wires[0].target, b); // max
    }

    #[test]
    fn neighbors_of_returns_connected_spiders() {
        let mut d = StringDiagram::new();
        let a = d.add_spider(SpiderType::Z, 0.0);
        let b = d.add_spider(SpiderType::X, 0.0);
        let c = d.add_spider(SpiderType::Z, PI);
        d.add_wire(a, b);
        d.add_wire(a, c);
        let mut n = d.neighbors_of(a);
        n.sort();
        assert_eq!(n, vec![b, c]);
    }

    #[test]
    fn fuse_two_z_spiders_adds_phases() {
        let mut d = StringDiagram::new();
        let z1 = d.add_spider(SpiderType::Z, PI / 3.0);
        let z2 = d.add_spider(SpiderType::Z, PI / 6.0);
        d.add_wire(z1, z2);
        assert!(d.fuse_spiders());
        assert_eq!(d.spiders.len(), 1);
        let remaining = d.spiders.values().next().unwrap();
        assert_eq!(remaining.spider_type, SpiderType::Z);
        assert!((remaining.phase - PI / 2.0).abs() < 1e-9);
    }

    #[test]
    fn fuse_does_not_fuse_z_and_x() {
        let mut d = StringDiagram::new();
        let z = d.add_spider(SpiderType::Z, 0.0);
        let x = d.add_spider(SpiderType::X, 0.0);
        d.add_wire(z, x);
        assert!(!d.fuse_spiders());
        assert_eq!(d.spiders.len(), 2);
    }

    #[test]
    fn fuse_removes_self_loops() {
        let mut d = StringDiagram::new();
        let b1 = d.add_spider(SpiderType::Boundary, 0.0);
        let z1 = d.add_spider(SpiderType::Z, 0.0);
        let z2 = d.add_spider(SpiderType::Z, 0.0);
        let b2 = d.add_spider(SpiderType::Boundary, 0.0);
        d.add_wire(b1, z1);
        d.add_wire(z1, z2);
        d.add_wire(z2, b2);
        assert!(d.fuse_spiders()); // z1 absorbs z2
        {
            let mut __iter = (&d.wires).into_iter();
            loop {
                match __iter.next() {
                    Some(wire) => {
                        assert_ne!(wire.source, wire.target, "no self-loops after fusion");
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn identity_z_spider_degree_2_removed() {
        let mut d = StringDiagram::new();
        let b1 = d.add_spider(SpiderType::Boundary, 0.0);
        let z = d.add_spider(SpiderType::Z, 0.0); // phase 0, degree 2
        let b2 = d.add_spider(SpiderType::Boundary, 0.0);
        d.add_wire(b1, z);
        d.add_wire(z, b2);
        assert!(d.remove_identity_spiders());
        assert!(!d.spiders.contains_key(&z));
        assert_eq!(d.wires.len(), 1);
    }

    #[test]
    fn identity_spider_not_removed_if_phase_nonzero() {
        let mut d = StringDiagram::new();
        let b1 = d.add_spider(SpiderType::Boundary, 0.0);
        let z = d.add_spider(SpiderType::Z, PI / 4.0);
        let b2 = d.add_spider(SpiderType::Boundary, 0.0);
        d.add_wire(b1, z);
        d.add_wire(z, b2);
        assert!(!d.remove_identity_spiders());
        assert_eq!(d.spiders.len(), 3);
    }

    #[test]
    fn hadamard_changes_z_to_x() {
        let mut d = StringDiagram::new();
        let z = d.add_spider(SpiderType::Z, PI / 3.0);
        let h = d.add_spider(SpiderType::Hadamard, 0.0);
        let b = d.add_spider(SpiderType::Boundary, 0.0);
        d.add_wire(z, h);
        d.add_wire(h, b);
        assert!(d.apply_color_change_rule());
        assert_eq!(d.spiders.get(&z).unwrap().spider_type, SpiderType::X);
        assert!(!d.spiders.contains_key(&h));
    }

    #[test]
    fn amplitude_empty_diagram_is_one() {
        let d = StringDiagram::new();
        assert_eq!(d.evaluate_amplitude(), Some(1.0));
    }

    #[test]
    fn amplitude_single_z_pi_is_minus_one() {
        let mut d = StringDiagram::new();
        d.add_spider(SpiderType::Z, PI);
        let a = d.evaluate_amplitude().unwrap();
        assert!((a - (-1.0)).abs() < 1e-9, "cos(pi) = -1");
    }

    #[test]
    fn amplitude_ignores_x_spiders() {
        let mut d = StringDiagram::new();
        d.add_spider(SpiderType::X, PI);
        let a = d.evaluate_amplitude().unwrap();
        assert!((a - 1.0).abs() < 1e-9, "X spiders do not contribute");
    }

    #[test]
    fn amplitude_returns_none_for_large_diagrams() {
        let mut d = StringDiagram::new();
        {
            let mut __iter = (0..201).into_iter();
            loop {
                match __iter.next() {
                    Some(_) => {
                        d.add_spider(SpiderType::Z, PI / 4.0);
                    }
                    None => break,
                }
            }
        }
        assert_eq!(
            d.evaluate_amplitude(),
            None,
            ">200 internal nodes blocks readout"
        );
    }

    #[test]
    fn simplify_chain_of_identity_z_spiders() {
        let mut d = StringDiagram::new();
        let b1 = d.add_spider(SpiderType::Boundary, 0.0);
        let z1 = d.add_spider(SpiderType::Z, 0.0);
        let z2 = d.add_spider(SpiderType::Z, 0.0);
        let z3 = d.add_spider(SpiderType::Z, 0.0);
        let b2 = d.add_spider(SpiderType::Boundary, 0.0);
        d.add_wire(b1, z1);
        d.add_wire(z1, z2);
        d.add_wire(z2, z3);
        d.add_wire(z3, b2);
        let steps = d.simplify();
        assert!(steps > 0);
        let internal = d
            .spiders
            .values()
            .filter(|s| s.spider_type != SpiderType::Boundary)
            .count();
        assert_eq!(internal, 0, "all identity Z spiders removed");
    }

    #[test]
    fn euler_decomposition_replaces_hadamard() {
        let mut d = StringDiagram::new();
        let b1 = d.add_spider(SpiderType::Boundary, 0.0);
        let h = d.add_spider(SpiderType::Hadamard, 0.0);
        let b2 = d.add_spider(SpiderType::Boundary, 0.0);
        d.add_wire(b1, h);
        d.add_wire(h, b2);
        assert!(d.apply_euler_decomposition());
        assert!(!d.spiders.contains_key(&h));
        let z_count = d
            .spiders
            .values()
            .filter(|s| s.spider_type == SpiderType::Z)
            .count();
        let x_count = d
            .spiders
            .values()
            .filter(|s| s.spider_type == SpiderType::X)
            .count();
        assert_eq!(z_count, 2);
        assert_eq!(x_count, 1);
    }

    #[test]
    fn magic_state_cancellation_zeroes_t_gate_phase() {
        let mut d = StringDiagram::new();
        let z = d.add_spider(SpiderType::Z, PI / 4.0); // T gate
        let w = d.add_spider(SpiderType::W, 0.0);
        d.add_wire(z, w);
        assert!(d.apply_magic_state_cancellation());
        let z_spider = d.spiders.get(&z).unwrap();
        assert!((z_spider.phase).abs() < 1e-9, "T-gate phase cancelled");
        assert!(!d.spiders.contains_key(&w));
    }
}
