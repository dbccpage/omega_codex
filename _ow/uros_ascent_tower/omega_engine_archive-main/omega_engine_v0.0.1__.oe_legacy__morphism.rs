
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArrowKind {
    Identity,
    Atom,
    Composite,
    Iso,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Arrow {
    pub name: String,
    pub source: String,
    pub target: String,
    pub kind: ArrowKind,
    pub depth: u32,
}

impl Arrow {
    pub fn new(name: &str, source: &str, target: &str) -> Self {
        Self {
            name: name.into(),
            source: source.into(),
            target: target.into(),
            kind: ArrowKind::Atom,
            depth: 0,
        }
    }

    pub fn identity(object: &str) -> Self {
        Self {
            name: format!("id_{}", object),
            source: object.into(),
            target: object.into(),
            kind: ArrowKind::Identity,
            depth: 0,
        }
    }

    pub fn compose(&self, other: &Arrow) -> Option<Arrow> {
        if self.target != other.source {
            return None;
        }
        Some(Arrow {
            name: format!("{}∘{}", other.name, self.name),
            source: self.source.clone(),
            target: other.target.clone(),
            kind: ArrowKind::Composite,
            depth: self.depth.max(other.depth) + 1,
        })
    }

    pub fn is_identity(&self) -> bool {
        self.kind == ArrowKind::Identity
    }

    pub fn is_endo(&self) -> bool {
        self.source == self.target
    }
}

impl fmt::Display for Arrow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {} → {}", self.name, self.source, self.target)
    }
}

pub trait HasArrow {
    fn arrow(&self) -> &Arrow;

    fn source(&self) -> &str {
        &self.arrow().source
    }
    fn target(&self) -> &str {
        &self.arrow().target
    }
    fn is_identity(&self) -> bool {
        self.arrow().is_identity()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_arrow_compose() {
        let f = Arrow::new("f", "A", "B");
        let g = Arrow::new("g", "B", "C");
        let gf = f.compose(&g).unwrap();
        assert_eq!(gf.source, "A");
        assert_eq!(gf.target, "C");
        assert_eq!(gf.kind, ArrowKind::Composite);
        assert_eq!(gf.depth, 1);
    }

    #[test]
    fn test_arrow_type_mismatch() {
        let f = Arrow::new("f", "A", "B");
        let h = Arrow::new("h", "C", "D");
        assert!(f.compose(&h).is_none());
    }

    #[test]
    fn test_identity_left() {
        let id = Arrow::identity("A");
        let f = Arrow::new("f", "A", "B");
        let composed = id.compose(&f).unwrap();
        assert_eq!(composed.source, "A");
        assert_eq!(composed.target, "B");
    }

    #[test]
    fn test_identity_right() {
        let f = Arrow::new("f", "A", "B");
        let id = Arrow::identity("B");
        let composed = f.compose(&id).unwrap();
        assert_eq!(composed.source, "A");
        assert_eq!(composed.target, "B");
    }

    #[test]
    fn test_associativity() {
        let f = Arrow::new("f", "A", "B");
        let g = Arrow::new("g", "B", "C");
        let h = Arrow::new("h", "C", "D");

        let hg = g.compose(&h).unwrap();
        let hg_f = f.compose(&hg).unwrap();

        let gf = f.compose(&g).unwrap();
        let h_gf = gf.compose(&h).unwrap();

        assert_eq!(hg_f.source, h_gf.source);
        assert_eq!(hg_f.target, h_gf.target);
    }

    #[test]
    fn test_endo_detection() {
        let endo = Arrow::new("twist", "V", "V");
        assert!(endo.is_endo());
        let non_endo = Arrow::new("f", "A", "B");
        assert!(!non_endo.is_endo());
    }

    #[test]
    fn test_display() {
        let f = Arrow::new("f", "A", "B");
        assert_eq!(format!("{}", f), "f: A → B");
    }
}
