
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Universe(pub u32);

#[derive(Debug, Clone)]
pub enum DepTy {
    Universe(Universe),
    Pi {
        var: String,
        domain: Box<DepTy>,
        codomain: Box<DepTy>,
    },
    Sigma {
        var: String,
        first: Box<DepTy>,
        second: Box<DepTy>,
    },
    Id {
        ty: Box<DepTy>,
        lhs: String,
        rhs: String,
    }, // identity/path type
    Base(String),
}

impl DepTy {
    pub fn pi(var: &str, dom: DepTy, cod: DepTy) -> Self {
        DepTy::Pi {
            var: var.to_string(),
            domain: Box::new(dom),
            codomain: Box::new(cod),
        }
    }
    pub fn sigma(var: &str, fst: DepTy, snd: DepTy) -> Self {
        DepTy::Sigma {
            var: var.to_string(),
            first: Box::new(fst),
            second: Box::new(snd),
        }
    }
    pub fn path_type(ty: DepTy, a: &str, b: &str) -> Self {
        DepTy::Id {
            ty: Box::new(ty),
            lhs: a.to_string(),
            rhs: b.to_string(),
        }
    }
    pub fn is_prop(&self) -> bool {
        matches!(self, DepTy::Id { .. }) // identity types are propositions in HoTT
    }
}

pub fn is_inhabited(ty: &DepTy) -> Option<bool> {
    match ty {
        DepTy::Universe(_) => Some(true), // Type is always inhabited (by any type)
        DepTy::Base(s) if s == "False" => Some(false), // ⊥ has no proof
        DepTy::Base(_) => None,           // unknown
        DepTy::Pi { .. } => None,         // depends on domain/codomain
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_pi_type() {
        let ty = DepTy::pi("x", DepTy::Base("ℕ".into()), DepTy::Base("Prop".into()));
        assert!(matches!(ty, DepTy::Pi { .. }));
    }
    #[test]
    fn test_false_uninhabited() {
        assert_eq!(is_inhabited(&DepTy::Base("False".into())), Some(false));
    }
}
