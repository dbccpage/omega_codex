#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Parity {
    Even,
    Odd,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct VecOb {
    pub dim: usize,
    pub name: String,
}

impl VecOb {
    pub fn new(dim: usize, name: &str) -> Self {
        Self {
            dim,
            name: name.to_string(),
        }
    }

    pub fn one() -> Self {
        Self::new(1, "I")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VecMor {
    pub src: VecOb,
    pub tgt: VecOb,
    pub name: String,
}

impl VecMor {
    pub fn new(src: VecOb, tgt: VecOb, name: &str) -> Self {
        Self {
            src,
            tgt,
            name: name.to_string(),
        }
    }

    pub fn identity(ob: &VecOb) -> Self {
        Self::new(ob.clone(), ob.clone(), &format!("id_{}", ob.name))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GradedOb {
    pub name: String,
    pub parity: Parity,
}

impl GradedOb {
    pub fn new(name: &str, parity: Parity) -> Self {
        Self {
            name: name.to_string(),
            parity,
        }
    }

    pub fn unit() -> Self {
        Self::new("I", Parity::Even)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GradedMor {
    pub src: GradedOb,
    pub tgt: GradedOb,
    pub parity: Parity,
    pub name: String,
    pub sign: i8,
}

impl GradedMor {
    pub fn new(src: GradedOb, tgt: GradedOb, parity: Parity, name: &str) -> Self {
        Self {
            src,
            tgt,
            parity,
            name: name.to_string(),
            sign: 1,
        }
    }

    pub fn with_sign(src: GradedOb, tgt: GradedOb, parity: Parity, name: &str, sign: i8) -> Self {
        Self {
            src,
            tgt,
            parity,
            name: name.to_string(),
            sign,
        }
    }

    pub fn identity(ob: &GradedOb) -> Self {
        Self::new(
            ob.clone(),
            ob.clone(),
            Parity::Even,
            &format!("id_{}", ob.name),
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ProdOb {
    pub left: String,
    pub right: String,
}

impl ProdOb {
    pub fn new(left: &str, right: &str) -> Self {
        ProdOb {
            left: left.to_string(),
            right: right.to_string(),
        }
    }

    pub fn terminal() -> Self {
        ProdOb {
            left: "*".to_string(),
            right: "*".to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProdMor {
    pub src: ProdOb,
    pub tgt: ProdOb,
    pub left: String,
    pub right: String,
}

impl ProdMor {
    pub fn new(src: ProdOb, tgt: ProdOb, left: &str, right: &str) -> Self {
        ProdMor {
            src,
            tgt,
            left: left.to_string(),
            right: right.to_string(),
        }
    }

    pub fn identity(ob: &ProdOb) -> Self {
        ProdMor {
            src: ob.clone(),
            tgt: ob.clone(),
            left: format!("id_{}", ob.left),
            right: format!("id_{}", ob.right),
        }
    }
}
