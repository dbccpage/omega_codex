#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObserverKind {
    RE_L1,
    MixedL21,
    QuantumTrace,
    Custom(String),
}

#[derive(Debug, Clone, PartialEq)]
pub struct ObserverSpec {
    pub kind: ObserverKind,
    pub r_cl_max: f64,
    pub eps: f64,
}

impl ObserverSpec {
    pub fn default_l1() -> Self {
        Self {
            kind: ObserverKind::RE_L1,
            r_cl_max: 1.0,
            eps: 1e-9,
        }
    }
}
