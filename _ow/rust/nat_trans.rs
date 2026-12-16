use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NatTrans {
    pub components: HashMap<String, String>,
    pub name: String,
    pub source_functor: String,
    pub target_functor: String,
}

impl NatTrans {
    pub fn new(
        name: &str,
        source_functor: &str,
        target_functor: &str,
        components: HashMap<String, String>,
    ) -> Self {
        Self {
            components,
            name: name.to_string(),
            source_functor: source_functor.to_string(),
            target_functor: target_functor.to_string(),
        }
    }
}
