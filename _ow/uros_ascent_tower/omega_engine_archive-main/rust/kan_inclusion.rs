//! kan_inclusion.rs

use std::collections::HashMap;
use super::kan_site::Site;

#[derive(Clone)]
pub struct InclusionFunctor { 
    pub mapping: HashMap<String, String>, 
    pub domain: Site, 
    pub codomain: Site 
}

impl InclusionFunctor {
    pub fn apply_obj(&self, c: &str) -> Option<&str> { 
        self.mapping.get(c).map(|s| s.as_str()) 
    }
}
