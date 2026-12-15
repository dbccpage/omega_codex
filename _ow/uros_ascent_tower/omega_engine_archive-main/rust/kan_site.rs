//! kan_site.rs

use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct Site { 
    pub objects: Vec<String>, 
    hom_weights: HashMap<(String, String), f64> 
}

impl Site {
    pub fn new(objects: Vec<&str>) -> Self {
        let mut hom = HashMap::new();
        for o in &objects { hom.insert((o.to_string(), o.to_string()), 1.0); }
        Self { objects: objects.into_iter().map(|s| s.to_string()).collect(), hom_weights: hom }
    }
    
    pub fn hom(&self, from: &str, to: &str) -> f64 {
        if from == to { 1.0 } else { *self.hom_weights.get(&(from.to_string(), to.to_string())).unwrap_or(&0.0) }
    }
}
