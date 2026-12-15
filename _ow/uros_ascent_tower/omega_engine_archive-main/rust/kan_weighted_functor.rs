//! kan_weighted_functor.rs

use std::collections::HashMap;

pub struct WeightedFunctor { 
    pub values: HashMap<String, f64> 
}

impl WeightedFunctor { 
    pub fn eval(&self, obj: &str) -> f64 { 
        *self.values.get(obj).unwrap_or(&0.0) 
    } 
}
