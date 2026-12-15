use super::kan_inclusion::InclusionFunctor;
use super::kan_weighted_functor::WeightedFunctor;

pub struct UniversalKanSynthesis { 
    pub k: InclusionFunctor, 
    pub f: WeightedFunctor 
}

impl UniversalKanSynthesis {
    pub fn new(k: InclusionFunctor, f: WeightedFunctor) -> Self { 
        Self { k, f } 
    }
    
    fn internal_hom(a: f64, b: f64) -> f64 { 
        (1.0 - a + b).clamp(0.0, 1.0) 
    }
    
    pub fn left_kan(&self, d: &str) -> f64 {
        self.k.domain.objects.iter().map(|c| {
            let kc = self.k.apply_obj(c).unwrap_or("");
            self.k.codomain.hom(kc, d) * self.f.eval(c)
        }).fold(0.0, f64::max)
    }
    
    pub fn right_kan(&self, d: &str) -> f64 {
        self.k.domain.objects.iter().map(|c| {
            let kc = self.k.apply_obj(c).unwrap_or("");
            Self::internal_hom(self.k.codomain.hom(d, kc), self.f.eval(c))
        }).fold(1.0, f64::min)
    }
    
    pub fn adjunction_unit_deviation(&self) -> f64 {
        let lan = self.left_kan_global();
        let lan_f = WeightedFunctor { values: lan.values };
        let synth2 = UniversalKanSynthesis::new(self.k.clone(), lan_f);
        self.k.domain.objects.iter().map(|c| {
            let kc = self.k.apply_obj(c).unwrap_or("");
            let ran_kc = synth2.right_kan(kc);
            (ran_kc - self.f.eval(c)).abs()
        }).fold(0.0, f64::max)
    }
    
    fn left_kan_global(&self) -> WeightedFunctor {
        let values = self.k.codomain.objects.iter().map(|d| (d.clone(), self.left_kan(d))).collect();
        WeightedFunctor { values }
    }
    
    pub fn is_adjoint_equivalence(&self, epsilon: f64) -> bool { 
        self.adjunction_unit_deviation() < epsilon 
    }
}
