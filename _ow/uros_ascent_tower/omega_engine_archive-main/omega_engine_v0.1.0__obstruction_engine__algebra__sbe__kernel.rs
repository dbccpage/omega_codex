pub struct BigramFeatureMap {
    pub dim: usize,
    pub binner: Box<dyn Fn(char) -> usize + Send + Sync>,
}

impl BigramFeatureMap {
    pub fn default() -> Self {
        Self {
            dim: 28,
            binner: Box::new(crate::obstruction_engine::algebra::sbe::encoders::default_char_binner),
        }
    }
}
