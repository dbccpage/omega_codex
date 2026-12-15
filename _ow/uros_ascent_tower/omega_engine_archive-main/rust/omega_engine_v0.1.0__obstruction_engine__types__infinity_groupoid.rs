#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Site;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SignSheaf;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Poset;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct InfinityTopos;

impl InfinityTopos {
    pub fn sheaves(_site: &Site) -> Self {
        Self
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct TrivialityResult {
    pub trivial: bool,
}

pub type CechClass = TrivialityResult;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct GlobalSectionSpace {
    pub is_contractible: bool,
    pub has_global_section: bool,
}

impl GlobalSectionSpace {
    pub fn new(is_contractible: bool, has_global_section: bool) -> Self {
        Self {
            is_contractible,
            has_global_section,
        }
    }

    /// Construct a mock global section space for diagnostic streaming analysis.
    pub fn mock_constructor_task(is_contractible: bool, has_global_section: bool) -> Self {
        Self {
            is_contractible,
            has_global_section,
        }
    }
}
