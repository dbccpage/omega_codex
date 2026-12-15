/// Pure data structure representing a sequence of morphism notation strings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MorphismArrow {
    pub name: String,
    pub source: String,
    pub target: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MathNotation {
    pub arrows: Vec<MorphismArrow>,
}
