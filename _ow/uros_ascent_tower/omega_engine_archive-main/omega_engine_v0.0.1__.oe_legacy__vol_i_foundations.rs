

#[derive(Debug, Clone, PartialEq)]
pub struct TriangleLengths {
    pub a: f64,
    pub b: f64,
    pub c: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CartesianPoint {
    pub x: f64,
    pub y: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FractalScaling {
    pub self_similar_pieces: usize,
    pub scaling_factor: f64,
}

pub fn bounds_satisfy_triangle(lengths: &TriangleLengths) -> bool {
    [
        (lengths.a + lengths.b) > lengths.c,
        (lengths.a + lengths.c) > lengths.b,
        (lengths.b + lengths.c) > lengths.a,
    ]
    .iter()
    .all(|&condition_met| condition_met)
}

pub fn simplicial_area(p: &CartesianPoint, q: &CartesianPoint, r: &CartesianPoint) -> f64 {
    (0.5 * ((q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x))).abs()
}

pub fn hausdorff_fractal_dimension(fractal: &FractalScaling) -> f64 {
    (fractal.self_similar_pieces as f64).ln() / fractal.scaling_factor.ln()
}
