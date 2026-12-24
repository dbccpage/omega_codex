pub trait Choice<A> {
    fn collect(xs: impl IntoIterator<Item = Option<Vec<A>>>) -> Vec<A>;
}

pub struct CollectPresent;

impl<A> Choice<A> for CollectPresent {
    fn collect(xs: impl IntoIterator<Item = Option<Vec<A>>>) -> Vec<A> {
        xs.into_iter().flatten().flatten().collect()
    }
}
