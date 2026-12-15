pub trait Functor1 {
    type Wrap<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        A: 'static,
        F: FnMut(A) -> B + 'static;
}

pub struct VecF;

impl Functor1 for VecF {
    type Wrap<A> = Vec<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        A: 'static,
        F: FnMut(A) -> B + 'static,
    {
        fa.into_iter().map(f).collect()
    }
}

pub struct OptionF;

impl Functor1 for OptionF {
    type Wrap<A> = Option<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        A: 'static,
        F: FnMut(A) -> B + 'static,
    {
        fa.map(f)
    }
}
