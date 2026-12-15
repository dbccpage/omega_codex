pub trait Profunctor2 {
    type Wrap<A, B>;

    fn dimap<A, B: 'static, C: 'static, D, Pre, Post>(
        pbc: Self::Wrap<B, C>,
        pre: Pre,
        post: Post,
    ) -> Self::Wrap<A, D>
    where
        Pre: Fn(A) -> B + 'static,
        Post: Fn(C) -> D + 'static;
}

pub struct Function;

impl Profunctor2 for Function {
    type Wrap<A, B> = Box<dyn Fn(A) -> B>;

    fn dimap<A, B: 'static, C: 'static, D, Pre, Post>(
        pbc: Self::Wrap<B, C>,
        pre: Pre,
        post: Post,
    ) -> Self::Wrap<A, D>
    where
        Pre: Fn(A) -> B + 'static,
        Post: Fn(C) -> D + 'static,
    {
        Box::new(move |a: A| {
            let c = pbc(pre(a));
            post(c)
        })
    }
}
