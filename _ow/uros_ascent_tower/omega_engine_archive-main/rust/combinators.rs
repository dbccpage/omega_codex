pub fn b_combinator<F, G, A, B, C>(f: F, g: G) -> impl Fn(A) -> C
where
    F: Fn(B) -> C + Copy,
    G: Fn(A) -> B + Copy,
{
    move |x| f(g(x))
}

pub fn s_combinator<F, G, H, A, B, C>(f: F, g: G) -> impl Fn(A) -> C
where
    F: Fn(A) -> H,
    G: Fn(A) -> B,
    H: Fn(B) -> C,
    A: Copy,
{
    move |x| {
        let fx = f(x);
        let gx = g(x);
        fx(gx)
    }
}
