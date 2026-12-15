// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__profunctor.rs bytes=4649 sha256=3b4e8b4989c83bd36701de142053cec7023d9fdfc12d987dd1c610920b999fef
//! --- yaml
//! title: profunctor
//! file_name: profunctor.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/profunctor.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 0334ef4715fc0ef91fccedd45daec33cc40506035922425e087cbc2c70bc61ca
//! version: 1
//! ---

//! Profunctor2: binary type constructor with dimap.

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

/// Example profunctor: functions (A -> B)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_profunctor_identity_law() {
        // dimap id id == id
        // For Function: (A -> B)
        // dimap(f, id, id) should be equivalent to f.

        let f = Box::new(|x: i32| x + 1);
        let id_pre = |x: i32| x;
        let id_post = |x: i32| x;

        // dimap pre-composes with id_pre (id) and post-composes with id_post (id)
        let dimapped = Function::dimap(f, id_pre, id_post);

        assert_eq!(dimapped(10), 11);
    }

    #[test]
    fn test_profunctor_composition_law() {
        // dimap (f . g) (h . i) == dimap g h . dimap f i

        let core = Box::new(|x: String| x.len()); // String -> usize

        // Pre-composition:
        let pre1 = |x: i32| x.to_string(); // i32 -> String
        let pre2 = |y: bool| if y { 100 } else { 0 }; // bool -> i32

        // Post-composition:
        let post1 = |n: usize| n * 2; // usize -> usize
        let post2 = |n: usize| n + 1; // usize -> usize

        // Left side: Single dimap with composed functions
        // dimap (pre1 . pre2) (post2 . post1)
        let dimap_setup = Function::dimap(
            core.clone(),
            move |b: bool| pre1(pre2(b)),    // bool -> String
            move |n: usize| post2(post1(n)), // usize -> usize
        );

        // Right side: Nested dimaps
        // dimap pre1 post1 . dimap pre2 post2 ??
        // Wait, dimap is contravariant in first arg.
        // dimap (g . f) h = dimap f h . dimap g id ?
        // Standard law: dimap u v . dimap f g = dimap (f . u) (v . g)

        // Step 1: inner dimap
        let step1 = Function::dimap(core, pre1, post1);
        // Step 2: outer dimap
        let column_dimap = Function::dimap(step1, pre2, post2);

        assert_eq!(dimap_setup(true), column_dimap(true));
        assert_eq!(dimap_setup(false), column_dimap(false));
    }

    #[test]
    fn test_profunctor_contravariant_in_first_arg() {
        // dimap with non-trivial pre (contravariant): input transformed before core
        let core: Box<dyn Fn(i32) -> i32> = Box::new(|x| x + 10);
        let dimapped = Function::dimap(core, |s: &str| s.len() as i32, |x| x);
        assert_eq!(dimapped("hello"), 15); // len("hello")=5, 5+10=15
        assert_eq!(dimapped(""), 10); // len("")=0, 0+10=10
    }

    #[test]
    fn test_profunctor_covariant_in_second_arg() {
        // dimap with non-trivial post (covariant): output transformed after core
        let core: Box<dyn Fn(i32) -> i32> = Box::new(|x| x * 2);
        let dimapped = Function::dimap(core, |x: i32| x, |y: i32| format!("result={}", y));
        assert_eq!(dimapped(5), "result=10");
    }

    #[test]
    fn test_profunctor_type_changing_dimap() {
        // Full type change: String -> usize via bool -> f64
        let core: Box<dyn Fn(String) -> usize> = Box::new(|s| s.len());
        let dimapped = Function::dimap(
            core,
            |b: bool| {
                if b {
                    "yes".to_string()
                } else {
                    "no".to_string()
                }
            },
            |n: usize| n as f64 * 1.5,
        );
        assert!((dimapped(true) - 4.5).abs() < 1e-10); // len("yes")=3, 3*1.5=4.5
        assert!((dimapped(false) - 3.0).abs() < 1e-10); // len("no")=2, 2*1.5=3.0
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__profunctor.rs
// --- begin source: omega_engine_v0/profunctor.rs bytes=3155 sha256=5dc9b41462b829d0867c93d5d3af10a905ffcd18a420b494fe1bbbc7d2c482c8
//! --- yaml
//! title: profunctor
//! file_name: profunctor.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/profunctor.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Profunctor2: binary type constructor with dimap.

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

/// Example profunctor: functions (A -> B)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_profunctor_identity_law() {
        // dimap id id == id
        // For Function: (A -> B)
        // dimap(f, id, id) should be equivalent to f.
        
        let f = Box::new(|x: i32| x + 1);
        let id_pre = |x: i32| x;
        let id_post = |x: i32| x;
        
        // dimap pre-composes with id_pre (id) and post-composes with id_post (id)
        let dimapped = Function::dimap(f, id_pre, id_post);
        
        assert_eq!(dimapped(10), 11);
    }
    
    #[test]
    fn test_profunctor_composition_law() {
        // dimap (f . g) (h . i) == dimap g h . dimap f i 
        
        let core = Box::new(|x: String| x.len()); // String -> usize
        
        // Pre-composition:
        let pre1 = |x: i32| x.to_string(); // i32 -> String
        let pre2 = |y: bool| if y { 100 } else { 0 }; // bool -> i32
        
        // Post-composition:
        let post1 = |n: usize| n * 2; // usize -> usize
        let post2 = |n: usize| n + 1; // usize -> usize
        
        // Left side: Single dimap with composed functions
        // dimap (pre1 . pre2) (post2 . post1)
        let dimap_setup = Function::dimap(
            core.clone(),
            move |b: bool| pre1(pre2(b)), // bool -> String
            move |n: usize| post2(post1(n)) // usize -> usize
        );
        
        // Right side: Nested dimaps
        // dimap pre1 post1 . dimap pre2 post2 ?? 
        // Wait, dimap is contravariant in first arg.
        // dimap (g . f) h = dimap f h . dimap g id ?
        // Standard law: dimap u v . dimap f g = dimap (f . u) (v . g)
        
        // Step 1: inner dimap
        let step1 = Function::dimap(core, pre1, post1);
        // Step 2: outer dimap
        let column_dimap = Function::dimap(step1, pre2, post2);
        
        assert_eq!(dimap_setup(true), column_dimap(true));
        assert_eq!(dimap_setup(false), column_dimap(false));
    }
}
// --- end source: omega_engine_v0/profunctor.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__profunctor.rs bytes=751 sha256=fd4a549bb702286b0d3dfba17f01e26a6aea2726caac2ef2b07267dc36d8ecd4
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__profunctor.rs
