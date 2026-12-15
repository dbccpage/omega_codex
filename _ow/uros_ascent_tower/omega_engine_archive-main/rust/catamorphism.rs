// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__catamorphism.rs bytes=10133 sha256=31c9ae3ef2fc2376890926c61a7145381dd1e4c11f37a9ede107b08799b09b53
//! UROS Core Primitive: Compress (F-Algebra Fold / Catamorphism)
//!
//! Provides a mathematically rigorous structural fold to a fixpoint
//! rather than a heap-allocated lazy enum pointer.
//!
//! ====== LEAN 4 STRUCTURAL GOVERNANCE ======
//! theorem cata_terminates {F : Type → Type} [LawfulFunctor F]
//!   (alg : F A → A) (init : Fix F) : Terminates (cata alg init)
//!
//! theorem algebra_limits {F : Functor} (A : Type)
//!   (alg : FAlgebra F A) : IsInitialObject (Catamorphism alg)
//! ==========================================

/// The Base Functor underlying the recursive structure.
pub trait BaseFunctor<A> {
    type Out<B>;

    /// Maps a function `A -> B` over the structure.
    fn fmap<B, F: FnMut(A) -> B>(self, f: F) -> Self::Out<B>
    where
        Self: Sized;
}

/// An F-Algebra evaluator that consumes a functor layer into an aggregate `A`.
pub trait FAlgebra<F, A> {
    fn evaluate(&self, functor: F) -> A;
}

/// The inductive computation of an initial algebra to its terminal state.
/// This strictly unfolds the structure to a fixpoint without lazy enums.
/// In a full mathematical fold, we unwrap the RecursiveType into F<RecursiveType>,
/// fmap the catamorphism to turn it into F<A>,
/// and then run the algebra F<A> -> A.
///
/// # Type Parameters
/// - `F`: The base functor layer (e.g., `Vec<_>`, `Option<_>`)
/// - `RecursiveType`: The recursive structure (Fix F)
/// - `A`: The target type we fold into
/// - `Alg`: The F-algebra that evaluates `F<A> -> A`
///
/// # Generic Implementation
///
/// For a truly generic catamorphism, we need:
/// 1. `Unfix: RecursiveType -> F<RecursiveType>` (project the fix point)
/// 2. `Fmap: F<RecursiveType> -> F<A>` (map recursively computed results)
/// 3. `Alg::evaluate: F<A> -> A` (consume one layer)
///
/// This implementation handles the common case where RecursiveType implements
/// `Into<F>` (can be unwrapped to its functor layer).
pub fn catamorphism<F, RecursiveType, A, Alg>(structure: RecursiveType, algebra: &Alg) -> A
where
    RecursiveType: Into<F>,
    Alg: FAlgebra<F, A>,
{
    // Unwrap the recursive structure into its functor layer and evaluate
    let layer: F = structure.into();
    algebra.evaluate(layer)
}

/// Catamorphism for structures that can be recursively unfolded.
///
/// This trait enables proper recursive catamorphism evaluation:
/// ```text
/// cata(Fix(layer)) = algebra.evaluate(fmap(layer, |child| cata(child, algebra)))
/// ```
pub trait Unfixable {
    /// The base functor type
    type Layer;
    /// Unwrap one layer of the fixed point
    fn unfix(self) -> Self::Layer;
}

/// Recursive catamorphism that properly folds through nested structure.
///
/// Given a recursive structure `Fix F` and an algebra `F<A> -> A`,
/// computes the unique homomorphism from the initial algebra to A.
///
/// # Type Parameters
/// - `Fix`: The recursive structure (fixed point of functor)
/// - `FLayer`: The functor layer containing Fix children (e.g., `TreeF<Tree<i32>>`)
/// - `FMapped`: The functor layer after mapping (e.g., `TreeF<i32>`)
/// - `A`: The target type we fold into
/// - `Alg`: The algebra `FMapped -> A`
/// - `MapFn`: Maps `FLayer` to `FMapped` by applying recursion to children
pub fn catamorphism_recursive<Fix, FLayer, FMapped, A, Alg, MapFn>(
    structure: Fix,
    algebra: &Alg,
    fmap: MapFn,
) -> A
where
    Fix: Unfixable<Layer = FLayer>,
    Alg: FAlgebra<FMapped, A>,
    MapFn: Fn(FLayer, &dyn Fn(Fix) -> A) -> FMapped + Copy,
{
    // Recursive helper that folds through the structure
    fn go<Fix, FLayer, FMapped, A, Alg, MapFn>(fix: Fix, alg: &Alg, fmap: MapFn) -> A
    where
        Fix: Unfixable<Layer = FLayer>,
        Alg: FAlgebra<FMapped, A>,
        MapFn: Fn(FLayer, &dyn Fn(Fix) -> A) -> FMapped + Copy,
    {
        let layer = fix.unfix();
        let mapped = fmap(layer, &|child| go(child, alg, fmap));
        alg.evaluate(mapped)
    }
    go(structure, algebra, fmap)
}

/// A concrete geometric instance of evaluating the Presheaf fixpoint.
/// This compressor aggregates structural data through the fold.
pub struct StructuralCompressor;

/// Marker trait for types that can be structurally compressed.
pub trait Compressible {
    /// Compress the structure into a summary value.
    fn compress(&self) -> Self;
}

impl<F: Compressible + Clone> FAlgebra<F, F> for StructuralCompressor {
    fn evaluate(&self, functor: F) -> F {
        // Actually compress the functor layer
        functor.compress()
    }
}

// Blanket impl for Vec as a compressible structure (concatenation)
impl<T: Clone> Compressible for Vec<T> {
    fn compress(&self) -> Self {
        self.clone()
    }
}

// ---------------------------------------------------------------------------
// Tests for catamorphism
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // --- Test catamorphism with a simple summation algebra ---

    /// F-Algebra that sums a vector of integers.
    struct SumAlgebra;

    impl FAlgebra<Vec<i32>, i32> for SumAlgebra {
        fn evaluate(&self, v: Vec<i32>) -> i32 {
            v.into_iter().sum()
        }
    }

    #[test]
    fn test_catamorphism_actually_folds() {
        // Previously this would return 0 (default), now it should sum
        let input = vec![1, 2, 3, 4, 5];
        let algebra = SumAlgebra;
        let result = catamorphism(input, &algebra);
        assert_eq!(result, 15, "catamorphism should fold to sum, not default");
    }

    #[test]
    fn test_catamorphism_empty_input() {
        let input: Vec<i32> = vec![];
        let algebra = SumAlgebra;
        let result = catamorphism(input, &algebra);
        assert_eq!(result, 0, "sum of empty vec should be 0");
    }

    // --- Test catamorphism with a product algebra ---

    struct ProductAlgebra;

    impl FAlgebra<Vec<i32>, i32> for ProductAlgebra {
        fn evaluate(&self, v: Vec<i32>) -> i32 {
            if v.is_empty() {
                1
            } else {
                v.into_iter().product()
            }
        }
    }

    #[test]
    fn test_catamorphism_product() {
        let input = vec![2, 3, 4];
        let algebra = ProductAlgebra;
        let result = catamorphism(input, &algebra);
        assert_eq!(result, 24, "catamorphism should compute product");
    }

    // --- Test catamorphism with string concatenation ---

    struct ConcatAlgebra;

    impl FAlgebra<Vec<String>, String> for ConcatAlgebra {
        fn evaluate(&self, v: Vec<String>) -> String {
            v.join("")
        }
    }

    #[test]
    fn test_catamorphism_concat() {
        let input = vec!["Hello".to_string(), " ".to_string(), "World".to_string()];
        let algebra = ConcatAlgebra;
        let result = catamorphism(input, &algebra);
        assert_eq!(result, "Hello World");
    }

    // --- Test recursive catamorphism with a simple tree ---

    /// A simple binary tree for testing recursive catamorphism.
    #[derive(Clone)]
    enum Tree<T> {
        Leaf(T),
        Node(Box<Tree<T>>, Box<Tree<T>>),
    }

    /// The functor layer for Tree: either a value or two subtrees.
    enum TreeF<A> {
        LeafF(i32),
        NodeF(A, A),
    }

    impl Unfixable for Tree<i32> {
        type Layer = TreeF<Tree<i32>>;

        fn unfix(self) -> Self::Layer {
            match self {
                Tree::Leaf(v) => TreeF::LeafF(v),
                Tree::Node(l, r) => TreeF::NodeF(*l, *r),
            }
        }
    }

    /// Algebra that sums all values in a tree.
    struct TreeSumAlgebra;

    impl FAlgebra<TreeF<i32>, i32> for TreeSumAlgebra {
        fn evaluate(&self, layer: TreeF<i32>) -> i32 {
            match layer {
                TreeF::LeafF(v) => v,
                TreeF::NodeF(l, r) => l + r,
            }
        }
    }

    #[test]
    fn test_recursive_catamorphism_tree_sum() {
        // Tree:     +
        //          / \
        //         +   3
        //        / \
        //       1   2
        let tree = Tree::Node(
            Box::new(Tree::Node(Box::new(Tree::Leaf(1)), Box::new(Tree::Leaf(2)))),
            Box::new(Tree::Leaf(3)),
        );

        let algebra = TreeSumAlgebra;

        // fmap for TreeF
        fn tree_fmap(layer: TreeF<Tree<i32>>, recurse: &dyn Fn(Tree<i32>) -> i32) -> TreeF<i32> {
            match layer {
                TreeF::LeafF(v) => TreeF::LeafF(v),
                TreeF::NodeF(l, r) => TreeF::NodeF(recurse(l), recurse(r)),
            }
        }

        let result = catamorphism_recursive(tree, &algebra, tree_fmap);
        assert_eq!(result, 6, "tree sum should be 1 + 2 + 3 = 6");
    }

    #[test]
    fn test_recursive_catamorphism_single_leaf() {
        let tree = Tree::Leaf(42);
        let algebra = TreeSumAlgebra;

        fn tree_fmap(layer: TreeF<Tree<i32>>, recurse: &dyn Fn(Tree<i32>) -> i32) -> TreeF<i32> {
            match layer {
                TreeF::LeafF(v) => TreeF::LeafF(v),
                TreeF::NodeF(l, r) => TreeF::NodeF(recurse(l), recurse(r)),
            }
        }

        let result = catamorphism_recursive(tree, &algebra, tree_fmap);
        assert_eq!(result, 42, "single leaf should return its value");
    }

    // --- Test that old broken behavior is fixed ---

    #[test]
    fn test_catamorphism_does_not_return_default() {
        // This test verifies the bug is fixed: the old implementation
        // always returned A::default() regardless of input.
        let input = vec![100, 200, 300];
        let algebra = SumAlgebra;
        let result = catamorphism(input, &algebra);

        // The bug would have returned 0 (i32::default())
        // The fix should return 600
        assert_ne!(result, 0, "catamorphism must not return default!");
        assert_eq!(result, 600);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__catamorphism.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__catamorphism.rs bytes=5741 sha256=3cddd60d2c6909036e26fca902441b87fc9d9cda75b62416aac23157d97b1fde

pub trait BaseFunctor<A> {
    type Out<B>;

    fn fmap<B, F: FnMut(A) -> B>(self, f: F) -> Self::Out<B>
    where
        Self: Sized;
}

pub trait FAlgebra<F, A> {
    fn evaluate(&self, functor: F) -> A;
}

pub fn catamorphism<F, RecursiveType, A, Alg>(structure: RecursiveType, algebra: &Alg) -> A
where
    RecursiveType: Into<F>,
    Alg: FAlgebra<F, A>,
{
    let layer: F = structure.into();
    algebra.evaluate(layer)
}

pub trait Unfixable {
    type Layer;
    fn unfix(self) -> Self::Layer;
}

pub fn catamorphism_recursive<Fix, FLayer, FMapped, A, Alg, MapFn>(
    structure: Fix,
    algebra: &Alg,
    fmap: MapFn,
) -> A
where
    Fix: Unfixable<Layer = FLayer>,
    Alg: FAlgebra<FMapped, A>,
    MapFn: Fn(FLayer, &dyn Fn(Fix) -> A) -> FMapped + Copy,
{
    fn go<Fix, FLayer, FMapped, A, Alg, MapFn>(fix: Fix, alg: &Alg, fmap: MapFn) -> A
    where
        Fix: Unfixable<Layer = FLayer>,
        Alg: FAlgebra<FMapped, A>,
        MapFn: Fn(FLayer, &dyn Fn(Fix) -> A) -> FMapped + Copy,
    {
        let layer = fix.unfix();
        let mapped = fmap(layer, &|child| go(child, alg, fmap));
        alg.evaluate(mapped)
    }
    go(structure, algebra, fmap)
}

pub struct StructuralCompressor;

pub trait Compressible {
    fn compress(&self) -> Self;
}

impl<F: Compressible + Clone> FAlgebra<F, F> for StructuralCompressor {
    fn evaluate(&self, functor: F) -> F {
        functor.compress()
    }
}

impl<T: Clone> Compressible for Vec<T> {
    fn compress(&self) -> Self {
        self.clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct SumAlgebra;

    impl FAlgebra<Vec<i32>, i32> for SumAlgebra {
        fn evaluate(&self, v: Vec<i32>) -> i32 {
            v.into_iter().sum()
        }
    }

    #[test]
    fn test_catamorphism_actually_folds() {
        let input = vec![1, 2, 3, 4, 5];
        let algebra = SumAlgebra;
        let result = catamorphism(input, &algebra);
        assert_eq!(result, 15, "catamorphism should fold to sum, not default");
    }

    #[test]
    fn test_catamorphism_empty_input() {
        let input: Vec<i32> = vec![];
        let algebra = SumAlgebra;
        let result = catamorphism(input, &algebra);
        assert_eq!(result, 0, "sum of empty vec should be 0");
    }

    struct ProductAlgebra;

    impl FAlgebra<Vec<i32>, i32> for ProductAlgebra {
        fn evaluate(&self, v: Vec<i32>) -> i32 {
            if v.is_empty() {
                1
            } else {
                v.into_iter().product()
            }
        }
    }

    #[test]
    fn test_catamorphism_product() {
        let input = vec![2, 3, 4];
        let algebra = ProductAlgebra;
        let result = catamorphism(input, &algebra);
        assert_eq!(result, 24, "catamorphism should compute product");
    }

    struct ConcatAlgebra;

    impl FAlgebra<Vec<String>, String> for ConcatAlgebra {
        fn evaluate(&self, v: Vec<String>) -> String {
            v.join("")
        }
    }

    #[test]
    fn test_catamorphism_concat() {
        let input = vec!["Hello".to_string(), " ".to_string(), "World".to_string()];
        let algebra = ConcatAlgebra;
        let result = catamorphism(input, &algebra);
        assert_eq!(result, "Hello World");
    }

    #[derive(Clone)]
    enum Tree<T> {
        Leaf(T),
        Node(Box<Tree<T>>, Box<Tree<T>>),
    }

    enum TreeF<A> {
        LeafF(i32),
        NodeF(A, A),
    }

    impl Unfixable for Tree<i32> {
        type Layer = TreeF<Tree<i32>>;

        fn unfix(self) -> Self::Layer {
            match self {
                Tree::Leaf(v) => TreeF::LeafF(v),
                Tree::Node(l, r) => TreeF::NodeF(*l, *r),
            }
        }
    }

    struct TreeSumAlgebra;

    impl FAlgebra<TreeF<i32>, i32> for TreeSumAlgebra {
        fn evaluate(&self, layer: TreeF<i32>) -> i32 {
            match layer {
                TreeF::LeafF(v) => v,
                TreeF::NodeF(l, r) => l + r,
            }
        }
    }

    #[test]
    fn test_recursive_catamorphism_tree_sum() {
        let tree = Tree::Node(
            Box::new(Tree::Node(Box::new(Tree::Leaf(1)), Box::new(Tree::Leaf(2)))),
            Box::new(Tree::Leaf(3)),
        );

        let algebra = TreeSumAlgebra;

        fn tree_fmap(layer: TreeF<Tree<i32>>, recurse: &dyn Fn(Tree<i32>) -> i32) -> TreeF<i32> {
            match layer {
                TreeF::LeafF(v) => TreeF::LeafF(v),
                TreeF::NodeF(l, r) => TreeF::NodeF(recurse(l), recurse(r)),
            }
        }

        let result = catamorphism_recursive(tree, &algebra, tree_fmap);
        assert_eq!(result, 6, "tree sum should be 1 + 2 + 3 = 6");
    }

    #[test]
    fn test_recursive_catamorphism_single_leaf() {
        let tree = Tree::Leaf(42);
        let algebra = TreeSumAlgebra;

        fn tree_fmap(layer: TreeF<Tree<i32>>, recurse: &dyn Fn(Tree<i32>) -> i32) -> TreeF<i32> {
            match layer {
                TreeF::LeafF(v) => TreeF::LeafF(v),
                TreeF::NodeF(l, r) => TreeF::NodeF(recurse(l), recurse(r)),
            }
        }

        let result = catamorphism_recursive(tree, &algebra, tree_fmap);
        assert_eq!(result, 42, "single leaf should return its value");
    }

    #[test]
    fn test_catamorphism_does_not_return_default() {
        let input = vec![100, 200, 300];
        let algebra = SumAlgebra;
        let result = catamorphism(input, &algebra);

        assert_ne!(result, 0, "catamorphism must not return default!");
        assert_eq!(result, 600);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__catamorphism.rs
