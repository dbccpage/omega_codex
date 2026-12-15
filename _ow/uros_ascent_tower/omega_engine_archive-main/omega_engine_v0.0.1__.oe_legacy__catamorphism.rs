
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
