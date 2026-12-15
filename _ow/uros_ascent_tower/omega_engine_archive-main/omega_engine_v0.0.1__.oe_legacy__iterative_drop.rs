
pub trait IterativeDrop: Sized {
    fn take_children(&mut self) -> Vec<Self>;
}

pub fn iterative_drop<T: IterativeDrop>(root: &mut T) {
    let mut worklist = root.take_children();
    while let Some(mut node) = worklist.pop() {
        worklist.extend(node.take_children());
        drop(node);
    }
}

pub struct RecursiveTree<T> {
    pub value: T,
    pub children: Vec<RecursiveTree<T>>,
}

impl<T> RecursiveTree<T> {
    pub fn leaf(value: T) -> Self {
        RecursiveTree {
            value,
            children: Vec::new(),
        }
    }

    pub fn node(value: T, children: Vec<RecursiveTree<T>>) -> Self {
        RecursiveTree { value, children }
    }

    pub fn depth(&self) -> usize {
        if self.children.is_empty() {
            1
        } else {
            let mut max_depth = 0usize;
            let mut stack: Vec<(&RecursiveTree<T>, usize)> = vec![(self, 1)];
            while let Some((node, d)) = stack.pop() {
                if d > max_depth {
                    max_depth = d;
                }
                for child in &node.children {
                    stack.push((child, d + 1));
                }
            }
            max_depth
        }
    }

    pub fn size(&self) -> usize {
        let mut count = 0usize;
        let mut stack: Vec<&RecursiveTree<T>> = vec![self];
        while let Some(node) = stack.pop() {
            count += 1;
            for child in &node.children {
                stack.push(child);
            }
        }
        count
    }

    pub fn map<U: Default, F: FnMut(&T) -> U>(&self, mut f: F) -> RecursiveTree<U> {
        struct Pending<'a, T> {
            node: &'a RecursiveTree<T>,
            parent_idx: Option<usize>,
        }

        let mut result_nodes: Vec<(U, Vec<usize>)> = Vec::new();
        let mut queue: Vec<Pending<T>> = vec![Pending {
            node: self,
            parent_idx: None,
        }];

        while let Some(Pending { node, parent_idx }) = queue.pop() {
            let idx = result_nodes.len();
            result_nodes.push((f(&node.value), Vec::new()));
            if let Some(pidx) = parent_idx {
                result_nodes[pidx].1.push(idx);
            }
            for child in node.children.iter().rev() {
                queue.push(Pending {
                    node: child,
                    parent_idx: Some(idx),
                });
            }
        }

        fn build<U>(nodes: &mut Vec<(U, Vec<usize>)>, idx: usize) -> RecursiveTree<U>
        where
            U: Default,
        {
            let child_indices = std::mem::take(&mut nodes[idx].1);
            let children: Vec<RecursiveTree<U>> = child_indices
                .into_iter()
                .map(|ci| build(nodes, ci))
                .collect();
            let value = std::mem::take(&mut nodes[idx].0);
            RecursiveTree { value, children }
        }

        if result_nodes.is_empty() {
            RecursiveTree {
                value: f(&self.value),
                children: Vec::new(),
            }
        } else {
            build::<U>(&mut result_nodes, 0)
        }
    }
}

impl<T> IterativeDrop for RecursiveTree<T> {
    fn take_children(&mut self) -> Vec<Self> {
        std::mem::take(&mut self.children)
    }
}

impl<T> Drop for RecursiveTree<T> {
    fn drop(&mut self) {
        iterative_drop(self);
    }
}

pub fn build_deep_chain<T: Clone>(value: T, depth: usize) -> RecursiveTree<T> {
    if depth == 0 {
        return RecursiveTree::leaf(value);
    }
    let mut current = RecursiveTree::leaf(value.clone());
    for _ in 1..depth {
        current = RecursiveTree::node(value.clone(), vec![current]);
    }
    current
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_leaf_depth_and_size() {
        let t: RecursiveTree<i32> = RecursiveTree::leaf(42);
        assert_eq!(t.depth(), 1);
        assert_eq!(t.size(), 1);
    }

    #[test]
    fn test_shallow_tree() {
        let t = RecursiveTree::node(1, vec![RecursiveTree::leaf(2), RecursiveTree::leaf(3)]);
        assert_eq!(t.depth(), 2);
        assert_eq!(t.size(), 3);
    }

    #[test]
    fn test_deep_chain_does_not_overflow_on_drop() {
        let chain = build_deep_chain(0u8, 100_000);
        assert_eq!(chain.depth(), 100_000);
        assert_eq!(chain.size(), 100_000);
    }

    #[test]
    fn test_wide_tree() {
        let children: Vec<RecursiveTree<i32>> = (0..1000).map(RecursiveTree::leaf).collect();
        let t = RecursiveTree::node(-1, children);
        assert_eq!(t.depth(), 2);
        assert_eq!(t.size(), 1001);
    }

    #[test]
    fn test_deep_chain_construction_iterative() {
        let chain = build_deep_chain(42i32, 50_000);
        assert_eq!(chain.size(), 50_000);
    }
}
