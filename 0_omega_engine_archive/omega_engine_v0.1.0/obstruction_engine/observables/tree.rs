use crate::obstruction_engine::types::tree_types::RecursiveTree;

/// Diagnostic tree observables only.
/// MUST NOT be used for candidate acceptance, ranking, rewards, or descent.
pub trait TreeObservables<T> {
    fn depth_observable(&self) -> usize;
    fn size_observable(&self) -> usize;
}

impl<T> TreeObservables<T> for RecursiveTree<T> {
    fn depth_observable(&self) -> usize {
        let mut max_depth = 0usize;
        let mut stack: Vec<(&RecursiveTree<T>, usize)> = vec![(self, 1)];

        while let Some((node, d)) = stack.pop() {
            max_depth = max_depth.max(d);
            for child in &node.children {
                stack.push((child, d + 1));
            }
        }

        max_depth
    }

    fn size_observable(&self) -> usize {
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
}

#[deprecated(note = "Use TreeObservables; diagnostics only.")]
pub trait TreeMetrics<T> {
    fn depth(&self) -> usize;
    fn size(&self) -> usize;
}
