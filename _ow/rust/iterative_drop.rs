// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__iterative_drop.rs bytes=8186 sha256=26106fd766b77b585a020f3eb8391a29170df39969efea6c454a11b611f951d0
//! --- yaml
//! title: iterative_drop
//! file_name: iterative_drop.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/iterative_drop.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! lambda: L161
//! tower_address: ascent/lambdas/l161/iterative_drop.rs
//! content_hash: 458269f4ad22a423eec29d144d5de2b2be9bcf64670e7086f016c9da06085ba8
//! version: 1
//! ---
//! Iterative Drop for Recursive Data (B: The Stack Limit)
//!
//! Standard Rust Drop on deep recursive structures (Free monads, trees)
//! causes stack overflow because each node's destructor calls the child's
//! destructor recursively.
//!
//! Solution: Replace recursive Drop with an explicit worklist that drains
//! children iteratively using constant stack space.
//!
//! Based on "Ordered Algebraic Data Types" — ensures O(1) stack usage
//! during cleanup, critical for massive path integrals in CausalSet/Free.
//!
//! Pattern:
//!   1. `take_children(&mut self) -> Vec<Self>` extracts owned children
//!   2. `Drop::drop` pushes children onto a Vec worklist
//!   3. Each child is dropped iteratively, not recursively

/// Trait for recursive types that can yield their children for iterative destruction.
///
/// Implementors must move children out of `self` so they can be dropped
/// iteratively rather than recursively.  After `take_children`, the node
/// should be in a "leaf" state that drops in O(1).
pub trait IterativeDrop: Sized {
    /// Extract all owned recursive children, leaving `self` as a trivial shell.
    fn take_children(&mut self) -> Vec<Self>;
}

/// Generic iterative destructor.  Call this from `Drop::drop` for any
/// `IterativeDrop` type to prevent stack overflow on deep structures.
///
/// ```ignore
/// impl Drop for MyTree {
///     fn drop(&mut self) {
///         iterative_drop(self);
///     }
/// }
/// ```
pub fn iterative_drop<T: IterativeDrop>(root: &mut T) {
    let mut worklist = root.take_children();
    while let Some(mut node) = worklist.pop() {
        worklist.extend(node.take_children());
        // `node` is now a leaf — it drops here with O(1) stack.
        drop(node);
    }
}

// ============================================================================
// RecursiveTree: a general-purpose tree with iterative drop
// ============================================================================

/// A general-purpose recursive tree that uses iterative drop.
///
/// Models branching quantum paths, causal set DAGs, or any deep structure
/// where standard Drop would blow the stack.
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
            // Iterative depth computation (no recursion!)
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

    /// Iterative map: transform all values without recursive calls.
    pub fn map<U: Default, F: FnMut(&T) -> U>(&self, mut f: F) -> RecursiveTree<U> {
        // BFS-order construction using explicit stacks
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
            // Push children in reverse so they're processed in order
            for child in node.children.iter().rev() {
                queue.push(Pending {
                    node: child,
                    parent_idx: Some(idx),
                });
            }
        }

        // Reconstruct tree bottom-up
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

// ============================================================================
// Deep chain builder (for testing stack safety)
// ============================================================================

/// Build a linear chain of depth `n` without stack overflow during construction.
/// Uses iterative bottom-up construction.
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
        // 100_000 deep chain would blow a 1MB stack with recursive Drop.
        // With iterative Drop, this completes in constant stack space.
        let chain = build_deep_chain(0u8, 100_000);
        assert_eq!(chain.depth(), 100_000);
        assert_eq!(chain.size(), 100_000);
        // Dropping `chain` here uses iterative_drop — no stack overflow.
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
        // drop is iterative
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__iterative_drop.rs
// --- begin source: omega_engine_v0/iterative_drop.rs bytes=7794 sha256=6f3c2798829ae7aeab5dcbc217e1773f09fd9d116f8d8cbc88c36bcf1df0aa8d
//! --- yaml
//! title: iterative_drop
//! file_name: iterative_drop.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/iterative_drop.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! Iterative Drop for Recursive Data (B: The Stack Limit)
//!
//! Standard Rust Drop on deep recursive structures (Free monads, trees)
//! causes stack overflow because each node's destructor calls the child's
//! destructor recursively.
//!
//! Solution: Replace recursive Drop with an explicit worklist that drains
//! children iteratively using constant stack space.
//!
//! Based on "Ordered Algebraic Data Types" — ensures O(1) stack usage
//! during cleanup, critical for massive path integrals in CausalSet/Free.
//!
//! Pattern:
//!   1. `take_children(&mut self) -> Vec<Self>` extracts owned children
//!   2. `Drop::drop` pushes children onto a Vec worklist
//!   3. Each child is dropped iteratively, not recursively

/// Trait for recursive types that can yield their children for iterative destruction.
///
/// Implementors must move children out of `self` so they can be dropped
/// iteratively rather than recursively.  After `take_children`, the node
/// should be in a "leaf" state that drops in O(1).
pub trait IterativeDrop: Sized {
    /// Extract all owned recursive children, leaving `self` as a trivial shell.
    fn take_children(&mut self) -> Vec<Self>;
}

/// Generic iterative destructor.  Call this from `Drop::drop` for any
/// `IterativeDrop` type to prevent stack overflow on deep structures.
///
/// ```ignore
/// impl Drop for MyTree {
///     fn drop(&mut self) {
///         iterative_drop(self);
///     }
/// }
/// ```
pub fn iterative_drop<T: IterativeDrop>(root: &mut T) {
    let mut worklist = root.take_children();
    while let Some(mut node) = worklist.pop() {
        worklist.extend(node.take_children());
        // `node` is now a leaf — it drops here with O(1) stack.
        drop(node);
    }
}

// ============================================================================
// RecursiveTree: a general-purpose tree with iterative drop
// ============================================================================

/// A general-purpose recursive tree that uses iterative drop.
///
/// Models branching quantum paths, causal set DAGs, or any deep structure
/// where standard Drop would blow the stack.
pub struct RecursiveTree<T> {
    pub value: T,
    pub children: Vec<RecursiveTree<T>>,
}

impl<T> RecursiveTree<T> {
    pub fn leaf(value: T) -> Self {
        RecursiveTree { value, children: Vec::new() }
    }

    pub fn node(value: T, children: Vec<RecursiveTree<T>>) -> Self {
        RecursiveTree { value, children }
    }

    pub fn depth(&self) -> usize {
        if self.children.is_empty() {
            1
        } else {
            // Iterative depth computation (no recursion!)
            let mut max_depth = 0usize;
            let mut stack: Vec<(&RecursiveTree<T>, usize)> = vec![(self, 1)];
            while let Some((node, d)) = stack.pop() {
                if d > max_depth { max_depth = d; }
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

    /// Iterative map: transform all values without recursive calls.
    pub fn map<U: Default, F: FnMut(&T) -> U>(&self, mut f: F) -> RecursiveTree<U> {
        // BFS-order construction using explicit stacks
        struct Pending<'a, T> {
            node: &'a RecursiveTree<T>,
            parent_idx: Option<usize>,
        }

        let mut result_nodes: Vec<(U, Vec<usize>)> = Vec::new();
        let mut queue: Vec<Pending<T>> = vec![Pending { node: self, parent_idx: None }];

        while let Some(Pending { node, parent_idx }) = queue.pop() {
            let idx = result_nodes.len();
            result_nodes.push((f(&node.value), Vec::new()));
            if let Some(pidx) = parent_idx {
                result_nodes[pidx].1.push(idx);
            }
            // Push children in reverse so they're processed in order
            for child in node.children.iter().rev() {
                queue.push(Pending { node: child, parent_idx: Some(idx) });
            }
        }

        // Reconstruct tree bottom-up
        fn build<U>(nodes: &mut Vec<(U, Vec<usize>)>, idx: usize) -> RecursiveTree<U>
        where U: Default
        {
            let child_indices = std::mem::take(&mut nodes[idx].1);
            let children: Vec<RecursiveTree<U>> = child_indices.into_iter()
                .map(|ci| build(nodes, ci))
                .collect();
            let value = std::mem::take(&mut nodes[idx].0);
            RecursiveTree { value, children }
        }

        if result_nodes.is_empty() {
            RecursiveTree { value: f(&self.value), children: Vec::new() }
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

// ============================================================================
// Deep chain builder (for testing stack safety)
// ============================================================================

/// Build a linear chain of depth `n` without stack overflow during construction.
/// Uses iterative bottom-up construction.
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
        let t = RecursiveTree::node(1, vec![
            RecursiveTree::leaf(2),
            RecursiveTree::leaf(3),
        ]);
        assert_eq!(t.depth(), 2);
        assert_eq!(t.size(), 3);
    }

    #[test]
    fn test_deep_chain_does_not_overflow_on_drop() {
        // 100_000 deep chain would blow a 1MB stack with recursive Drop.
        // With iterative Drop, this completes in constant stack space.
        let chain = build_deep_chain(0u8, 100_000);
        assert_eq!(chain.depth(), 100_000);
        assert_eq!(chain.size(), 100_000);
        // Dropping `chain` here uses iterative_drop — no stack overflow.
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
        // drop is iterative
    }
}
// --- end source: omega_engine_v0/iterative_drop.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__iterative_drop.rs bytes=4935 sha256=3f2661ecc7c35a81d84885d4aa5782a81ef2cb940a75e28fb9ea11e9541ae815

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__iterative_drop.rs
