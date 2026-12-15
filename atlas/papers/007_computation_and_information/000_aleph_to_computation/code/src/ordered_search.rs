#[derive(Clone)]
enum Tree {
    Leaf(bool),
    Fork(Box<Tree>, Box<Tree>),
}
use Tree::{Fork, Leaf};

fn fork(left: Tree, right: Tree) -> Tree { Fork(Box::new(left), Box::new(right)) }

fn leaves(tree: &Tree) -> Vec<bool> {
    match tree {
        Leaf(value) => vec![*value],
        Fork(left, right) => {
            let mut values = leaves(left);
            values.extend(leaves(right));
            values
        }
    }
}

fn height(tree: &Tree) -> usize {
    match tree {
        Leaf(_) => 0,
        Fork(l, r) => 1 + height(l).max(height(r)),
    }
}

struct Report<'a> {
    tested: Vec<bool>,
    pending: Vec<&'a Tree>,
    visits: usize,
}

fn scan(tree: &Tree) -> Report<'_> {
    let mut pending = vec![tree];
    let mut tested = Vec::new();
    let mut visits = 0;
    while let Some(top) = pending.pop() {
        visits += 1;
        match top {
            Leaf(value) => {
                tested.push(*value);
                if *value { break; }
            }
            Fork(left, right) => {
                pending.push(right);
                pending.push(left);
            }
        }
    }
    Report { tested, pending, visits }
}

fn labelled_trees(n: usize) -> Vec<Tree> {
    if n == 1 { return vec![Leaf(false), Leaf(true)]; }
    let mut trees = Vec::new();
    for i in 1..n {
        let right = labelled_trees(n - i);
        for left in labelled_trees(i) {
            for r in &right { trees.push(fork(left.clone(), r.clone())); }
        }
    }
    trees
}

#[test]
fn all_ordered_shapes_and_labels_through_six_leaves() {
    let mut cases = 0;
    for n in 1..=6 {
        for tree in labelled_trees(n) {
            let all = leaves(&tree);
            let stop = all.iter().position(|&b| b).map_or(all.len(), |i| i + 1);
            let report = scan(&tree);
            let suffix: Vec<_> = report.pending.iter().rev().flat_map(|t| leaves(t)).collect();
            assert_eq!(report.tested, all[..stop]);
            assert_eq!(suffix, all[stop..]);
            assert_eq!(report.visits + 1, 2 * stop + report.pending.len());
            assert!(report.pending.len() <= height(&tree));
            cases += 1;
        }
    }
    assert_eq!(cases, 3238);
}

#[test]
fn the_first_positive_leaf_can_attain_the_depth_charge() {
    let mut tree = Leaf(true);
    for depth in 0..=32 {
        let result = scan(&tree);
        assert_eq!(result.tested, [true]);
        assert_eq!((result.visits, result.pending.len()), (depth + 1, depth));
        tree = fork(tree, Leaf(false));
    }
}

#[test]
fn equal_leaf_answers_can_hide_different_work_and_counts() {
    let a = fork(fork(Leaf(true), Leaf(false)), Leaf(false));
    let b = fork(Leaf(true), fork(Leaf(false), Leaf(false)));
    assert_eq!(leaves(&a), leaves(&b));
    assert_eq!(scan(&a).tested, scan(&b).tested);
    assert_eq!((scan(&a).visits, scan(&b).visits), (3, 2));
    let c = fork(Leaf(true), fork(Leaf(true), Leaf(true)));
    assert_eq!(scan(&b).tested, scan(&c).tested);
    assert_eq!((leaves(&b).iter().filter(|&&x| x).count(),
                leaves(&c).iter().filter(|&&x| x).count()), (1, 3));
}
