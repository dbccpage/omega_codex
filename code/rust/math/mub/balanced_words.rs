//! Balanced length-six words used in the two-circulant calculations.

pub type GammaVec = [i64; 6];

pub fn gamma1_permutations() -> Vec<GammaVec> {
    let base = [1i64, 1, 1, -1, -1, -1];
    let mut perms = Vec::new();
    for_each_perm_of_multiset(&base, &mut perms);
    perms.sort();
    perms.dedup();
    perms
}

pub fn gamma2_permutations() -> Vec<GammaVec> {
    let base = [3i64, 3, 3, -3, -3, -3];
    let mut perms = Vec::new();
    for_each_perm_of_multiset(&base, &mut perms);
    perms.sort();
    perms.dedup();
    perms
}

fn for_each_perm_of_multiset(base: &[i64; 6], out: &mut Vec<GammaVec>) {
    let mut arr = *base;
    arr.sort();
    loop {
        out.push(arr);
        if !next_permutation(&mut arr) {
            break;
        }
    }
}

fn next_permutation(arr: &mut [i64; 6]) -> bool {
    let n = arr.len();
    if n <= 1 {
        return false;
    }
    let mut i = n - 1;
    while i > 0 && arr[i - 1] >= arr[i] {
        i -= 1;
    }
    if i == 0 {
        return false;
    }
    let mut j = n - 1;
    while arr[j] <= arr[i - 1] {
        j -= 1;
    }
    arr.swap(i - 1, j);
    arr[i..].reverse();
    true
}
