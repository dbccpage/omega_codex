fn add(a: usize, b: usize) -> usize {
    a.checked_add(b).expect("sum overflow")
}
fn mul(a: usize, b: usize) -> usize {
    a.checked_mul(b).expect("product overflow")
}
fn bit(i: usize) -> usize {
    1usize.checked_shl(u32::try_from(i).expect("shift size")).expect("shift overflow")
}
fn maps(m: usize, n: usize) -> Vec<Vec<usize>> {
    let mut fs = vec![Vec::new()];
    for _ in 0..m {
        let mut next = Vec::new();
        for f in fs {
            for y in 0..n {
                let mut g = f.clone();
                g.push(y);
                next.push(g);
            }
        }
        fs = next;
    }
    fs
}
fn actions(n: usize) -> Vec<Vec<usize>> {
    maps(n, n).into_iter().filter(|a| (0..n).all(|i| a[a[i]] == i)).collect()
}
fn has(r: usize, n: usize, i: usize, y: usize) -> bool {
    r & bit(add(mul(i, n), y)) != 0
}
fn inv(r: usize, a: &[usize], b: &[usize]) -> bool {
    let n = b.len();
    (0..a.len()).all(|i| (0..n).all(|y| has(r,n,i,y) == has(r,n,a[i],b[y])))
}
fn selectors(r: usize, a: &[usize], b: &[usize], fs: &[Vec<usize>]) -> usize {
    fs.iter().fold(0, |k,f| {
        if (0..a.len()).all(|i| has(r,b.len(),i,f[i]) && f[a[i]] == b[f[i]]) {
            add(k,1)
        } else { k }
    })
}
fn census(n: usize) -> [usize; 4] {
    let mut c = [0; 4];
    let bs = actions(n);
    for m in 1..=2 {
        let fs = maps(m,n);
        for a in actions(m) {
            for b in &bs {
                for r in 0..bit(mul(m,n)) {
                    if !inv(r,&a,b) { continue; }
                    c[0] = add(c[0],1);
                    let row = |i| (0..n).fold(0, |k,y|
                        if has(r,n,i,y) { add(k,1) } else { k });
                    if (0..m).all(|i| row(i) == 1) {
                        c[1] = add(c[1],1);
                        assert_eq!(selectors(r,&a,b,&fs),1);
                    }
                    if (0..m).all(|i| row(i) == 2) {
                        c[2] = add(c[2],1);
                        if selectors(r,&a,b,&fs) == 0 { c[3] = add(c[3],1); }
                    }
                }
            }
        }
    }
    c
}
#[test]
fn smallest_all_masks() {
    let a = [0];
    let id = [0,1];
    let flip = [1,0];
    let fs = maps(1,2);
    for r in 0..4 {
        assert!(inv(r,&a,&id));
        assert_eq!(selectors(r,&a,&id,&fs),[0,1,1,2][r]);
        assert_eq!(inv(r,&a,&flip),[true,false,false,true][r]);
        assert_eq!(selectors(r,&a,&flip,&fs),0);
    }
}
#[test]
fn counts_and_controls() {
    assert_eq!(census(2),[34,10,6,2]);
    assert_eq!(census(3),[164,30,30,6]);
    assert_eq!(census(4),[924,96,156,42]);
    let flip = [1,0];
    let fs = maps(2,2);
    assert!(inv(9,&flip,&flip));
    assert_eq!(selectors(9,&flip,&flip,&fs),1);
    assert_eq!(selectors(15,&flip,&flip,&fs),2);
    assert!(!inv(5,&flip,&flip));
    assert_eq!(selectors(5,&flip,&flip,&fs),0);
}
