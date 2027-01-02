fn add(a: usize, b: usize) -> usize { a.checked_add(b).expect("sum") }
fn mul(a: usize, b: usize) -> usize { a.checked_mul(b).expect("product") }
fn bit(i: usize) -> usize {
    1usize.checked_shl(u32::try_from(i).expect("shift size")).expect("bit")
}
fn maps(m: usize, n: usize) -> Vec<Vec<usize>> {
    let mut v = vec![Vec::new()];
    for _ in 0..m {
        let mut w = Vec::new();
        for x in v {
            for b in 0..n {
                let mut y = x.clone();
                y.push(b);
                w.push(y);
            }
        }
        v = w;
    }
    v
}
fn actions(n: usize) -> Vec<Vec<usize>> {
    maps(n,n).into_iter().filter(|a| (0..n).all(|x| a[a[x]] == x)).collect()
}
fn cell(m: usize, n: usize) -> [usize;3] {
    let fs = maps(m,n);
    let mut c = [0;3];
    for a in actions(m) {
        for b in actions(n) {
            let eq: Vec<_> = fs.iter().filter(|f|
                (0..m).all(|x| f[a[x]] == b[f[x]])).collect();
            for mask in 0..bit(mul(m,n)) {
                let r = |x,y| mask & bit(add(mul(x,n),y)) != 0;
                if !(0..m).all(|x| (0..n).all(|y| r(x,y) == r(a[x],b[y]))) {
                    continue;
                }
                let row = |x| (0..n).fold(0,|s,y| add(s,usize::from(r(x,y))));
                let one = (0..m).all(|x| row(x) == 1);
                let two = (0..m).all(|x| row(x) == 2);
                if !one && !two { continue; }
                let k = eq.iter().fold(0,|s,f|
                    add(s,usize::from((0..m).all(|x| r(x,f[x])))));
                if one {
                    assert_eq!(k,1);
                    c[0] = add(c[0],1);
                } else {
                    c[1] = add(c[1],1);
                    if k == 0 { c[2] = add(c[2],1); }
                }
            }
        }
    }
    c
}
#[test]
fn census() {
    assert_eq!(cell(1,2),[2,2,1]);
    assert_eq!(cell(1,3),[6,6,3]);
    assert_eq!(cell(1,4),[16,24,12]);
    assert_eq!(cell(2,2),[8,4,1]);
    assert_eq!(cell(2,3),[24,24,3]);
    assert_eq!(cell(2,4),[80,132,30]);
}
#[test]
fn controls() {
    let swap = [1usize,0];
    assert!(!maps(1,2).iter().any(|f| f[0] == swap[f[0]]));
    assert!(maps(2,2).iter().any(|f| (0..2).all(|i| f[swap[i]] == swap[f[i]])));
    assert_eq!(actions(1),vec![vec![0]]);
    assert_eq!(actions(4).len(),10);
}
