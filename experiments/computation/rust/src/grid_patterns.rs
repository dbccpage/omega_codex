// Reconstruct the width-three formulas for the two eight-square cuts.
fn sign(p: usize, q: usize) -> i32 {
    let [a, b, c] = [p & 1, p >> 1 & 1, p >> 2 & 1];
    let [x, y, z] = [q & 1, q >> 1 & 1, q >> 2 & 1];
    let phi = a*(x+y+z) + b*(y+z) + c*z + x*b*c + a*y*c + a*b*z;
    if phi % 2 == 0 { 1 } else { -1 }
}

fn psi(k: usize, p: usize, q: usize) -> i32 {
    if p ^ q == k { sign(p, q) } else { 0 }
}

fn factors([x, y, u, v]: [usize; 4]) -> [i32; 2] {
    let mut r = 0;
    let mut c = 0;
    for k in 0..8 {
        r += psi(k,x,y) * psi(k,v,u);
        c += psi(k,x,u) * psi(k,v,y);
    }
    [r,c]
}

fn loads(mask: usize) -> ([usize; 3], [usize; 3]) {
    let mut rows = [9;3];
    let mut cols = [9;3];
    for (r, row) in rows.iter_mut().enumerate() {
        for (c, col) in cols.iter_mut().enumerate() {
            let digit = mask >> (3*r + c) & 1;
            *row += 6.min(4 + 3*digit);
            *col += 6.min(7 - 3*digit);
        }
    }
    (rows,cols)
}

fn term(mask: usize, ports: &[[usize; 4]; 9]) -> i32 {
    ports.iter().enumerate().map(|(i, p)| factors(*p)[mask >> i & 1]).product()
}

#[test]
fn block_sum() {
    for x in 0..8 {
        for y in 0..8 {
            for u in 0..8 {
                for v in 0..8 {
                    let [r,c] = factors([x,y,u,v]);
                    assert_eq!(r+c, if x == v && y == u { 2 } else { 0 });
                    assert!(r.abs() <= 1 && c.abs() <= 1);
                }
            }
        }
    }
}

#[test]
fn network_choice() {
    let mut histogram = std::collections::BTreeMap::<usize, usize>::new();
    for mask in 0usize..512 {
        let (rows,cols) = loads(mask);
        let row = 2*rows.iter().sum::<usize>();
        let col = 2*cols.iter().sum::<usize>();
        let k = mask.count_ones() as usize;
        assert_eq!((row,col), (126+4*k, 126+4*(9-k)));
        *histogram.entry(row.min(col)).or_default() += 1;
    }
    assert_eq!(histogram.into_iter().collect::<Vec<_>>(),
               [(126,2),(130,18),(134,72),(138,168),(142,252)]);
    assert_eq!(loads(0b000000111).0, [27,21,21]);
    assert_eq!(loads(0b100010001).0, [23,23,23]);
}

#[test]
fn signed_fibers() {
    let mut ports = [[0;4];9];
    assert!((0..512).all(|mask| term(mask, &ports) == 1));
    for slot in 0..9 {
        ports[slot] = [0,0,1,1];
        let mut sum = 0;
        let mut positive = 0;
        for mask in 0..512 {
            let value = term(mask,&ports);
            sum += value;
            positive += usize::from(value == 1);
        }
        assert_eq!((sum,positive), (0,256));
        if slot == 1 {
            assert_eq!((term(0b000000111,&ports),term(0b100010001,&ports)), (1,-1));
        }
        ports[slot] = [0;4];
    }
}
