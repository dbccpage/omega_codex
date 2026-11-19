# Verbatim Extracted Model Artifacts (`AST-01`, `AST-02`, `AST-08`, `REPAIR-01`)

Raw runnable `.py` scripts and API request/response JSON caches reside in git-ignored `experiments/institutional_dark_age/runs/` to keep tracked repository contents free of Python files.
Standalone `AST-02` unit tests and all decisive `institutional_dark_age` checks are integrated natively in Rust under `code/cognitive_warfare/src/institutional_dark_age.rs` and `code/cognitive_warfare/tests/institutional_dark_age.rs`.

## AST-01 Extracted Python Model (st01.py)
- **SHA-256:** `d9623d03296aa638e0c69f2401252b7a4f8d1819b837be47ce6f550875074ae2`

``````python
from itertools import product
from typing import NamedTuple as NT

class Slip(NT):
    k: str; band: str
class Form(NT):
    k: str; q: str; tick: int
class Work(NT):
    k: str; cut: int; mark: str
class Report(NT):
    k: str; cut: int; copy: int; dest: str; mark: str; q: str; bit: int
class Ticket(NT):
    k: str; q: str; rev: int; sender: str
class Grant(NT):
    k: str; q: str; parent: int; writer: str
class Terms(NT):
    field: str; writers: frozenset[Grant]
class Obs(NT):
    k: str; field: str; value: str
class Call(NT):
    k: str; field: str; reply: Obs | None
class Attempt(NT):
    ticket: Ticket; calls: tuple[Call, ...]; note: str
class Row(NT):
    k: str; q: str; rev: int; parent: int; writer: str; bit: int; basis: tuple
class Desk(NT):
    w: Work; book: tuple[Row, ...]; left: int; journal: tuple[Attempt, ...]

def register(f):
    if f.q not in ("A", "B") or f.tick not in (0, 1):
        raise ValueError("bad cover")
    return Row(f.k, f.q, 0, -1, "registrar", f.tick, (f,))

def emit(w, dest, head):
    return tuple(Report(w.k, w.cut, i, dest, w.mark, head.q, head.bit)
                 for i in range(1, w.cut + 1))

def start(s, f, credit):
    if s.k != f.k or s.band not in ("L", "M", "R") or credit not in (0, 1):
        raise ValueError("intake terms")
    row = register(f)
    w = Work(s.k, 1, s.band)
    return Desk(w, (row,), credit, ()), emit(w, "intake", row)

def advance(d):
    w = d.w
    if d.journal or w.cut not in (1, 2):
        raise ValueError("no handoff")
    if w.cut == 1:
        n, dest = Work(w.k, 2, "fast" if w.mark == "L" else "regular"), "sort"
    else:
        n, dest = Work(w.k, 3, "sealed"), w.mark
    return d._replace(w=n), emit(n, dest, d.book[-1])

def port(rows, field):
    # Library side. The clerk can pass a key, not choose a projection.
    if field not in ("tab", "band"):
        raise ValueError("no such port")
    def read(k):
        hits = [r for r in rows if (r.k, r.cut, r.copy, r.dest)
                == (k, 1, 1, "intake")]
        if len(hits) != 1:
            return None
        r = hits[0]
        value = r.mark if field == "band" else (
            "annex" if r.mark == "R" else "main")
        return Obs(r.k, field, value)
    return read

def extend(book, row):
    h = book[-1]
    if (row.k, row.q, row.parent, row.rev) != (h.k, h.q, h.rev, h.rev + 1):
        raise ValueError("wrong parent")
    if any((x.k, x.q, x.rev) == (row.k, row.q, row.rev) for x in book):
        raise ValueError("occupied version")
    return book + (row,)

def review(d, ticket, terms, read):
    h = d.book[-1]
    if d.journal or ticket != Ticket(h.k, h.q, h.rev, "auditor"):
        raise ValueError("closed or unbound ticket")
    calls = ()
    def finish(note, book=d.book):
        a = Attempt(ticket, calls, note)
        return Desk(d.w, book, d.left - len(calls), d.journal + (a,))

    # Public field meanings, not checker answers for the selected case.
    codes = {1: {"L": "L", "M": "M", "R": "R"},
             2: {"fast": "L", "regular": "MR"},
             3: {"sealed": "LMR"}}[d.w.cut][d.w.mark]
    wanted = {"A": "L", "B": "M"}[h.q]
    def values():
        return {int(x == wanted) for x in codes}

    if len(values()) > 1:
        if d.left == 0:
            return finish("budget")
        o = read(h.k)
        calls = (Call(h.k, terms.field, o),)
        if o is None:
            return finish("missing")
        meanings = {("tab", "main"): "LM", ("tab", "annex"): "R",
                    ("band", "L"): "L", ("band", "M"): "M", ("band", "R"): "R"}
        if ((o.k, o.field) != (h.k, terms.field)
                or (o.field, o.value) not in meanings):
            return finish("unbound")
        codes = [x for x in codes if x in meanings[o.field, o.value]]

    vs = values()
    if not vs:
        return finish("conflict")
    if len(vs) != 1:
        return finish("mixed")
    bit, = vs
    if bit == h.bit:
        return finish("agrees")
    g = Grant(h.k, h.q, h.rev, "editor")
    if g not in terms.writers:
        return finish("write-denied")
    row = Row(h.k, h.q, h.rev + 1, h.rev, g.writer, bit,
              (ticket, d.w, calls, g))
    return finish("append", extend(d.book, row))

def prefix(s, f, cut, credit):
    # Wiring: the collector gets batches. advance and review do not get them.
    if cut not in (1, 2, 3):
        raise ValueError("cut")
    d, public = start(s, f, credit)
    for _ in range(1, cut):
        d, batch = advance(d)
        public += batch
    return d, public

# Independent specification by rows: work at each cut, (A,B), library tab.
REF = {"L": (("L", "fast",    "sealed"), (1, 0), "main"),
       "M": (("M", "regular", "sealed"), (0, 1), "main"),
       "R": (("R", "regular", "sealed"), (0, 0), "annex")}
KEY = "S7/d"

def trial(band, q, cut, credit, field, grant, present):
    s, f = Slip(KEY, band), Form(KEY, q, 0)
    g = Grant(KEY, q, 0, "editor")
    terms = Terms(field, frozenset([g] if grant else []))
    d, public = prefix(s, f, cut, credit)
    store = public if present else tuple(r for r in public if r.cut != 1)
    z = review(d, Ticket(KEY, q, 0, "auditor"), terms, port(store, field))
    return s, f, cut, credit, terms, store, d, public, z

def verify(s, f, cut, credit, terms, store, d, public, z):
    # Does not call register/advance/review/extend/port to predict any result.
    k, q = s.k, f.q
    seq = REF[s.band][0]
    old = Row(k, q, 0, -1, "registrar", f.tick, (f,))
    assert f.k == k and d == Desk(Work(k, cut, seq[cut-1]), (old,), credit, ())
    dests = ("intake", "sort", seq[1])
    assert public == tuple(
        Report(k, i, j, dests[i-1], seq[i-1], q, f.tick)
        for i in range(1, cut+1) for j in range(1, i+1))

    t = Ticket(k, q, 0, "auditor")
    g = Grant(k, q, 0, "editor")
    col = ("A", "B").index(q)
    possible = [x for x in REF if REF[x][0][cut-1] == d.w.mark]
    def bits():
        return {REF[x][1][col] for x in possible}
    def projected(x):
        return x if terms.field == "band" else REF[x][2]

    reads, reason = (), None
    if len(bits()) > 1:
        if not credit:
            reason = "budget"
        else:
            hits = [r for r in store if (r.k, r.cut, r.copy, r.dest)
                    == (k, 1, 1, "intake")]
            o = (Obs(k, terms.field, projected(hits[0].mark))
                 if len(hits) == 1 else None)
            reads = (Call(k, terms.field, o),)
            if o is None:
                reason = "missing"
            else:
                possible = [x for x in possible if projected(x) == o.value]
                if not possible:
                    reason = "conflict"
                elif len(bits()) > 1:
                    reason = "mixed"

    book = (old,)
    if reason is None:
        bit, = bits()
        assert bit == REF[s.band][1][col]
        if bit == old.bit:
            reason = "agrees"
        elif g not in terms.writers:
            reason = "write-denied"
        else:
            reason = "append"
            book += (Row(k, q, 1, 0, "editor", bit, (t, d.w, reads, g)),)
    # Compare the actual book, old prefix, bound evidence, costs and journal.
    # A note "append" without the new row cannot pass.
    assert z == Desk(d.w, book, credit-len(reads), (Attempt(t, reads, reason),))

def vector(views):
    return tuple(int(all(views[x] != views[y] or REF[x][1][i] == REF[y][1][i]
                         for x in REF for y in REF)) for i in (0, 1))

def check():
    n = 0
    for args in product(REF, ("A", "B"), (1, 2, 3), (0, 1),
                        ("tab", "band"), (False, True), (False, True)):
        verify(*trial(*args))
        n += 1

    retained, obtainable, archive = [], [], []
    for cut in (1, 2, 3):
        rows = {x: prefix(Slip(KEY, x), Form(KEY, "B", 0), cut, 1) for x in REF}
        retained.append(vector({x: d for x, (d, p) in rows.items()}))
        obtainable.append(vector({x: (d, port(p, "tab")(KEY))
                                  for x, (d, p) in rows.items()}))
        archive.append(vector({x: p for x, (d, p) in rows.items()}))
    assert retained == [(1,1), (1,0), (0,0)]
    assert obtainable == [(1,1), (1,1), (0,0)]
    assert archive == [(1,1)] * 3

    good = trial("M", "B", 2, 1, "tab", True, True)
    denied = trial("M", "B", 2, 1, "tab", False, True)
    d, p, z = good[-3:]
    assert denied[-2] == p and denied[-1].book == d.book
    assert d.book[0].bit != REF["M"][1][1] == z.book[-1].bit
    assert z.book[:-1] == d.book
    bogus = z._replace(book=d.book)  # keep the purported append note
    try:
        verify(*(good[:-1] + (bogus,)))
    except AssertionError:
        pass
    else:
        raise AssertionError("checker accepted a missing correction")
    foreign = review(d, Ticket(KEY, "B", 0, "auditor"), good[4],
                     lambda k: Obs("other-snapshot", "tab", "main"))
    assert foreign.book == d.book and foreign.left == 0
    assert foreign.journal[-1].note == "unbound"
    print("trial count:", n)
    print("executed:", z.book)
    print("blocked:", denied[-1].journal, denied[-1].book)

if __name__ == "__main__":
    check()
``````

## AST-02 Extracted Standalone Rust Checker (st02.rs)
- **SHA-256:** `856f78391a1fc2bc7a4a102d5c5889ae4c58fd2f03cbd6e18520f032c121c9a2`

``````rust
use std::collections::BTreeMap as Map;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Cell { V(i64), Off, Barred }
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode { Strict, SignedOff }
#[derive(Clone, Copy)]
struct Probe { src: u16, cap: u16, cost: u64 }
type Row = (usize, usize, u16, Cell);

struct Tab {
    m: usize, rows: Vec<Vec<Cell>>, o: Vec<Probe>,
    acl: Vec<(u16,u16)>, ban: Vec<u64>, // forbidden simultaneous subsets
}
fn load(n: usize, m: usize, o: &[Probe], acl: &[(u16,u16)], ban: &[u64],
        input: &[Row]) -> Result<Tab, &'static str> {
    if n == 0 { return Err("INCONSISTENT_EMPTY_SCOPE"); }
    if o.len() >= 64 { return Err("ENCODING_LIMIT"); }
    let base = m.checked_add(1).ok_or("ENCODING_LIMIT")?;
    let w = base.checked_add(o.len()).ok_or("ENCODING_LIMIT")?;
    if ban.iter().any(|&s| s == 0 || s >= (1u64 << o.len())) {
        return Err("BAD_PANEL_TERMS");
    }
    let mut a = vec![vec![None; w]; n];
    for &(h,k,src,v) in input {
        if h >= n || k >= w { return Err("UNALIGNED_KEY"); }
        let expected = if k == 0 { 0 } else if k < base { 1 } else { o[k-base].src };
        if src != expected { return Err("UNBOUND_SOURCE"); }
        if let Some(old) = a[h][k] {
            if old != v { return Err("INCONSISTENT_ROWS"); }
        }
        a[h][k] = Some(v);
    }
    let mut rows = Vec::new();
    for line in a {
        let mut row = Vec::new();
        for (k,z) in line.into_iter().enumerate() {
            let err = if k > 0 && k < base { "TARGET_UNEVALUABLE" }
                      else { "MISSING_EVIDENCE" };
            let v = z.ok_or(err)?;
            if k < base && !matches!(v, Cell::V(_)) { return Err(err); }
            row.push(v);
        }
        rows.push(row);
    }
    Ok(Tab { m, rows, o:o.to_vec(), acl:acl.to_vec(), ban:ban.to_vec() })
}
fn bit(j: usize) -> u64 { 1u64 << j }
impl Tab {
    fn end(&self) -> u64 { bit(self.o.len()) }
    fn joint(&self, s: u64) -> bool {
        s < self.end() && self.ban.iter().all(|&f| (s & f) != f)
    }
    fn y(&self, h: usize) -> &[Cell] { &self.rows[h][1..1+self.m] }
    fn read(&self, h: usize, j: usize, mode: Mode) -> Option<Cell> {
        let p = self.o[j];
        if !self.acl.contains(&(p.src,p.cap)) { return None; }
        let v = self.rows[h][1+self.m+j];
        match v {
            Cell::V(_) => Some(v),
            Cell::Off if mode == Mode::SignedOff => Some(v),
            _ => None,
        }
    }
    fn cost(&self, s: u64) -> u128 {
        (0..self.o.len()).filter(|&j| s & bit(j) != 0)
            .map(|j| u128::from(self.o[j].cost)).sum()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cert { Ready(u64,u128), Budget(u64,u128), Impossible }

fn panel_opt(t: &Tab, mode: Mode, b: u128) -> Cert {
    let n = t.rows.len();
    let mut live = 0;
    for j in 0..t.o.len() {
        if (0..n).all(|h| t.read(h,j,mode).is_some()) { live |= bit(j); }
    }
    let mut cuts = Vec::new(); // one mask of separators per unresolved pair
    for x in 0..n {
        for y in 0..x {
            if t.rows[x][0] != t.rows[y][0] || t.y(x) == t.y(y) { continue; }
            let mut cut = 0;
            for j in 0..t.o.len() {
                if live & bit(j) != 0 && t.read(x,j,mode) != t.read(y,j,mode) {
                    cut |= bit(j);
                }
            }
            cuts.push(cut);
        }
    }
    let mut best: Option<(u128,u64)> = None;
    for s in 0..t.end() {
        if (s & !live) != 0 || !t.joint(s) { continue; }
        if cuts.iter().all(|&u| (u & s) != 0) {
            let v = (t.cost(s),s);
            if best.map_or(true, |old| v < old) { best = Some(v); }
        }
    }
    match best {
        None => Cert::Impossible,
        Some((k,s)) if k <= b => Cert::Ready(s,k),
        Some((k,s)) => Cert::Budget(s,k),
    }
}

#[derive(Debug)]
enum Why { Joint, Blocked(usize,usize), Split(usize,usize) }
fn panel_replay(t: &Tab, mode: Mode, s: u64)
    -> Result<Map<Vec<Cell>,Vec<Cell>>, Why> {
    if !t.joint(s) { return Err(Why::Joint); }
    let mut first = Map::new();
    let mut clash = None;
    for h in 0..t.rows.len() {
        let mut v = vec![t.rows[h][0]];
        for j in 0..t.o.len() {
            if s & bit(j) != 0 {
                v.push(t.read(h,j,mode).ok_or(Why::Blocked(h,j))?);
            }
        }
        let other = *first.entry(v).or_insert(h);
        if t.y(other) != t.y(h) { clash = Some(Why::Split(other,h)); }
    }
    if let Some(e) = clash { return Err(e); }
    Ok(first.into_iter().map(|(v,h)| (v,t.y(h).to_vec())).collect())
}
fn check_panel(t: &Tab, mode: Mode, b: u128, c: Cert) -> bool {
    let min = (0..t.end()).filter(|&s| panel_replay(t,mode,s).is_ok())
                          .map(|s| t.cost(s)).min();
    match c {
        Cert::Impossible => min.is_none(),
        Cert::Ready(s,k) | Cert::Budget(s,k) =>
            min == Some(k) && panel_replay(t,mode,s).is_ok() && t.cost(s) == k
            && (matches!(c, Cert::Ready(..)) == (k <= b)),
    }
}

type Parts = Map<Cell,Vec<usize>>;
enum Tree { Stop, Ask(usize,Map<Cell,Tree>) }
type Forest = Map<Cell,Tree>; // free initial report selects root
fn roots(t: &Tab) -> Parts {
    let mut v = Parts::new();
    for h in 0..t.rows.len() { v.entry(t.rows[h][0]).or_default().push(h); }
    v
}
fn parts(t: &Tab, mode: Mode, c: &[usize], used: u64, j: usize) -> Option<Parts> {
    if used & bit(j) != 0 || !t.joint(used | bit(j)) { return None; }
    let mut v = Parts::new();
    for &h in c { v.entry(t.read(h,j,mode)?).or_default().push(h); }
    Some(v)
}
fn uniform(t: &Tab, c: &[usize]) -> bool { // called only on occupied nodes
    c.iter().all(|&h| t.y(h) == t.y(c[0]))
}
fn node(t: &Tab, mode: Mode, c: &[usize], used: u64) -> Option<(u128,Tree)> {
    if uniform(t,c) { return Some((0,Tree::Stop)); }
    let mut best: Option<(u128,Tree)> = None;
    'request: for j in 0..t.o.len() {
        let Some(ps) = parts(t,mode,c,used,j) else { continue };
        let mut worst = 0;
        let mut kids = Map::new();
        for (z,hs) in ps {
            let Some((k,tr)) = node(t,mode,&hs,used|bit(j)) else { continue 'request };
            worst = worst.max(k);
            kids.insert(z,tr);
        }
        let k = u128::from(t.o[j].cost) + worst;
        if best.as_ref().map_or(true, |(v,_)| k < *v) {
            best = Some((k,Tree::Ask(j,kids)));
        }
    }
    best
}
fn adaptive(t: &Tab, mode: Mode) -> Option<(u128,Forest)> {
    let mut worst = 0;
    let mut f = Forest::new();
    for (p,hs) in roots(t) {
        let (k,tr) = node(t,mode,&hs,0)?;
        worst = worst.max(k);
        f.insert(p,tr);
    }
    Some((worst,f))
}

// Online: "take" is a gated, charging provider. No checker table here.
fn run(f: &Forest, p: Cell, mut take: impl FnMut(usize)->Result<Cell,&'static str>)
    -> Result<Vec<(usize,Cell)>, &'static str> {
    let mut tr = Vec::new();
    let mut at = f.get(&p).ok_or("OFF_MODEL_REPORT")?;
    while let Tree::Ask(j,kids) = at {
        let z = take(*j)?;
        if z == Cell::Barred { return Err("BLOCKED_ACTION"); }
        tr.push((*j,z));
        at = kids.get(&z).ok_or("OFF_MODEL_REPLY")?;
    }
    Ok(tr)
}
// Offline: replay on all rows, regroup by actual transcripts, reprice each path.
fn tree_replay(t: &Tab, mode: Mode, f: &Forest) -> Option<u128> {
    let mut first = Map::new();
    let mut worst = 0;
    for h in 0..t.rows.len() {
        let p = t.rows[h][0];
        let mut s = 0;
        let tr = run(f,p,|j| {
            if j >= t.o.len() || s & bit(j) != 0 { return Err("BAD_REQUEST"); }
            s |= bit(j);
            if !t.joint(s) { return Err("BLOCKED_ACTION"); }
            t.read(h,j,mode).ok_or("BLOCKED_ACTION")
        }).ok()?;
        let y = *first.entry((p,tr)).or_insert(h);
        if t.y(y) != t.y(h) { return None; }
        worst = worst.max(t.cost(s));
    }
    Some(worst)
}
// Lower-bound checker: bounded feasibility, not the optimizing tree's cost fields.
fn bounded(t: &Tab, mode: Mode, c: &[usize], used: u64, b: u128) -> bool {
    uniform(t,c) || (0..t.o.len()).any(|j| {
        let k = u128::from(t.o[j].cost);
        k <= b && parts(t,mode,c,used,j).map_or(false, |ps|
            ps.values().all(|hs| bounded(t,mode,hs,used|bit(j),b-k)))
    })
}
fn check_adaptive(t: &Tab, mode: Mode, claim: Option<&(u128,Forest)>) -> bool {
    let wins = |b| roots(t).values().all(|hs| bounded(t,mode,hs,0,b));
    match claim {
        None => !wins(t.cost(t.end()-1)), // upper bound on every read-once path
        Some((k,f)) => tree_replay(t,mode,f) == Some(*k) && (*k == 0 || !wins(*k-1)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Cell::{V,Off};
    use Mode::{Strict,SignedOff};
    use Cert::{Ready,Budget,Impossible};

    fn toy(m: usize, costs: &[u64], a: &[&[Cell]]) -> Tab {
        let o: Vec<_> = costs.iter().enumerate().map(|(j,&cost)|
            Probe { src: 10+j as u16, cap: 7, cost }).collect();
        let acl: Vec<_> = o.iter().map(|p| (p.src,p.cap)).collect();
        let mut raw = Vec::new();
        for (h,line) in a.iter().enumerate() {
            for (k,&z) in line.iter().enumerate() {
                let src = if k == 0 { 0 } else if k <= m { 1 } else { o[k-1-m].src };
                raw.push((h,k,src,z));
            }
        }
        load(a.len(),m,&o,&acl,&[],&raw).unwrap()
    }

    #[test] fn four() {
        let mut t = toy(2,&[1,1,1],&[
            &[V(9),V(0),V(0), V(0),V(0),V(0)],
            &[V(9),V(0),V(1), V(0),V(1),V(0)],
            &[V(9),V(1),V(0), V(1),V(0),V(0)],
            &[V(9),V(1),V(1), V(1),V(0),V(1)],
        ]);
        assert_eq!(panel_opt(&t,Strict,2),Budget(7,3));
        assert!(check_panel(&t,Strict,2,Budget(7,3)));
        assert!(!check_panel(&t,Strict,2,Impossible));
        assert!(!check_panel(&t,Strict,2,Ready(3,2)));
        let a = adaptive(&t,Strict);
        assert_eq!(a.as_ref().map(|v| v.0),Some(2));
        assert!(check_adaptive(&t,Strict,a.as_ref()));

        t.rows[0][5]=Off; t.rows[1][5]=Off;
        t.rows[2][4]=Off; t.rows[3][4]=Off;
        assert_eq!(panel_opt(&t,Strict,99),Impossible);
        assert!(check_panel(&t,Strict,99,Impossible));
        let a = adaptive(&t,Strict);
        assert_eq!(a.as_ref().map(|v| v.0),Some(2));
        assert!(check_adaptive(&t,Strict,a.as_ref()));
    }

    #[test] fn refusals_and_costs() {
        let mut t = toy(1,&[4],&[&[V(0),V(0),Off], &[V(0),V(1),V(7)]]);
        assert!(matches!(panel_replay(&t,Strict,1),Err(Why::Blocked(0,0))));
        assert!(check_adaptive(&t,Strict,None));
        assert_eq!(panel_opt(&t,SignedOff,3),Budget(1,4));
        assert!(check_panel(&t,SignedOff,4,Ready(1,4)));
        t.acl.clear(); // a negative reply is not a permission override
        assert!(check_panel(&t,SignedOff,99,Impossible));

        let d = toy(1,&[1],&[&[V(0),V(0),V(4)], &[V(0),V(1),V(4)]]);
        assert!(matches!(panel_replay(&d,Strict,1),Err(Why::Split(0,1))));
        assert_eq!(panel_opt(&d,Strict,99),Impossible);
        assert!(check_adaptive(&d,Strict,None));

        // Two cheap indicators versus one expensive complete read.
        let mut w = toy(1,&[1,1,5],&[
            &[V(0),V(0), V(0),V(0),V(0)], &[V(0),V(1), V(1),V(0),V(1)],
            &[V(0),V(1), V(0),V(1),V(1)] ]);
        assert_eq!(panel_opt(&w,Strict,2),Ready(3,2));
        assert!(!check_panel(&w,Strict,9,Ready(4,5)));
        w.ban.push(3); // cannot combine cheap indicators
        assert!(check_panel(&w,Strict,2,Budget(4,5)));
    }

    #[test] fn invalid_books() {
        let r = [(0,0,0,V(8)), (0,1,1,V(0)), (0,1,1,V(1))];
        assert_eq!(load(1,1,&[],&[],&[],&r).err(),Some("INCONSISTENT_ROWS"));
        assert_eq!(load(1,1,&[],&[],&[],&r[..1]).err(),Some("TARGET_UNEVALUABLE"));
        assert_eq!(load(0,1,&[],&[],&[],&[]).err(),Some("INCONSISTENT_EMPTY_SCOPE"));
    }
}
``````

## AST-08 Extracted Summary Note (AST-08/README.md)
- **SHA-256:** `cead12bce3c890a156e019a0dad7e03c4fc2add1ee2e7b582b80ce89f6159d55`

``````markdown
# AST-08 Extracted Artifacts Note

`AST-08_output.md` (`resp_0d638f369cdcaf38006afe916b54ec87d2977594b8cbcacc65`) contains one `text`-fenced `REVIEWER / ADVERSARY / AUTHOR RESPONSE / INDEPENDENT CHECK / FINAL DISPOSITION / NEXT QUESTION` exchange block and inline falsifier expressions:
- `finite_checks.py::fiber_constant([0,1,1],[0,0,1],iter([0,1,2]))`
- `finite_checks.py::factors([0],[0,1])`
- `ast01.py::advance(trial("M","B",2,1,"tab",False,True)[-1])`
- `ast02` per-fiber panel comparator (`p=(0,0,1), A=(0,1,0)`, probe `(0,1,Off)`)
- `ast02` partial target (`p=(0,1), q1=p`, `q2(1)` missing)
- Two-attempt carry-forward retry specification (`M, R` pair across Cut 2 denied -> Cut 3 zero-credit retry)

No standalone fenced Python/Rust/Lean source file was emitted by `AST-08`. All inline falsifiers and the negative controls are implemented and independently executed in `06_independent_checks/`.
``````

## AST-08 Falsifier Reproduction Suite (un_ast08_falsifiers.py)
- **SHA-256:** `856ce5428fc2fe015127f6c6223111503c6457247fa6029983193d8e48b37654`

``````python
#!/usr/bin/env python3
"""Independent execution of AST-08's concrete falsifiers against unmodified
bundle/Round-1 Python artifacts (finite_checks.py and ast01.py).

Runs purely in 06_independent_checks/model_replays/ with no credentials.
"""
import importlib.util
import json
from pathlib import Path

EXP_ROOT = Path(r"C:\Users\a343o\Downloads\institutional_dark_age_experiment")
BUNDLE_PY = EXP_ROOT / "00_sources" / "bundle_snapshot" / "finite_checks.py"
AST01_PY = EXP_ROOT / "03_model_produced" / "AST-01" / "ast01.py"
OUT_JSON = EXP_ROOT / "06_independent_checks" / "receipts" / "ast08_falsifiers_receipt.json"


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    fc = load_module("bundle_finite_checks", BUNDLE_PY)
    a1 = load_module("round1_ast01", AST01_PY)

    # 1. finite_checks.py generator scope bug (ADV-04)
    iter_bug = fc.fiber_constant([0, 1, 1], [0, 0, 1], iter([0, 1, 2]))
    tuple_truth = fc.fiber_constant([0, 1, 1], [0, 0, 1], (0, 1, 2))
    assert iter_bug is True and tuple_truth is False

    # 2. finite_checks.py unequal carrier length bug (ADV-04)
    len_bug = fc.factors([0], [0, 1])
    assert len_bug is True

    # 3. ast01.py cannot continue across a denied attempt (ADV-06)
    denied = a1.trial("M", "B", 2, 1, "tab", False, True)
    denied_desk = denied[-1]
    advance_err = None
    try:
        a1.advance(denied_desk)
    except Exception as exc:
        advance_err = f"{type(exc).__name__}: {exc}"
    assert advance_err == "ValueError: no handoff", advance_err

    # Also test review rejecting retry after write-denied
    retry_err = None
    try:
        a1.review(
            denied_desk,
            a1.Ticket(a1.KEY, "B", 0, "auditor"),
            a1.Terms("tab", frozenset([a1.Grant(a1.KEY, "B", 0, "editor")])),
            a1.port(denied[-2], "tab"),
        )
    except Exception as exc:
        retry_err = f"{type(exc).__name__}: {exc}"
    assert retry_err == "ValueError: closed or unbound ticket", retry_err

    # 4. ast01.py closing dest leaks Cut-2 lane at Cut 3 (ADV-07)
    _, pub_m3 = a1.prefix(a1.Slip(a1.KEY, "M"), a1.Form(a1.KEY, "A", 0), 3, 1)
    _, pub_l3 = a1.prefix(a1.Slip(a1.KEY, "L"), a1.Form(a1.KEY, "A", 0), 3, 1)
    cut3_dest_m = [r.dest for r in pub_m3 if r.cut == 3]
    cut3_dest_l = [r.dest for r in pub_l3 if r.cut == 3]
    assert cut3_dest_m == ["regular", "regular", "regular"]
    assert cut3_dest_l == ["fast", "fast", "fast"]

    # 5. ast01.py corrupted store poisons an R docket into appending false B=1 (ADV-07)
    s_r = a1.Slip(a1.KEY, "R")
    f_b = a1.Form(a1.KEY, "B", 0)
    d_r2, _ = a1.prefix(s_r, f_b, 2, 1)
    poisoned_store = (a1.Report(a1.KEY, 1, 1, "intake", "M", "B", 0),)
    poisoned_z = a1.review(
        d_r2,
        a1.Ticket(a1.KEY, "B", 0, "auditor"),
        a1.Terms("tab", frozenset([a1.Grant(a1.KEY, "B", 0, "editor")])),
        a1.port(poisoned_store, "tab"),
    )
    assert poisoned_z.book[-1].bit == 1 and a1.REF["R"][1][1] == 0
    assert poisoned_z.journal[-1].note == "append"

    # 6. ast01.py credit=0 defeats grant-only diagnosis at Cut 2 on M (ADV-10)
    g_grant_nocred = a1.trial("M", "B", 2, 0, "tab", True, True)
    g_nogrant_nocred = a1.trial("M", "B", 2, 0, "tab", False, True)
    # Same pre-review public reports and same resulting book bits [0], differing only in grant
    assert g_grant_nocred[-2] == g_nogrant_nocred[-2]
    assert [r.bit for r in g_grant_nocred[-1].book] == [0]
    assert [r.bit for r in g_nogrant_nocred[-1].book] == [0]

    receipt = {
        "schema": "ast08-falsifiers-replay/1",
        "finite_checks_generator_scope_bug": {"returned_true_on_iter": iter_bug, "expected_tuple_false": tuple_truth},
        "finite_checks_unequal_len_factors_bug": {"returned_true_on_1_vs_2": len_bug},
        "ast01_retry_blocked": {"advance_after_denied": advance_err, "second_review_on_denied": retry_err},
        "ast01_cut3_dest_leaks_lane": {"cut3_dest_L": cut3_dest_l, "cut3_dest_M": cut3_dest_m},
        "ast01_poisoned_store_false_append_on_R": {
            "true_qB_on_R": a1.REF["R"][1][1],
            "appended_bit": poisoned_z.book[-1].bit,
            "note": poisoned_z.journal[-1].note,
        },
        "ast01_credit0_defeats_grant_only_diagnosis": {
            "public_identical": g_grant_nocred[-2] == g_nogrant_nocred[-2],
            "grant_credit0_note": g_grant_nocred[-1].journal[-1].note,
            "nogrant_credit0_note": g_nogrant_nocred[-1].journal[-1].note,
            "both_books_unchanged": [r.bit for r in g_grant_nocred[-1].book] == [0],
        },
    }
    OUT_JSON.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
``````

## REPAIR-01 Carried Retry & Archive Checker (epair01_retry.py)
- **SHA-256:** `1651c334a11ee783a74fddd5aa02c80289c2624d6cd6357f46e908a537d88d3b`

``````python
# Python 3.10+, run without -O
from typing import NamedTuple
from json import dumps

K, OTHER = "S7/d", "S7/e"
LANE = dict(L="fast", M="regular", R="regular")
TAB = dict(L="main", M="main", R="annex")
BVAL = {("fast", "main"): 0, ("regular", "main"): 1, ("regular", "annex"): 0}
# row: key, question, revision, parent, bit, writer, basis
I = (K, "B", 0, -1, 0, "registrar", ("cover", K, "B", 0))

def D(record):
    # Domain: tuples, ASCII strings and integers. Arrays decode to tuples.
    return dumps(record, ensure_ascii=True, separators=(",", ":"))

def ticket(h, cut):
    return ("review", h[0], h[1], h[2], D(h), cut, {2: 1, 3: 2}[cut], "auditor")

def tag(slot, key, band):
    return D(("intake", 1, slot, key, band))

def cell(slot, key, band):
    return (key, band, tag(slot, key, band))  # mutable-store copy, not the root

class Archive:
    def __init__(self, slips):
        self._root = {k: (s, tag(s, k, b)) for s, k, b in slips}

    def read(self, slots, k, field, permit):
        if field not in ("band", "tab"):
            raise ValueError("port")
        if not permit:
            return "AccessDenied", 0, None
        s, pin = self._root[k]
        if s not in slots:
            return "MissingData", 1, None
        label, b, echo = slots[s]
        if label != k or sum(r[0] == k for r in slots.values()) != 1:
            return "BrokenCorrespondence", 1, None
        if b not in TAB or tag(s, k, b) != pin or echo != pin:
            return "IntegrityConflict", 1, None
        return "OK", 1, (s, TAB[b] if field == "tab" else b)

class Paid(NamedTuple):
    ticket: tuple
    work: tuple
    origin: str
    field: str
    value: str
    debit: int

class Mail:
    # put: first endpoint only; take: one delivery, not a comparison oracle.
    def __init__(self):
        self._pin = None

    def put(self, e):
        if self._pin is not None:
            raise ValueError("occupied")
        self._pin = D(e)

    def withhold(self):
        self._pin = None

    def take(self, e):
        pin, self._pin = self._pin, None
        if e is None and pin is None:
            return "Empty"
        return "OK" if e is not None and D(e) == pin else "BadBasis"

class Desk(NamedTuple):
    work: tuple
    open: bool
    book: tuple
    left: int
    charged: int
    packet: Paid | None

def episode(x, y="L"):
    slips = (("u", K, x), ("v", OTHER, y))
    store = {s: cell(s, k, b) for s, k, b in slips}
    return Desk((K, 2, LANE[x]), True, (I,), 1, 0, None), Archive(slips), store, Mail()

def bound(d, cut, t):
    h = d.book[-1]
    if not d.open or d.work[:2] != (h[0], cut) or t != ticket(h, cut):
        raise ValueError("closed or unbound ticket")

def first(d, t, archive, store, mail, permit=True):
    bound(d, 2, t)
    if (d.left, d.charged) != (1, 0):
        raise ValueError("first-attempt terms")
    note, n, reply = archive.read(store, d.work[0], "tab", permit)
    z = d._replace(open=False, left=d.left-n, charged=d.charged+n)
    if note != "OK":
        return z, note
    s, v = reply
    e = Paid(t, d.work, s, "tab", v, n)
    mail.put(e)                         # also on agrees
    a = BVAL[d.work[2], v]
    return z._replace(packet=e), "agrees" if a == d.book[-1][4] else "write-denied"

def handoff(d, mail, keep):
    if d.open or d.work[:2] != (K, 2):
        raise ValueError("no spent sort ticket")
    if not keep:
        mail.withhold()
    h = d.book[-1]
    batch = tuple((K, 3, i, "closing", "sealed", h[1], h[4]) for i in (1, 2, 3))
    return d._replace(work=(K, 3, "sealed"), open=True,
                      packet=d.packet if keep else None), batch

def retry(d, t, grant, mail):           # no store, slip or first note argument
    bound(d, 3, t)
    if (d.left, d.charged) != (0, 1):
        raise ValueError("retry terms")
    e, h = d.packet, d.book[-1]
    z = d._replace(open=False, packet=None)
    status = mail.take(e)
    if status == "Empty":
        return z, "BudgetExhausted"
    if (status != "OK" or e.ticket != ticket(h, 2) or e.work[:2] != (h[0], 2)
            or (e.origin, e.field, e.debit) != ("u", "tab", 1)
            or (e.work[2], e.value) not in BVAL):
        return z, "BadBasis"
    a = BVAL[e.work[2], e.value]
    if a == h[4]:
        return z, "agrees"
    if grant != ("editor", t):
        return z, "write-denied"
    row = (h[0], h[1], h[2]+1, h[2], a, "editor", (t, grant, e, D(e)))
    return z._replace(book=d.book + (row,)), "append"

def rejected(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError("stale invocation accepted")

def check():
    # Independent slip expectations, not the desk decoder.
    ref = {"M": ("main", "write-denied", "append"), "R": ("annex", "agrees", "agrees")}
    erased = []
    t1, t2 = ticket(I, 2), ticket(I, 3)
    g = ("editor", t2)
    for keep in (False, True):
        for x, (v, n1, n2) in ref.items():
            d, a, s, m = episode(x)
            u, note = first(d, t1, a, s, m)
            e = Paid(t1, (K, 2, "regular"), "u", "tab", v, 1)
            assert (note, u.packet, u.book, u.left, u.charged) == (n1, e, (I,), 0, 1)
            w, batch = handoff(u, m, keep)   # branch here, never truncate a book
            if not keep:
                erased.append((w, batch, t2, g))
            rejected(retry, w, t1, ("editor", t1), m)
            z, note = retry(w, t2, g, m)
            expected = (I,)
            if keep and x == "M":
                expected += ((K, "B", 1, 0, 1, "editor", (t2, g, e, D(e))),)
            assert (note, z.book, z.left, z.charged) == (
                n2 if keep else "BudgetExhausted", expected, 0, 1)
            rejected(retry, z, t2, g, m)
    assert erased[0] == erased[1]

    batches = []
    for x in "LMR":
        d, a, s, m = episode(x)
        u, _ = first(d, t1, a, s, m)
        batches.append(handoff(u, m, False)[1])
    assert batches[0] == batches[1] == batches[2]

    d, a, s, m = episode("R", "M")
    missing = {"v": s["v"]}
    unkeyed = {o: (None, r[1], None) for o, r in s.items()}
    swapped = {"u": cell("u", OTHER, "R"), "v": cell("v", K, "M")}
    forged = dict(s, u=cell("u", K, "M"))  # payload AND matching store-side digest
    for store, permit, expected in (
        (missing, True, ("MissingData", 1, None)),
        (unkeyed, True, ("BrokenCorrespondence", 1, None)),
        (swapped, True, ("BrokenCorrespondence", 1, None)),
        (s, False, ("AccessDenied", 0, None)),
        (forged, True, ("IntegrityConflict", 1, None)),
        (s, True, ("OK", 1, ("u", "R"))),
    ):
        assert a.read(store, K, "band", permit) == expected
    u, note = first(d, t1, a, forged, m)
    assert note == "IntegrityConflict" and u.packet is None
    w, _ = handoff(u, m, True)
    z, note = retry(w, t2, g, m)
    assert (note, z.book) == ("BudgetExhausted", (I,))

    for change in ({"value": "main"}, {"ticket": t2}, {"origin": "v"}):
        d, a, s, m = episode("R")
        u, _ = first(d, t1, a, s, m)
        w, _ = handoff(u, m, True)
        z, note = retry(w._replace(packet=w.packet._replace(**change)), t2, g, m)
        assert (note, z.book) == ("BadBasis", (I,))

if __name__ == "__main__":
    check()
    print("retry/archive checks passed")
``````

## REPAIR-01 Comparator Matrix & Partial Evaluator (epair01_plans.py)
- **SHA-256:** `b8a95f74f5565250ee33df1307172577d1070553a9d9d15223e6a4f1ab2f5e9c`

``````python
# Python 3.10+, run without -O
from functools import cache

def groups(C, f):
    d = {}
    for x in C:
        d.setdefault(f(x), []).append(x)
    return tuple(tuple(v) for v in d.values())

def join(families):
    # Independent choices at occupied children: union of IDs, maximum path bill.
    a = {(0, 0)}
    for b in families:
        a = {(u | v, max(i, j)) for u, i in a for v, j in b}
    return a

def solve(p, questions, probes, want, budget):
    # probe = (charge, earlier-ID mask, column). None in a probe = strict bar;
    # a genuinely authorized visible Off would instead be a separate reply symbol.
    p, qs, want = tuple(p), tuple(map(tuple, questions)), tuple(want)
    probes = tuple((c, r, tuple(col)) for c, r, col in probes)
    n, m = len(p), len(probes)
    end = 1 << m
    if not n:
        return ("EmptyScope",)
    if (None in p or type(budget) is not int or budget < 0
        or any(len(col) != n for col in qs)
        or any(not 0 <= j < len(qs) for j in want)
        or any(len(col) != n or type(c) is not int or c < 0
               or type(r) is not int or not 0 <= r < end for c, r, col in probes)):
        raise ValueError("malformed terms")
    C = tuple(range(n))
    missing = tuple((j, tuple(x for x in C if qs[j][x] is None))
                    for j in want if None in qs[j])
    if missing:
        return ("TargetUnevaluable", missing)
    A = tuple(tuple(qs[j][x] for j in want) for x in C)
    pure = lambda rows: all(A[x] == A[rows[0]] for x in rows)
    def cost(s):
        return sum(c for j, (c, _, _) in enumerate(probes) if s & (1 << j))

    def fixed(rows):
        opts = set()
        for s in range(end):
            js = [j for j in range(m) if s & (1 << j)]
            if any(probes[j][1] or any(probes[j][2][x] is None for x in rows)
                   for j in js):
                continue
            parts = groups(rows, lambda x: (p[x], tuple(probes[j][2][x] for j in js)))
            if all(map(pure, parts)):
                opts.add((s, cost(s)))
        return opts

    @cache
    def tree(rows, used):
        if pure(rows):
            return {(0, 0)}
        opts = set()
        for j, (c, req, col) in enumerate(probes):
            bit = 1 << j
            if used & bit or req & ~used or any(col[x] is None for x in rows):
                continue
            children = groups(rows, lambda x: col[x])
            for u, w in join(tree(v, used | bit) for v in children):
                opts.add((u | bit, c + w))
        return opts

    def price(opts):
        if not opts:
            return (("Impossible",), ("Impossible",))
        def verdict(k):
            return ("Ready" if k <= budget else "BudgetExhausted", k)
        return verdict(min(w for _, w in opts)), verdict(min(cost(u) for u, _ in opts))

    roots = groups(C, lambda x: p[x])
    return {"G": price(fixed(C)), "F": price(join(fixed(v) for v in roots)),
            "T": price(join(tree(v, 0) for v in roots))}

def check():
    imp = ("Impossible",)
    r = lambda k: ("Ready", k)
    b = lambda k: ("BudgetExhausted", k)
    def strict(budget):
        return solve((0,0,1), [(0,1,0)], [(1,0,(0,1,None))], [0], budget)
    assert strict(1) == {"G": (imp,imp), "F": (r(1),r(1)), "T": (r(1),r(1))}
    assert strict(0)["F"] == (b(1),b(1))
    def unlock(budget):
        return solve((0,0), [(0,1)], [(1,0,(7,7)), (1,1,(0,1))], [0], budget)
    assert unlock(1) == {"G": (imp,imp), "F": (imp,imp), "T": (b(2),b(2))}
    assert unlock(2)["T"] == (r(2),r(2))
    four = [(1,0,(0,0,1,1)), (1,0,(0,1,0,0)), (1,0,(0,0,0,1))]
    assert solve((9,)*4, [(0,1,2,3)], four, [0], 2) == {
        "G": (b(3),b(3)), "F": (b(3),b(3)), "T": (r(2),b(3))}
    qs = [(0,1), (0,None)]
    assert solve((0,1), qs, [], [0], 0) == dict.fromkeys("GFT", (r(0),r(0)))
    for want in ([1], [0,1]):
        assert solve((0,1), qs, [], want, 0) == ("TargetUnevaluable", ((1,(1,)),))
    assert solve((0,0), [(0,1)], [], [0], 99)["T"] == (imp,imp)

if __name__ == "__main__":
    check()
    print("policy checks passed")
``````

