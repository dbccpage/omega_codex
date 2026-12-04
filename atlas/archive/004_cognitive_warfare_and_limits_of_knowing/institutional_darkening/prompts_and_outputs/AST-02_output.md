**AuthorityEffect: None**

**PROVED — AST-02.** For a fixed, executable panel whose replies are retained as an aligned tuple, covering the unresolved pairs is necessary and sufficient. The minimum is a minimum over **permitted panels**, not over all functions one could write on \(K\). For adaptive inquiry, the analogous object is a tree: every occupied leaf must have a single target profile, every request must be permitted on its whole branch, and cost is charged according to the stated response and billing terms. On the four-case `AdaptiveQueries` fixture the exact worst-case costs are **3 for a panel and 2 for a tree**. No probability measure is involved.

**SOURCE-REPORTED — verification boundary.** I inspected the supplied pin-specific source text, including the Lean declarations, migration notes, archive index, and supplied bundle receipt. The revision used below is `40baab7b09c37182eba90b447afddadae48c2daa`. I have not independently fetched that revision, rebuilt Lean, or executed the Rust below. The reported isolated replay of `finite_checks.py` is the packet sender's replay. I give proofs, checkable witnesses, and a separate exhaustive verifier; I do not report a new machine run.

### 1. Terms and interfaces

**MODEL-ASSUMED.** The following are the terms of the calculation.

| Term | What is supplied |
|---|---|
| Scope and target | An enumerated finite \(K\), a fixed version of the questions, and, for the structural check, a total profile \(A(x)=(q_1(x),\ldots,q_m(x))\) with decidable equality. Values can have different types in different coordinates. \(K\) is a test input, not a space of all possible histories. |
| Initial observation | The participant receives **the value** \(p(x)\) for its case. Include in \(p\) all other free, accessible, case-linked records used by the procedure. Publishing the table of a function once for everyone does not publish its value for the current case. Conversely, if an earlier identifying **value** remains accessible and linked, it must not be removed from \(p\) in the calculation. |
| Probe terms | Each named probe has a source, scope and linkage, required permission, availability, response alphabet, and charge. For the panel theorem, lawful replies are deterministic, immutable, and coordinatewise: issuing another request does not change what this one returns. Replies are retained with their probe identities. There are no undeclared observations through latency, visible menus, permissions, or choice of request. |
| Cost | Charges are nonnegative integers, additive, paid per issued request, including a permitted attempt that returns an explicit negative reply. Budget is an upper bound on **each run**. Exact rational charges with a common scaling can be converted to integers. There is no expected-cost comparison. |
| Procedure | A fixed panel \(J\) is chosen for all of \(K\). A tree may use \(p(x)\) and previous accessible replies. A probe is used at most once per path. For immutable probes with static permissions, repeating a measured coordinate adds no distinction. Read-once is an explicit restriction for other protocols. |
| Evidence | The test-record custodian can supply aligned source and reference records under the test terms. The checker can read them to compare alternatives. Neither the acting participant nor its request interface gets a case index, reference column, paid-but-not-requested value, or a “correct so far” signal. The probe provider exposes only the requested lawful reply. An institution's writer has only its separately listed write permissions. |

**MODEL-ASSUMED — two different availability terms.**

* **Strict:** A request is legal at transcript \(t\) only if it is authorized and available for **every** case still compatible with \(t\). The participant cannot test availability by making a forbidden request.
* **Observable negative:** The attempt itself must still be authorized. A provider can return a distinct, authenticated `Off` response for a case without a reading. This is a new observable symbol, not an inference from silence. A barred attempt never returns a usable bit. A missing checker record is neither a value nor `Off`.

**PROVED.** These distinctions affect the result already on two cases. Take \(p=*\), \(A=(0,1)\), one probe with a reading `7` only on the second case. Under strict terms it cannot be issued at the root. Under authorized `Off`/`7` terms it completes the report. Two cases are minimal for this split. In particular, comparing optional entries in a database as if every `None` were a witnessed reply would give a false feasibility result.

### 2. Panel theorem, minimum, and certificates

**PROVED.** For a legal panel \(J\), write \(\rho_i\) for the **visible** reply under the selected terms, and fix an ordering of probe IDs. Define
\[
 T_J(x)=(p(x),(\rho_i(x))_{i\in J}),\qquad
 U=\{\{x,y\}:x\ne y,\ p(x)=p(y),\ A(x)\ne A(y)\},
 \qquad S_i=\{e\in U:i\text{ returns different replies on the ends of }e\}.
\]
Then
\[
 \exists d:T_J(K)\longrightarrow \textstyle\prod_j B_j\
       \forall x\in K,\ d(T_J(x))=A(x)
 \quad\Longleftrightarrow\quad
 \bigcup_{i\in J}S_i=U.
\]
The profile decoder gives all the question decoders by projection, and the finite tuple of question decoders gives the profile decoder.

* If a pair is uncovered, it gives exactly the same input to \(d\) twice and requires two different outputs.
* Conversely, scan the rows in order. On the first occurrence of a transcript insert its profile in a dictionary. A later conflicting insertion would give two rows with the same \(p\), different profiles, and equal replies at every selected coordinate: an uncovered pair. Thus every lookup on the occupied image returns the required profile. This constructs the decoder without a choice of representatives for unoccupied transcripts.

The quantifiers are **one** \(J\), **one** decoder, **every** case. This does not require identifying the case itself. Nor does it assert that the institution possesses the constructed dictionary: giving it a decoder built from reference data would be an additional intervention unless that decoder is already available on its terms.

**PROVED — optimization.** Let \(\mathcal F\) be the finite family of panels that can actually be issued together on \(K\), ignoring only the numerical budget. Enumerate subsets, discard those outside \(\mathcal F\), and take
\[
 k_*=\min\left\{\sum_{i\in J}c_i:J\in\mathcal F,\
                     \forall e\in U\ \exists i\in J:e\in S_i\right\}.
\]
Every candidate is priced exactly once and the theorem tests precisely the desired candidates. This is weighted set cover with any additional panel restrictions retained. If decisions may instead depend on the initial report **before** buying a panel, solve separately on each occupied \(p\)-fiber and take the maximum of the minima for a worst-case budget. That is a different comparison class.

**PROVED — refusal and verification.**

* A finite \(k_*\le b\) gives `READY(panel, cost)`. A finite \(k_*>b\) gives `BUDGET_EXHAUSTED(panel, cost)`: the panel witnesses feasibility **without** the budget and is not issued. If there is no such panel at any price, return `IMPOSSIBLE_ON_THESE_TERMS`. A truncated search proves neither negative.
* An exhaustive verifier need not trust any \(S_i\), claimed minimum, or success flag. It independently forms joint transcripts for **every** panel, tests legality, and performs the dictionary check above. For each losing panel it can exhibit a blocked request, an incompatible combination, or two colliding rows. For a winning certificate it checks the proposed panel and excludes every cheaper winner; for impossibility it excludes every panel. The budget comparison is done last.
* A single pair equal on *all* available probes suffices for impossibility, but one such pair need not exist with combination restrictions. Example: \(p=*\), \(A=(0,1,1)\), and the two probes are indicators of rows 1 and 2, with rows numbered from 0. Each is needed for its pair with row 0. If buying them together is forbidden, every pair in \(U\) has a legal separator, yet no legal panel wins.
* With nonempty \(K\), empty \(U\), and a legal empty panel, the minimum is zero. An empty compatible case family is reported as `INCONSISTENT`, **not** as a zero-cost evidential success.

**REFUTED — universal one-bit acquisition.** Even for one Boolean question, let \(K=\{0,\ldots,n-1\}\), \(p=*\), \(A(x)=[x\ne0]\), and allow only unit-cost indicators \([x=j]\), \(1\le j<n\). Omitting \(j\)'s indicator leaves \(0,j\) indistinguishable; buying all \(n-1\) works. In contrast, if *arbitrary* side encodings may be supplied, the minimum alphabet size on nonempty \(K\) is \(\max_r|A(p^{-1}(r))|\): distinct profiles in one fiber need distinct codes, and ranking the profiles **within each fiber** attains the bound. That is a storage result, not a way to obtain even one authorized measurement.

### 3. Adaptive inquiry and response semantics

**PROVED.** Let \(C_t\ne\varnothing\) be the compatible rows after an occupied transcript, \(D\) the remaining probe IDs, and \(C_{t,i,z}\) the rows that would return \(z\) to a lawful request \(i\). For a fixed-cost request define
\[
 V(t,D)=
 \begin{cases}
 0 & |A(C_t)|=1,\\[2mm]
 \displaystyle\min_{\substack{i\in D\\ i\ {\rm legal\ throughout}\ C_t\ {\rm at}\ t}}
 \left[c_i+\max_{z:C_{t,i,z}\ne\varnothing}
        V(t(i,z),D\setminus\{i\})\right] &\text{otherwise}.
 \end{cases}
\]
Use \(\min\varnothing=\infty\); take the maximum over occupied initial reports. Every permitted request here has a specified reply on each compatible row. The proof is induction on \(|D|\). At a mixed node a correct procedure cannot stop. Its first request must serve the entire node, and its budget must serve its most costly occupied child. Conversely, attach a minimizing child tree for each reply to a minimizing legal request. These attachments use the reply, not the case index. Removing an ID makes the induction valid even at zero charge.

This recursion also works for a **prefix-dependent** permission test if \(t\) includes all the prefix terms it uses. Do not merge nodes just because their case sets agree if their permissions differ. Do not discard a constant-reply request if performing it legitimately unlocks a later request. For a non-adaptive *schedule* with order-dependent permissions, test every prefix of the proposed fixed order; enumerate orders too if order is a design variable. If the **values** returned change with the schedule, use the actual schedule transcript for descent; there need not be fixed coordinate sets \(S_i\).

**PROVED — exact gap, on the named `group, low, high` family.** Target: the two coordinates of the row. Initial report constant. All three replies below are total, permitted, binary, and cost 1. In particular the off-group zero is a reply.

| Row / target | `group` | `low` | `high` |
|---|---:|---:|---:|
| 00 | 0 | 0 | 0 |
| 01 | 0 | 1 | 0 |
| 10 | 1 | 0 | 0 |
| 11 | 1 | 0 | 1 |

Omit `group`: \(00,10\) collide. Omit `low`: \(00,01\) collide. Omit `high`: \(10,11\) collide. All three together decode. Instead ask `group`, then `low` on 0 and `high` on 1. The answer is the pair of replies in order, with no reference lookup. One binary request gives at most two occupied leaves for four required answers. Thus the two minima are exactly **3 and 2**. At budget 2 the panel refusal is not impossibility.

**PROVED — what changes this comparison.**

* Replace the off-group replies of `low` and `high` by strict unavailability. Neither can be in a panel on all four rows. The tree still works: after `group`, the selected probe is legal on the entire child. Adaptivity now changes **feasibility**, not just cost.
* If instead the charge is for the union of all sensors installed anywhere in the tree, in the total, jointly purchasable, static model there is **no** cost advantage. Two cases agreeing on \(p\) and that union follow the identical path by induction, so the union of a winning tree is a winning panel. Conversely a panel can be replayed as a tree. Deferred interpretation of already purchased replies is not a cost saving.
* If a request can give several possible replies, “some reply differs” is not a guaranteed separator. With arbitrary allowed response traces and a requirement to succeed on **every** response, a fixed bundle decodes iff the sets of complete visible transcripts for differently targeted cases are disjoint. A common transcript precludes decoding; otherwise label each occupied transcript by its unique profile. Under a Cartesian-product term for nonempty per-probe reply sets, disjoint products require a disjoint coordinate, restoring a set-cover test using **guaranteed** separators. Without that term it fails: the permitted pairs \(\{00,11\}\) versus \(\{01,10\}\) have identical coordinate marginals and disjoint joint replies. A tree must likewise serve every allowed continuation. An unbounded silent failure is not a free third symbol.
* Exact answers matter. If a leaf is allowed any action satisfying `fits`, its test is a **common acceptable action** for the leaf, not necessarily a constant vector of reference labels. If abstention is acceptable as an answer on every row, a zero-request procedure always satisfies that different task. Here a refusal is a planning outcome, not a correct target answer.

### 4. Exact implementation and independent checker

**MODEL-ASSUMED — encoding.** Below is a standalone Rust test file, `ast02.rs`, not a repository change. It implements the static, read-once terms above, including per-case availability and bars, incompatible purchases, arbitrary finite integer reply alphabets, and both negative-reply modes. A row key is `(case, field)` within **one** already-bound snapshot. Field 0 is the report, the next `m` fields are checker-only targets, and the rest are probe fields. Source IDs model an already verified binding; the code checks the expected source and an explicit grant list for one participant, not signatures or real-world calibration. Only a *complete* grant list may be used as a closed list. `Off` must have a source row; omission does not encode `Off`.

The mask implementation accepts fewer than 64 probes; larger catalogs get an encoding refusal, not a mathematical negative. Charges are `u64` and sums are `u128`, so even the sum of all representable charges here fits. The subset proof above has no word-size bound. `panel_opt` uses pair coverage; `panel_replay` and `check_panel` do not. `run` is the online tree interface: neither the reference book nor a reference-dependent stopping test is an argument. The generated tree certifies transcript sufficiency; an answer-producing installation additionally needs a lawful decoder.

```rust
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
```

**PROVED — certificate scope.** The panel verifier shares the interpretation of sources, permissions, and charges with the solver; its *factorization and optimality test* is independent of the pair-mask computation. For trees, `tree_replay` verifies an upper bound on all cases by actual traversal, and `bounded` exhausts first requests and all occupied continuations for the lower bound. Integer costs make failure at \(k-1\) sufficient for a positive minimum \(k\). In the read-once model failure even at the sum of all charges excludes every budget. For a submitted adaptive certificate, compare the verified minimum with the budget exactly as for a panel. A machine resource limit while checking a certificate is not an inquiry-budget result.

### 5. Missing evidence and the two institutional experiments

**PROVED — missing target is not impossibility.** With two rows, \(p=*\), and no probes, suppose the available terms do not settle the proposed target at all. The constant-zero interpretation has optimum zero; the interpretation \((0,1)\) has no decoder. Nothing in the accessible reports chooses between them. If there is no operational question or reference method, report `TARGET_UNEVALUABLE`; if only some reference rows are missing, record the missing rows and do not silently shrink \(K\). A purely stipulated complete target table can still support a **conditional mathematical** calculation, not an independently evaluated claim about the institution.

**MODEL-ASSUMED — record discipline.** Conflicting readings for the same bound case, snapshot, and functional field are `INCONSISTENT`; identical reports with different targets on *different* cases are a split, not inconsistent records. For an actual case, intersect the scope with all its linked observations. If the intersection is empty, report inconsistency on that scope, or `OUT_OF_SCOPE` if the case is established to lie elsewhere. Unlinked evidence does not justify either intersecting or overwriting. A rejected request or write is a `BLOCKED_ACTION` on that run. Only the separate, full quantification over procedures gives `IMPOSSIBLE_ON_THESE_TERMS`; in particular it never establishes physical impossibility under different permissions.

**MODEL-ASSUMED — replacement correction fixture.** Use the two rows \(1,2\) in the dossier's \(r_2=0\) fiber. Their source documents carry tokens `red`, `blue`, respectively. The task is \(q_B=[\text{token is red}]\), **not** \(q_A\land q_B\), which is false on all three original rows. In both configurations the issuer writes the same provisional claim `(rev0, 0)` on either case. The public record is these actual bytes plus the common task/version; it contains neither token nor case index. `Keep` also retains the linked token privately; `Drop` retains only the claim. The correction rule on challenge is to parse a linked token, compare its answer with the commitment, and, on mismatch and with a listed writer, append a **new revision**. Without a token it refuses. Parsing, linkage, challenge delivery, and local writer permission are terms, not consequences of decoding.

**PROVED on this fixture — diagnosis is not repair.**

1. **Diagnosis:** The auditor's alternatives are the two *configurations*. Its target is whether this installed procedure can give the right disposition on **both** challenge cases using retained records before any new read. `Keep` can; `Drop` cannot. On public claim bytes alone the configurations coincide. A permitted read-only inspection of the retained field inventory separates them **in this two-configuration fixture**, where field contents, parsing code, and writer terms are independently fixed. An unverified self-description of competence does not. This inspection need not reveal `red` or `blue` to the institution.
2. **Repair:** Keep the configuration `Drop` fixed. Permit a cost-1 read of the linked source token by its corrector. The alternatives are now the two *cases*, and the target is \(q_B\). The minimum is 1 in the family consisting only of this read: the empty panel collides and the token separates. Supplying the token repairs the information interface; success afterwards does not show prior retention.
3. **Execution:** A model trace on row 1 is `issue(rev0,0); challenge; read(red); parse(1); append(rev1,1,ref-to-read)`. With budget 0 and no retained token the read is unaffordable; with the read completed but the writer gate closed the answer is recoverable and the append is blocked. On row 2 the old commitment is already correct. Even an enabled writer with no delivered challenge need not append anything. These are explicit transition consequences, **not** receipts of a correction actually performed by a real institution. Establishing performance requires the bound challenge, read, and revision records, not a feasible policy.

### 6. What is already in Omega Codex

**SOURCE-REPORTED — symbol-level comparison at the stated pin.**

| Source inspected in the packet | Relation and limit |
|---|---|
| Dossier `institutional_dark_age_review.md` §3.3, CL-06; `finite_checks.py` and `finite_checks_receipt.json` | The static pair-cover equivalence is **already stated**. The supplied checker tests the particular redundant \(q_A\) and restoring \(q_B\) observations at \(r_2\); it is not a minimum-cost panel or adaptive-policy verifier. |
| `fm/lean/Math/CognitiveWarfare/Source/InstitutionsCore.lean` | `InstitutionalReasoning.Image` is a quotient by equal reports; `Recoverable` decodes on that image. `recoverable_iff_fiber_constant`, `profile_recoverable_iff`, `side_recovery_iff`, and `distinct_answers_require_distinct_side_codes` give the immediate descent and side-record comparison. Instantiate the source by \(K\) and the side record by the panel tuple. The quotient construction uses `Quot.lift`; this is not a claim to have ported the choice-bearing construction left at `OWE-8008` in `der_10513_paper002_institutions.md`. The fixed-bit bound is indexed separately at `DER-209`. |
| `fm/lean/CognitiveWarfare/Papers009to014.lean`; `dag/derivations/cw_migration/der_10525_papers009to014.md` | `ScopedWarrant` restricts the pair test; `FiberConstant` is unscoped on its source type. `HasReportDecoder` asks for a function on the **whole report type**. `fiberConstant_of_decoder`, `non_warrant_of_split_fiber`, and `postprocess_cannot_create_decoder` are not an acquisition algorithm. The image formulation avoids choosing any output off-image. `empty_family_inconsistent`, `short_budget_is_refusal`, `unlinked_rejected`, and `finding_does_not_entail_authorization` address different refusal or permission questions. |
| `fm/lean/ReportDescent.lean`, `ReportClosure.lean`; `dag/derivations/12_reasoning/der_13002_report_descent.md`, `der_13004_report_closure.md` | `descends_iff_fibre_constant`, `answers_iff_joint_descent`, and `fibre_memory_bound` distinguish descent and memory size. `closure_iff` and `residue_iff` are the joint-report test and surviving-pair obstruction for finite report families and an integer readout. `combined_reports` and `indicator_sharp` directly oppose single-probe minimality. None prices a restricted catalog merely by counting side states. |
| `fm/lean/Math/CognitiveWarfare/Source/AdaptiveQueries.lean`; `dag/derivations/cw_migration/der_10556_guarded_query.md` | `feasible_iff_plan` and `timed_feasible_split` already give the binary total-reply recursion (`TimedFeasible`, static `allowed`, natural durations, general `fits`). `example_depth_two`, `example_no_depth_one`, `example_fixed_panel_requires_every_query`, and `example_full_panel_identifies` concern **the very four rows above**. `panel_plan_replays` embeds a panel; `permitted_plan_equal_on_indistinguishable` gives the equal-replies obstruction. `query_pair_obstructs_all_budgets` is stated for its integer tolerance task. `Plan.elapsed` budgets the syntactic worst branch; for the exact finite case one can put zero-cost leaves on unoccupied branches. Partial request domains, witnessed `Off`, and per-branch grant checks must not be silently attributed to that binary `allowed : Q → Prop` interface. The migration note points back to `DER-152`. |
| `atlas/archive/100_cognitive_warfare/120_institutions_shared_warrant_and_suppression_of_correction/lean/InstitutionalCorrection.lean`; corresponding README and `papers_009_011.md` | `joint_refinement_recovers_global` checks a particular parity/high-bit readout; the current `Papers009to014` names include `parity_misses_global` and `joint_recovers`. `suppression_prevents_reopen` concerns absence of a witness from the specified archive, not all future inquiry. Also, the archive's `colludingReport` is **negation** of `w`: it is always wrong if read literally but invertible as a bit map. `external_probe_breaks_false_consensus` proves disagreement with that report, not the absence of *any* report-only decoder. |
| `fm/lean/Math/CognitiveWarfare/Source/CheckedArchive.lean`, `InquiryBoundary.lean` | `appendChecked` / `append_checked_iff` test compatible concatenated rows, not factual truth or general revision authority. `second_not_old_definable` and `expanded_second` distinguish an old question language from an explicitly supplied new atom; the new observation is not acquired by proving it can be defined. |

**PROVED — precise projection relation.** The projection obstruction used here is the failure of the inclusion
\[
 \ker p\ \cap\!\!\bigcap_{i\in J}\ker\rho_i \ \subseteq\ \ker A.
\]
A failing pair is a witness relative to this projection. The cover calculation chooses permitted coordinates to remove all such witnesses. It supplies no metric projection, retraction dynamics, geometric gauge, or general theorem that a requested distinction can be measured. The archive location `atlas/archive/060_projection_obstruction` is identified in the supplied `RENAME_MAP.md`; that path map is not a theorem statement. I do not claim a stronger equivalence to a geometric result there, or repository-wide novelty for the optimizer.

**SOURCE-REPORTED — replay targets.** The archive README describes a historical Lean 4.35.0 check and names `receipts/institutional_correction_receipt.json` and `receipts/institutional_correction_axioms.txt` under Paper 011. The pinned checkout's `lean-toolchain` instead specifies **`leanprover/lean4:v4.33.0`**. Neither a historical receipt nor a migration ledger is my axiom census. No new Lean declaration is proposed here.

```text
REVIEWER: PROVED on the declared terms: a legal, aligned panel completes exactly by pair cover; the canonical four-case total-binary family has panel/tree minima 3/2.
ADVERSARY: Two rows, one partial probe. Treating a barred or silent request as an observable negative fabricates a separator.
AUTHOR RESPONSE: REVISE — require a lawful transcript on every occupied branch; count Off only under explicit observable-negative terms. SUSTAIN the cover proof on legal product transcripts.
INDEPENDENT CHECK: NOT REPLAYED. Standalone command: rustc --edition=2021 --test ast02.rs -o ast02-test && ./ast02-test .  The period is punctuation, not a test filter. Independent mathematical lower bounds are the three omitted-column pairs and the binary leaf count.
FINAL DISPOSITION: RETAIN the scoped calculus; REJECT universal one-bit acquisition.
NEXT QUESTION: At the named revision, which declaration, if any, in the projection-obstruction line states a cost minimum over a permission-restricted probe catalog rather than a descent or side-alphabet bound?
```

### Evidence ledger

| claim | scope | exact artifact | remaining debt |
|---|---|---|---|
| PROVED: panel completion iff cover | Legal deterministic product transcript, occupied image | §2 insertion construction; `ast02.rs::panel_opt`, `panel_replay`, `check_panel` above | Rust execution not replayed |
| PROVED: worst-path optimum and strict gap | Read-once terms; exact target profile | §3 recurrence and four-row table; `node`, `tree_replay`, `bounded`, test `four` | Replay; no empirical probe provider tested |
| REFUTED: partiality is automatically an observable bit; one bit always suffices | Strict vs signed-negative interface; indicator-only catalog | §1 two-case witness; §2 \(0,j\) witnesses; test `refusals_and_costs` | Real return/permission semantics must be witnessed |
| PROVED: missing target, inconsistent book, unaffordable panel, and blocked write do not have one interpretation | One bound scope and snapshot | `load`, `Cert`, `Why`; test `invalid_books`; §5 `rev0`/`rev1` trace | Actual linkage, reference method, write and execution receipts |
| SOURCE-REPORTED: dossier finite replay | Supplied three-row suite, not AST-02 optimization | `finite_checks.py` SHA-256 `abe9391c01bc3d2557185354bbeb5cae6c2aa655f1087943ae7939f6c815544c`; `finite_checks_receipt.json` | No independent replay here |
| SOURCE-REPORTED: upstream descent and query declarations | Pin `40baab7b09c37182eba90b447afddadae48c2daa`, files and symbols in §6 | `InstitutionsCore.lean::side_recovery_iff`, `ReportClosure.lean::closure_iff`, `AdaptiveQueries.lean::timed_feasible_split` and four `example_…` declarations | Fresh pinned `lake build`, named-declaration axiom census, and `cargo test --offline --workspace` in `code/rust`; inspect any further projection-specific claim before attribution |

**Decision: retain** the finite observer-completion calculus on the stated terms; **reject** its promotion to universal minimum information, pre-existing institutional competence, or a correction actually performed.