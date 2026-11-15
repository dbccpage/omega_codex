use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

use omega_codex_kernels::presentation::observers::behavioral::Moore;
use serde_json::{json, Value};

struct CountingAlloc;

static TRACKING: AtomicBool = AtomicBool::new(false);
static ALLOC_CALLS: AtomicUsize = AtomicUsize::new(0);
static ALLOC_BYTES: AtomicUsize = AtomicUsize::new(0);
static DEALLOC_CALLS: AtomicUsize = AtomicUsize::new(0);
static ALLOC_TEST_LOCK: Mutex<()> = Mutex::new(());

#[global_allocator]
static GLOBAL_ALLOC: CountingAlloc = CountingAlloc;

unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if TRACKING.load(Ordering::Relaxed) {
            ALLOC_CALLS.fetch_add(1, Ordering::Relaxed);
            ALLOC_BYTES.fetch_add(layout.size(), Ordering::Relaxed);
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        if TRACKING.load(Ordering::Relaxed) {
            DEALLOC_CALLS.fetch_add(1, Ordering::Relaxed);
        }
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct AllocStats {
    alloc_calls: usize,
    alloc_bytes: usize,
    dealloc_calls: usize,
}

fn measure_allocs<F: FnOnce() -> R, R>(f: F) -> (R, AllocStats) {
    let _guard = ALLOC_TEST_LOCK.lock().expect("alloc lock");
    TRACKING.store(false, Ordering::SeqCst);
    ALLOC_CALLS.store(0, Ordering::SeqCst);
    ALLOC_BYTES.store(0, Ordering::SeqCst);
    DEALLOC_CALLS.store(0, Ordering::SeqCst);
    TRACKING.store(true, Ordering::SeqCst);
    let out = f();
    TRACKING.store(false, Ordering::SeqCst);
    (
        out,
        AllocStats {
            alloc_calls: ALLOC_CALLS.load(Ordering::Relaxed),
            alloc_bytes: ALLOC_BYTES.load(Ordering::Relaxed),
            dealloc_calls: DEALLOC_CALLS.load(Ordering::Relaxed),
        },
    )
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct OpCounts {
    readout_evals: u64,
    transition_evals: u64,
    pair_checks: u64,
    signature_passes: u64,
}

/// Canonicalize a state partition so class IDs are assigned in first-appearance
/// order `0, 1, ..., num_classes - 1`.
fn canonicalize_partition(part: &[usize], out: &mut [usize], remap: &mut [usize]) -> usize {
    remap.fill(usize::MAX);
    let mut next = 0usize;
    for (i, &c) in part.iter().enumerate() {
        let mapped = if remap[c] == usize::MAX {
            let id = next;
            remap[c] = id;
            next += 1;
            id
        } else {
            remap[c]
        };
        out[i] = mapped;
    }
    next
}

fn partitions_equivalent(a: &[usize], b: &[usize]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    let mut ca = vec![0usize; n];
    let mut cb = vec![0usize; n];
    let mut ra = vec![usize::MAX; n.max(1)];
    let mut rb = vec![usize::MAX; n.max(1)];
    let ka = canonicalize_partition(a, &mut ca, &mut ra);
    let kb = canonicalize_partition(b, &mut cb, &mut rb);
    ka == kb && ca == cb
}

fn kernel_partition_and_count(moore: &Moore) -> (Vec<usize>, usize, usize) {
    let (classes, depth) = moore.behavioral_partition();
    if classes.is_empty() {
        return (classes, 0, depth);
    }
    let max_id = classes.iter().copied().max().unwrap_or(0);
    let mut canon = vec![0usize; classes.len()];
    let mut remap = vec![usize::MAX; max_id + 1];
    let k = canonicalize_partition(&classes, &mut canon, &mut remap);
    (classes, k, depth)
}

/// Product-BFS coinductive distinguishability table (`O(C * N^2)` baseline).
/// Marks `(x, y)` distinguishable if `observe(x) != observe(y)` or there exists
/// context `c` with `(step(c, x), step(c, y))` marked distinguishable.
fn product_bfs_partition(
    act: &[Vec<usize>],
    observe: &[u64],
) -> (Vec<usize>, usize, OpCounts) {
    let n = observe.len();
    let c_len = act.len();
    let mut ops = OpCounts::default();

    // Reverse transition index: preds[c][y] = list of x such that act[c][x] == y.
    let mut preds = vec![vec![Vec::<usize>::new(); n]; c_len];
    for (c, row) in act.iter().enumerate() {
        for (x, &y) in row.iter().enumerate() {
            preds[c][y].push(x);
            ops.transition_evals += 1;
        }
    }

    let mut diff = vec![false; n * n];
    let mut queue = Vec::<(usize, usize)>::new();

    for x in 0..n {
        for y in (x + 1)..n {
            ops.readout_evals += 2;
            ops.pair_checks += 1;
            if observe[x] != observe[y] {
                diff[x * n + y] = true;
                diff[y * n + x] = true;
                queue.push((x, y));
            }
        }
    }

    let mut head = 0usize;
    while head < queue.len() {
        let (x, y) = queue[head];
        head += 1;
        for pred_c in preds.iter().take(c_len) {
            let px = &pred_c[x];
            let py = &pred_c[y];
            for &ax in px {
                for &ay in py {
                    ops.transition_evals += 2;
                    ops.pair_checks += 1;
                    if ax != ay && !diff[ax * n + ay] {
                        diff[ax * n + ay] = true;
                        diff[ay * n + ax] = true;
                        queue.push((ax, ay));
                    }
                }
            }
        }
    }

    let mut part = vec![usize::MAX; n];
    let mut classes = 0usize;
    for x in 0..n {
        if part[x] != usize::MAX {
            continue;
        }
        part[x] = classes;
        for y in (x + 1)..n {
            ops.pair_checks += 1;
            if !diff[x * n + y] {
                part[y] = classes;
            }
        }
        classes += 1;
    }

    (part, classes, ops)
}

/// Pre-allocated scratch buffers for deterministic partition-refinement signature minimization.
struct RefineCore {
    c: usize,
    classes: Vec<usize>,
    next_classes: Vec<usize>,
    order: Vec<usize>,
    counts: Vec<usize>,
    offsets: Vec<usize>,
    tmp_order: Vec<usize>,
    remap: Vec<usize>,
    target_key: Vec<usize>,
}

impl RefineCore {
    fn new(max_n: usize, c: usize) -> Self {
        Self {
            c,
            classes: vec![0; max_n],
            next_classes: vec![0; max_n],
            order: vec![0; max_n],
            counts: vec![0; max_n + 1],
            offsets: vec![0; max_n + 1],
            tmp_order: vec![0; max_n],
            remap: vec![0; max_n + 1],
            target_key: vec![0; max_n],
        }
    }

    fn refine_prefix_in_place(
        &mut self,
        len: usize,
        act: &[Vec<usize>],
        observe: &[u64],
    ) -> (usize, OpCounts) {
        if len == 0 {
            return (0, OpCounts::default());
        }

        let mut ops = OpCounts::default();

        for i in 0..len {
            self.order[i] = i;
        }
        self.order[..len].sort_unstable_by_key(|&x| observe[x]);
        ops.readout_evals += len as u64;

        let mut num_classes = 0usize;
        let first = self.order[0];
        self.classes[first] = 0;
        let mut prev_obs = observe[first];
        for i in 1..len {
            let x = self.order[i];
            let obs = observe[x];
            ops.readout_evals += 1;
            if obs != prev_obs {
                num_classes += 1;
                prev_obs = obs;
            }
            self.classes[x] = num_classes;
        }
        num_classes += 1;
        ops.signature_passes += 1;

        if num_classes == len {
            let canon_classes = canonicalize_partition(
                &self.classes[..len],
                &mut self.next_classes[..len],
                &mut self.remap[..num_classes],
            );
            self.classes[..len].copy_from_slice(&self.next_classes[..len]);
            return (canon_classes, ops);
        }

        loop {
            for i in 0..len {
                self.order[i] = i;
            }

            for c_idx in (0..self.c).rev() {
                self.counts[..num_classes].fill(0);
                for &x in &self.order[..len] {
                    let y = act[c_idx][x];
                    let cls = self.classes[y];
                    self.target_key[x] = cls;
                    self.counts[cls] += 1;
                    ops.transition_evals += 1;
                }
                let mut acc = 0usize;
                for k in 0..num_classes {
                    self.offsets[k] = acc;
                    acc += self.counts[k];
                }
                for &x in &self.order[..len] {
                    let key = self.target_key[x];
                    let pos = self.offsets[key];
                    self.offsets[key] = pos + 1;
                    self.tmp_order[pos] = x;
                }
                self.order[..len].copy_from_slice(&self.tmp_order[..len]);
            }

            self.counts[..num_classes].fill(0);
            for &x in &self.order[..len] {
                self.counts[self.classes[x]] += 1;
            }
            let mut acc = 0usize;
            for k in 0..num_classes {
                self.offsets[k] = acc;
                acc += self.counts[k];
            }
            for &x in &self.order[..len] {
                let key = self.classes[x];
                let pos = self.offsets[key];
                self.offsets[key] = pos + 1;
                self.tmp_order[pos] = x;
            }
            self.order[..len].copy_from_slice(&self.tmp_order[..len]);

            let mut new_num_classes = 0usize;
            let mut rep = self.order[0];
            self.next_classes[rep] = 0;
            for idx in 1..len {
                let x = self.order[idx];
                let mut same = self.classes[x] == self.classes[rep];
                ops.pair_checks += 1;
                if same {
                    for act_row in act.iter().take(self.c) {
                        ops.transition_evals += 2;
                        ops.pair_checks += 1;
                        if self.classes[act_row[x]] != self.classes[act_row[rep]] {
                            same = false;
                            break;
                        }
                    }
                }
                if !same {
                    new_num_classes += 1;
                    rep = x;
                }
                self.next_classes[x] = new_num_classes;
            }
            new_num_classes += 1;
            ops.signature_passes += 1;

            self.classes[..len].copy_from_slice(&self.next_classes[..len]);
            if new_num_classes == num_classes || new_num_classes == len {
                let canon_classes = canonicalize_partition(
                    &self.classes[..len],
                    &mut self.next_classes[..len],
                    &mut self.remap[..new_num_classes],
                );
                self.classes[..len].copy_from_slice(&self.next_classes[..len]);
                return (canon_classes, ops);
            }
            num_classes = new_num_classes;
        }
    }
}

/// Pre-allocated workspace for deterministic partition-refinement signature minimization
/// and two-phase incremental congruence + quotient-minimality repair.
/// Zero allocations are performed inside `refine_in_place`, `check_congruence_in_place`,
/// and `verify_or_repair_quotient_in_place`.
struct RefinementWorkspace {
    n: usize,
    c: usize,
    core: RefineCore,
    q_obs: Vec<u64>,
    q_act: Vec<Vec<usize>>,
}

type RadixWorkspace = RefinementWorkspace;

/// Pre-allocated Hopcroft `O(|C| N log N)` block-splitting workspace (`with_capacity`).
/// All buffers (inverse transition CSR, `elems`/`pos`/`block_first`/`block_len`/`class_of`,
/// touched tracking, `(block, context)` worklist, and canonical remap) are allocated once in
/// `with_capacity`; `refine_in_place` executes with zero heap allocations.
struct HopcroftWorkspace {
    max_states: usize,
    max_contexts: usize,
    #[allow(dead_code)]
    max_obs: usize,
    inv_head: Vec<usize>,
    inv_write: Vec<usize>,
    inv_preds: Vec<usize>,
    elems: Vec<usize>,
    pos: Vec<usize>,
    class_of: Vec<usize>,
    canon_out: Vec<usize>,
    remap: Vec<usize>,
    block_first: Vec<usize>,
    block_len: Vec<usize>,
    splitter_buf: Vec<usize>,
    split_count: Vec<usize>,
    block_touched: Vec<bool>,
    touched_blocks: Vec<usize>,
    worklist_b: Vec<usize>,
    worklist_c: Vec<usize>,
    last_n: usize,
}

impl HopcroftWorkspace {
    fn with_capacity(max_states: usize, max_contexts: usize, max_obs: usize) -> Self {
        let cap_n = max_states.max(1);
        let cap_c = max_contexts.max(1);
        Self {
            max_states,
            max_contexts,
            max_obs,
            inv_head: vec![0; cap_c * (cap_n + 1)],
            inv_write: vec![0; cap_n],
            inv_preds: vec![0; cap_c * cap_n],
            elems: vec![0; cap_n],
            pos: vec![0; cap_n],
            class_of: vec![0; cap_n],
            canon_out: vec![0; cap_n],
            remap: vec![0; cap_n],
            block_first: vec![0; cap_n],
            block_len: vec![0; cap_n],
            splitter_buf: vec![0; cap_n],
            split_count: vec![0; cap_n],
            block_touched: vec![false; cap_n],
            touched_blocks: Vec::with_capacity(cap_n),
            worklist_b: vec![0; cap_n * cap_c],
            worklist_c: vec![0; cap_n * cap_c],
            last_n: 0,
        }
    }

    fn classes(&self) -> &[usize] {
        &self.class_of[..self.last_n]
    }

    fn refine_in_place(&mut self, act: &[Vec<usize>], observe: &[u64]) -> (usize, OpCounts) {
        self.refine_prefix_in_place(observe.len(), act.len(), act, observe)
    }

    fn refine_prefix_in_place(
        &mut self,
        n: usize,
        c: usize,
        act: &[Vec<usize>],
        observe: &[u64],
    ) -> (usize, OpCounts) {
        assert!(n <= self.max_states, "n={n} > max_states={}", self.max_states);
        assert!(
            c <= self.max_contexts,
            "c={c} > max_contexts={}",
            self.max_contexts
        );
        assert!(
            observe.len() >= n && act.len() >= c,
            "prefix bounds n={n} c={c} exceed slice lengths obs={} act={}",
            observe.len(),
            act.len()
        );
        self.last_n = n;
        if n == 0 {
            return (0, OpCounts::default());
        }

        let mut ops = OpCounts::default();

        // 1. Initial partition by output observation (`sort_unstable_by_key` allocates 0 bytes).
        for i in 0..n {
            self.elems[i] = i;
        }
        self.elems[..n].sort_unstable_by_key(|&x| observe[x]);
        ops.readout_evals += n as u64;

        let mut num_blocks = 0usize;
        let mut prev_obs = observe[self.elems[0]];
        let mut cur_start = 0usize;
        let mut largest_block = 0usize;
        let mut largest_len = 0usize;

        for i in 0..n {
            let x = self.elems[i];
            let obs = observe[x];
            if i > 0 {
                ops.readout_evals += 1;
            }
            if i > 0 && obs != prev_obs {
                let len = i - cur_start;
                self.block_first[num_blocks] = cur_start;
                self.block_len[num_blocks] = len;
                if len > largest_len {
                    largest_len = len;
                    largest_block = num_blocks;
                }
                num_blocks += 1;
                cur_start = i;
                prev_obs = obs;
            }
            self.pos[x] = i;
            self.class_of[x] = num_blocks;
        }
        let last_len = n - cur_start;
        self.block_first[num_blocks] = cur_start;
        self.block_len[num_blocks] = last_len;
        if last_len > largest_len {
            largest_block = num_blocks;
        }
        num_blocks += 1;
        ops.signature_passes += 1;

        if num_blocks == 1 || num_blocks == n || c == 0 {
            let k = canonicalize_partition(
                &self.class_of[..n],
                &mut self.canon_out[..n],
                &mut self.remap[..num_blocks],
            );
            self.class_of[..n].copy_from_slice(&self.canon_out[..n]);
            return (k, ops);
        }

        // 2. Build inverse transition CSR in-place across all `c` contexts.
        for (c_idx, act_row) in act.iter().take(c).enumerate() {
            debug_assert!(act_row.len() >= n);
            let hbase = c_idx * (n + 1);
            let ebase = c_idx * n;
            self.inv_head[hbase..hbase + n + 1].fill(0);
            for &y in act_row.iter().take(n) {
                self.inv_head[hbase + y + 1] += 1;
                ops.transition_evals += 1;
            }
            for y in 0..n {
                self.inv_head[hbase + y + 1] += self.inv_head[hbase + y];
            }
            self.inv_write[..n].copy_from_slice(&self.inv_head[hbase..hbase + n]);
            for (x, &y) in act_row.iter().enumerate().take(n) {
                let dst = self.inv_write[y];
                self.inv_write[y] = dst + 1;
                self.inv_preds[ebase + dst] = x;
                ops.transition_evals += 1;
            }
        }

        // 3. Seed `(block, context)` worklist, omitting the single largest initial block.
        self.block_touched[..n].fill(false);
        self.split_count[..n].fill(0);
        self.touched_blocks.clear();

        let mut wl_head = 0usize;
        let mut wl_tail = 0usize;
        for b in 0..num_blocks {
            if b == largest_block {
                continue;
            }
            for c_idx in 0..c {
                self.worklist_b[wl_tail] = b;
                self.worklist_c[wl_tail] = c_idx;
                wl_tail += 1;
            }
        }

        // 4. Process `(splitter, context)` pairs using smaller-half pushing.
        while wl_head < wl_tail {
            let s_block = self.worklist_b[wl_head];
            let c_idx = self.worklist_c[wl_head];
            wl_head += 1;
            ops.signature_passes += 1;

            let s_first = self.block_first[s_block];
            let s_len = self.block_len[s_block];
            self.splitter_buf[..s_len].copy_from_slice(&self.elems[s_first..s_first + s_len]);

            let hbase = c_idx * (n + 1);
            let ebase = c_idx * n;

            for idx in 0..s_len {
                let y = self.splitter_buf[idx];
                let p_start = self.inv_head[hbase + y];
                let p_end = self.inv_head[hbase + y + 1];
                ops.transition_evals += 1;
                for p_ptr in p_start..p_end {
                    let p = self.inv_preds[ebase + p_ptr];
                    let b = self.class_of[p];
                    ops.transition_evals += 1;
                    ops.pair_checks += 1;

                    let cnt = self.split_count[b];
                    let cur_pos = self.pos[p];
                    let target_pos = self.block_first[b] + cnt;
                    if cur_pos != target_pos {
                        let other = self.elems[target_pos];
                        self.elems[cur_pos] = other;
                        self.elems[target_pos] = p;
                        self.pos[p] = target_pos;
                        self.pos[other] = cur_pos;
                    }
                    self.split_count[b] = cnt + 1;
                    if !self.block_touched[b] {
                        self.block_touched[b] = true;
                        self.touched_blocks.push(b);
                    }
                }
            }

            for t_idx in 0..self.touched_blocks.len() {
                let b = self.touched_blocks[t_idx];
                let k = self.split_count[b];
                let m = self.block_len[b];
                let first = self.block_first[b];
                self.split_count[b] = 0;
                self.block_touched[b] = false;
                ops.pair_checks += 1;

                if k == 0 || k == m {
                    continue;
                }

                let b_new = num_blocks;
                num_blocks += 1;
                // Keep larger half in `b`, assign smaller half to `b_new` (minimizing relabel & push work).
                if k <= m - k {
                    self.block_first[b] = first + k;
                    self.block_len[b] = m - k;
                    self.block_first[b_new] = first;
                    self.block_len[b_new] = k;
                } else {
                    self.block_len[b] = k;
                    self.block_first[b_new] = first + k;
                    self.block_len[b_new] = m - k;
                }

                let new_first = self.block_first[b_new];
                let new_len = self.block_len[b_new];
                for pos_i in new_first..new_first + new_len {
                    let st = self.elems[pos_i];
                    self.class_of[st] = b_new;
                }
                ops.pair_checks += new_len as u64;

                // Enqueue smaller half `b_new` across all contexts; if `(b, ctx)` is already queued,
                // both sub-blocks end up queued (`b` and `b_new`); otherwise `b_new` alone suffices.
                for ctx in 0..c {
                    self.worklist_b[wl_tail] = b_new;
                    self.worklist_c[wl_tail] = ctx;
                    wl_tail += 1;
                }
                ops.pair_checks += c as u64;
            }
            self.touched_blocks.clear();

            if num_blocks == n {
                break;
            }
        }

        let k = canonicalize_partition(
            &self.class_of[..n],
            &mut self.canon_out[..n],
            &mut self.remap[..num_blocks],
        );
        self.class_of[..n].copy_from_slice(&self.canon_out[..n]);
        (k, ops)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DynamicUpdateTier {
    WithinClassO1,
    AcyclicConeSig,
    ReducedSuperNodeHopcroft,
    DirectFullHopcroft,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ShrinkError {
    TargetExceedsCurrent {
        requested_n: usize,
        current_n: usize,
    },
    NonClosedTail {
        pred: usize,
        ctx: usize,
        target: usize,
        new_n: usize,
    },
}

const SIG_EMPTY: usize = usize::MAX;
const SIG_TOMBSTONE: usize = usize::MAX - 1;

#[inline]
fn mix_sig64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[inline]
fn add_assign_ops(dst: &mut OpCounts, src: OpCounts) {
    dst.readout_evals += src.readout_evals;
    dst.transition_evals += src.transition_evals;
    dst.pair_checks += src.pair_checks;
    dst.signature_passes += src.signature_passes;
}

/// Zero-allocation dynamic Moore behavioral quotient maintainer (`HYP-B1`).
///
/// Updates preserve exact behavioral equivalence against `Moore::behavioral_partition()`
/// across transition updates (`update_transition`), batched multi-edge transition updates
/// (`update_transitions_batch_adaptive`), and observation edits (`update_observation`):
/// - Tier 0 (`WithinClassO1`): target stays in the same behavioral class (`witnessed O(1)`).
/// - Tier 1 (`AcyclicConeSig`): backward reachability cone is strictly acyclic (no self-loops
///   or multi-node cycles); re-evaluates signatures in reverse-reach topological order.
/// - Tier 2 (`ReducedSuperNodeHopcroft`): cyclic backward cone collapsed with one exterior
///   supernode per surviving behavioral class and solved via pre-allocated Hopcroft refinement.
/// - Tier 3 (`DirectFullHopcroft`): adaptive full-carrier `HopcroftWorkspace` reset when
///   `c >= 1 && |cone| == n` or a cyclic cone satisfies `2 * (|cone| + num_ext) > n`.
struct DynamicHopcroftWorkspace {
    max_states: usize,
    max_contexts: usize,
    n: usize,
    c: usize,
    k: usize,
    act: Vec<Vec<usize>>,
    obs: Vec<u64>,
    pred_head: Vec<usize>,
    pred_prev: Vec<usize>,
    pred_next: Vec<usize>,
    class_of: Vec<usize>,
    member_head: Vec<usize>,
    member_prev: Vec<usize>,
    member_next: Vec<usize>,
    member_count: Vec<usize>,
    free_ids: Vec<usize>,
    free_top: usize,
    active_classes: Vec<usize>,
    class_active_pos: Vec<usize>,
    cls_hash: Vec<u64>,
    cls_slot: Vec<usize>,
    hash_mask: usize,
    slots: Vec<usize>,
    live_entries: usize,
    tombstones: usize,
    in_cone: Vec<bool>,
    cone_idx: Vec<usize>,
    cone: Vec<usize>,
    out_deg: Vec<usize>,
    topo_order: Vec<usize>,
    ext_of_class: Vec<usize>,
    ext_class_of_node: Vec<usize>,
    block_to_cls: Vec<usize>,
    newly_allocated: Vec<usize>,
    super_act: Vec<Vec<usize>>,
    super_obs: Vec<u64>,
    hopcroft: HopcroftWorkspace,
    canon_out: Vec<usize>,
    canon_remap: Vec<usize>,
}

impl DynamicHopcroftWorkspace {
    fn with_capacity(max_states: usize, max_contexts: usize) -> Self {
        let cap_n = max_states.max(1);
        let cap_c = max_contexts.max(1);
        let hash_cap = (cap_n * 4).next_power_of_two().max(16);
        Self {
            max_states: cap_n,
            max_contexts: cap_c,
            n: 0,
            c: 0,
            k: 0,
            act: vec![vec![0; cap_n]; cap_c],
            obs: vec![0; cap_n],
            pred_head: vec![usize::MAX; cap_c * cap_n],
            pred_prev: vec![usize::MAX; cap_c * cap_n],
            pred_next: vec![usize::MAX; cap_c * cap_n],
            class_of: vec![0; cap_n],
            member_head: vec![usize::MAX; cap_n],
            member_prev: vec![usize::MAX; cap_n],
            member_next: vec![usize::MAX; cap_n],
            member_count: vec![0; cap_n],
            free_ids: vec![0; cap_n],
            free_top: 0,
            active_classes: vec![0; cap_n],
            class_active_pos: vec![usize::MAX; cap_n],
            cls_hash: vec![0; cap_n],
            cls_slot: vec![usize::MAX; cap_n],
            hash_mask: hash_cap - 1,
            slots: vec![SIG_EMPTY; hash_cap],
            live_entries: 0,
            tombstones: 0,
            in_cone: vec![false; cap_n],
            cone_idx: vec![0; cap_n],
            cone: Vec::with_capacity(cap_n),
            out_deg: vec![0; cap_n],
            topo_order: Vec::with_capacity(cap_n),
            ext_of_class: vec![0; cap_n],
            ext_class_of_node: vec![0; cap_n],
            block_to_cls: vec![usize::MAX; cap_n],
            newly_allocated: Vec::with_capacity(cap_n),
            super_act: vec![vec![0; cap_n]; cap_c],
            super_obs: vec![0; cap_n],
            hopcroft: HopcroftWorkspace::with_capacity(cap_n, cap_c, cap_n),
            canon_out: vec![0; cap_n],
            canon_remap: vec![0; cap_n],
        }
    }

    fn classes(&self) -> &[usize] {
        &self.class_of[..self.n]
    }

    fn canonical_classes(&mut self) -> &[usize] {
        if self.n == 0 {
            return &self.canon_out[..0];
        }
        canonicalize_partition(
            &self.class_of[..self.n],
            &mut self.canon_out[..self.n],
            &mut self.canon_remap[..self.n],
        );
        &self.canon_out[..self.n]
    }

    fn num_classes(&self) -> usize {
        self.k
    }

    #[inline]
    fn push_pred(&mut self, c_idx: usize, u: usize, tgt: usize) {
        let e = c_idx * self.max_states + u;
        let h = c_idx * self.max_states + tgt;
        let old_head = self.pred_head[h];
        self.pred_prev[e] = usize::MAX;
        self.pred_next[e] = old_head;
        if old_head != usize::MAX {
            self.pred_prev[c_idx * self.max_states + old_head] = u;
        }
        self.pred_head[h] = u;
    }

    #[inline]
    fn remove_pred(&mut self, c_idx: usize, u: usize, old_tgt: usize) {
        let e = c_idx * self.max_states + u;
        let h = c_idx * self.max_states + old_tgt;
        let prev = self.pred_prev[e];
        let next = self.pred_next[e];
        if prev != usize::MAX {
            self.pred_next[c_idx * self.max_states + prev] = next;
        } else {
            self.pred_head[h] = next;
        }
        if next != usize::MAX {
            self.pred_prev[c_idx * self.max_states + next] = prev;
        }
        self.pred_prev[e] = usize::MAX;
        self.pred_next[e] = usize::MAX;
    }

    #[inline]
    fn attach_member(&mut self, cls: usize, x: usize) {
        let old_h = self.member_head[cls];
        self.member_prev[x] = usize::MAX;
        self.member_next[x] = old_h;
        if old_h != usize::MAX {
            self.member_prev[old_h] = x;
        }
        self.member_head[cls] = x;
        self.member_count[cls] += 1;
        self.class_of[x] = cls;
    }

    #[inline]
    fn alloc_class(&mut self) -> usize {
        debug_assert!(self.free_top > 0, "free class stack underflow");
        self.free_top -= 1;
        let cls = self.free_ids[self.free_top];
        self.member_head[cls] = usize::MAX;
        self.member_count[cls] = 0;
        self.cls_slot[cls] = usize::MAX;
        self.active_classes[self.k] = cls;
        self.class_active_pos[cls] = self.k;
        self.k += 1;
        cls
    }

    #[inline]
    fn detach_member(&mut self, x: usize) {
        let cls = self.class_of[x];
        let prev = self.member_prev[x];
        let next = self.member_next[x];
        if prev != usize::MAX {
            self.member_next[prev] = next;
        } else {
            self.member_head[cls] = next;
        }
        if next != usize::MAX {
            self.member_prev[next] = prev;
        }
        self.member_prev[x] = usize::MAX;
        self.member_next[x] = usize::MAX;
        self.member_count[cls] -= 1;
        if self.member_count[cls] == 0 {
            let slot = self.cls_slot[cls];
            if slot != usize::MAX {
                self.slots[slot] = SIG_TOMBSTONE;
                self.live_entries -= 1;
                self.tombstones += 1;
                self.cls_slot[cls] = usize::MAX;
            }
            let pos = self.class_active_pos[cls];
            let last = self.active_classes[self.k - 1];
            self.active_classes[pos] = last;
            self.class_active_pos[last] = pos;
            self.class_active_pos[cls] = usize::MAX;
            self.k -= 1;
            self.free_ids[self.free_top] = cls;
            self.free_top += 1;
        }
    }

    #[inline]
    fn sig_hash_with_ops(&self, v: usize, ops: &mut OpCounts) -> u64 {
        let mut h = mix_sig64(self.obs[v]);
        ops.readout_evals += 1;
        for c_idx in 0..self.c {
            let succ_cls = self.class_of[self.act[c_idx][v]];
            let mix_in = (c_idx as u64)
                .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                .wrapping_add(succ_cls as u64 + 1);
            h = mix_sig64(h ^ mix_in);
            ops.transition_evals += 1;
        }
        h
    }

    #[inline]
    fn sigs_equal_with_ops(&self, a: usize, b: usize, ops: &mut OpCounts) -> bool {
        ops.readout_evals += 1;
        ops.pair_checks += 1;
        if self.obs[a] != self.obs[b] {
            return false;
        }
        for c_idx in 0..self.c {
            ops.transition_evals += 2;
            ops.pair_checks += 1;
            if self.class_of[self.act[c_idx][a]] != self.class_of[self.act[c_idx][b]] {
                return false;
            }
        }
        true
    }

    fn rehash_in_place(&mut self) {
        self.slots.fill(SIG_EMPTY);
        self.tombstones = 0;
        self.live_entries = 0;
        for i in 0..self.k {
            let cls = self.active_classes[i];
            if self.cls_slot[cls] == usize::MAX {
                continue;
            }
            let h = self.cls_hash[cls];
            let mut idx = (h as usize) & self.hash_mask;
            while self.slots[idx] != SIG_EMPTY {
                idx = (idx + 1) & self.hash_mask;
            }
            self.slots[idx] = cls;
            self.cls_slot[cls] = idx;
            self.live_entries += 1;
        }
    }

    fn sig_insert_unique(&mut self, cls: usize, h: u64) {
        if (self.live_entries + self.tombstones) * 4 >= self.slots.len() * 3 {
            self.rehash_in_place();
        }
        let mut idx = (h as usize) & self.hash_mask;
        let mut first_tomb = usize::MAX;
        loop {
            let entry = self.slots[idx];
            if entry == SIG_EMPTY {
                let dst = if first_tomb != usize::MAX {
                    self.tombstones -= 1;
                    first_tomb
                } else {
                    idx
                };
                self.slots[dst] = cls;
                self.cls_slot[cls] = dst;
                self.cls_hash[cls] = h;
                self.live_entries += 1;
                return;
            }
            if entry == SIG_TOMBSTONE && first_tomb == usize::MAX {
                first_tomb = idx;
            }
            debug_assert!(
                entry == SIG_TOMBSTONE || entry != cls,
                "duplicate class insertion in sig_table"
            );
            idx = (idx + 1) & self.hash_mask;
        }
    }

    fn sig_find_or_insert(&mut self, v: usize, ops: &mut OpCounts) -> usize {
        if (self.live_entries + self.tombstones) * 4 >= self.slots.len() * 3 {
            self.rehash_in_place();
        }
        let h = self.sig_hash_with_ops(v, ops);
        let mut idx = (h as usize) & self.hash_mask;
        let mut first_tomb = usize::MAX;
        loop {
            let entry = self.slots[idx];
            ops.pair_checks += 1;
            if entry == SIG_EMPTY {
                let new_cls = self.alloc_class();
                self.attach_member(new_cls, v);
                let dst = if first_tomb != usize::MAX {
                    self.tombstones -= 1;
                    first_tomb
                } else {
                    idx
                };
                self.slots[dst] = new_cls;
                self.cls_slot[new_cls] = dst;
                self.cls_hash[new_cls] = h;
                self.live_entries += 1;
                return new_cls;
            }
            if entry == SIG_TOMBSTONE {
                if first_tomb == usize::MAX {
                    first_tomb = idx;
                }
            } else if self.cls_hash[entry] == h {
                let rep = self.member_head[entry];
                if self.sigs_equal_with_ops(v, rep, ops) {
                    self.attach_member(entry, v);
                    return entry;
                }
            }
            idx = (idx + 1) & self.hash_mask;
        }
    }

    fn reinit_partitions_in_place(&mut self, charge_sig_ops: bool) -> (usize, OpCounts) {
        let n = self.n;
        let c = self.c;
        self.member_head[..n].fill(usize::MAX);
        self.member_count[..n].fill(0);
        self.class_active_pos[..n].fill(usize::MAX);
        self.cls_slot[..n].fill(usize::MAX);
        self.slots.fill(SIG_EMPTY);
        self.live_entries = 0;
        self.tombstones = 0;

        if n == 0 {
            self.k = 0;
            self.free_top = 0;
            return (0, OpCounts::default());
        }

        let (k, mut ops) = self.hopcroft.refine_prefix_in_place(n, c, &self.act, &self.obs);
        self.class_of[..n].copy_from_slice(&self.hopcroft.classes()[..n]);
        self.k = k;
        self.free_top = 0;
        for id in (k..n).rev() {
            self.free_ids[self.free_top] = id;
            self.free_top += 1;
        }
        for cls in 0..k {
            self.active_classes[cls] = cls;
            self.class_active_pos[cls] = cls;
        }
        for x in (0..n).rev() {
            let cls = self.class_of[x];
            self.attach_member(cls, x);
        }
        let mut throwaway_ops = OpCounts::default();
        let sig_ops = if charge_sig_ops {
            &mut ops
        } else {
            &mut throwaway_ops
        };
        for cls in 0..k {
            let rep = self.member_head[cls];
            let h = self.sig_hash_with_ops(rep, sig_ops);
            self.sig_insert_unique(cls, h);
        }
        (k, ops)
    }

    fn init_from_moore(&mut self, act: &[Vec<usize>], obs: &[u64]) -> (usize, OpCounts) {
        let n = obs.len();
        let c = act.len();
        assert!(n <= self.max_states, "n={n} > max_states={}", self.max_states);
        assert!(
            c <= self.max_contexts,
            "c={c} > max_contexts={}",
            self.max_contexts
        );
        self.n = n;
        self.c = c;
        self.obs[..n].copy_from_slice(obs);
        for (c_idx, row) in act.iter().enumerate() {
            assert_eq!(row.len(), n);
            self.act[c_idx][..n].copy_from_slice(row);
            let hbase = c_idx * self.max_states;
            self.pred_head[hbase..hbase + n].fill(usize::MAX);
            for (u, &tgt) in row.iter().enumerate() {
                self.push_pred(c_idx, u, tgt);
            }
        }
        self.reinit_partitions_in_place(false)
    }

    fn update_transition(
        &mut self,
        u: usize,
        ctx0: usize,
        new_tgt: usize,
    ) -> (DynamicUpdateTier, usize, OpCounts) {
        debug_assert!(u < self.n && ctx0 < self.c && new_tgt < self.n);
        let mut ops = OpCounts::default();
        let old_tgt = self.act[ctx0][u];
        ops.transition_evals += 1;
        if old_tgt == new_tgt {
            return (DynamicUpdateTier::WithinClassO1, self.k, ops);
        }

        let old_tgt_cls = self.class_of[old_tgt];
        let new_tgt_cls = self.class_of[new_tgt];
        self.act[ctx0][u] = new_tgt;
        self.remove_pred(ctx0, u, old_tgt);
        self.push_pred(ctx0, u, new_tgt);
        ops.transition_evals += 4;
        ops.pair_checks += 1;

        if old_tgt_cls == new_tgt_cls {
            return (DynamicUpdateTier::WithinClassO1, self.k, ops);
        }

        self.repair_cone_from(u, ops)
    }

    fn update_transitions_batch_adaptive(
        &mut self,
        edits: &[(usize, usize, usize)],
    ) -> (DynamicUpdateTier, usize, OpCounts) {
        if edits.is_empty() {
            return (DynamicUpdateTier::WithinClassO1, self.k, OpCounts::default());
        }
        self.cone.clear();
        let mut ops = OpCounts::default();
        for &(u, ctx0, new_tgt) in edits {
            debug_assert!(u < self.n && ctx0 < self.c && new_tgt < self.n);
            let old_tgt = self.act[ctx0][u];
            ops.transition_evals += 1;
            if old_tgt == new_tgt {
                continue;
            }
            let old_tgt_cls = self.class_of[old_tgt];
            let new_tgt_cls = self.class_of[new_tgt];
            self.act[ctx0][u] = new_tgt;
            self.remove_pred(ctx0, u, old_tgt);
            self.push_pred(ctx0, u, new_tgt);
            ops.transition_evals += 4;
            ops.pair_checks += 1;
            if old_tgt_cls != new_tgt_cls && !self.in_cone[u] {
                self.in_cone[u] = true;
                self.cone_idx[u] = self.cone.len();
                self.cone.push(u);
            }
        }
        if self.cone.is_empty() {
            return (DynamicUpdateTier::WithinClassO1, self.k, ops);
        }
        self.repair_seeded_cone(ops, true)
    }

    fn extend_states_adaptive(
        &mut self,
        new_act: &[Vec<usize>],
        new_obs: &[u64],
    ) -> (DynamicUpdateTier, usize, OpCounts) {
        self.extend_and_update_batch_adaptive(new_act, new_obs, &[])
    }

    fn extend_and_update_batch_adaptive(
        &mut self,
        new_act: &[Vec<usize>],
        new_obs: &[u64],
        edits: &[(usize, usize, usize)],
    ) -> (DynamicUpdateTier, usize, OpCounts) {
        let delta = new_obs.len();
        if delta == 0 {
            return self.update_transitions_batch_adaptive(edits);
        }
        assert_eq!(
            new_act.len(),
            self.c,
            "new_act context count {} != workspace c {}",
            new_act.len(),
            self.c
        );
        let old_n = self.n;
        let new_n = old_n + delta;
        assert!(
            new_n <= self.max_states,
            "new_n={new_n} > max_states={}",
            self.max_states
        );

        let mut ops = OpCounts::default();

        // Register fresh class ID slots `old_n..new_n` into the reusable free-ID stack and
        // initialize fresh state slots `old_n..new_n` without reallocating.
        self.member_head[old_n..new_n].fill(usize::MAX);
        self.member_count[old_n..new_n].fill(0);
        self.class_active_pos[old_n..new_n].fill(usize::MAX);
        self.cls_slot[old_n..new_n].fill(usize::MAX);
        for id in (old_n..new_n).rev() {
            self.free_ids[self.free_top] = id;
            self.free_top += 1;
        }

        self.obs[old_n..new_n].copy_from_slice(new_obs);
        self.class_of[old_n..new_n].fill(usize::MAX);
        self.member_prev[old_n..new_n].fill(usize::MAX);
        self.member_next[old_n..new_n].fill(usize::MAX);
        self.in_cone[old_n..new_n].fill(false);
        ops.readout_evals += delta as u64;

        for (c_idx, row) in new_act.iter().enumerate() {
            assert_eq!(
                row.len(),
                delta,
                "new_act[{c_idx}] len {} != delta {delta}",
                row.len()
            );
            self.act[c_idx][old_n..new_n].copy_from_slice(row);
            let hbase = c_idx * self.max_states;
            self.pred_head[hbase + old_n..hbase + new_n].fill(usize::MAX);
            self.pred_prev[hbase + old_n..hbase + new_n].fill(usize::MAX);
            self.pred_next[hbase + old_n..hbase + new_n].fill(usize::MAX);
        }
        self.n = new_n;

        for (c_idx, row) in new_act.iter().enumerate() {
            for (off, &tgt) in row.iter().enumerate() {
                debug_assert!(tgt < new_n);
                self.push_pred(c_idx, old_n + off, tgt);
                ops.transition_evals += 2;
            }
        }

        self.cone.clear();
        for v in old_n..new_n {
            self.in_cone[v] = true;
            self.cone_idx[v] = self.cone.len();
            self.cone.push(v);
        }

        for &(u, ctx0, new_tgt) in edits {
            debug_assert!(u < new_n && ctx0 < self.c && new_tgt < new_n);
            let old_tgt = self.act[ctx0][u];
            ops.transition_evals += 1;
            if old_tgt == new_tgt {
                continue;
            }
            let old_tgt_cls = self.class_of[old_tgt];
            let new_tgt_cls = self.class_of[new_tgt];
            self.act[ctx0][u] = new_tgt;
            self.remove_pred(ctx0, u, old_tgt);
            self.push_pred(ctx0, u, new_tgt);
            ops.transition_evals += 4;
            ops.pair_checks += 1;
            if (old_tgt_cls == usize::MAX
                || new_tgt_cls == usize::MAX
                || old_tgt_cls != new_tgt_cls)
                && !self.in_cone[u]
            {
                self.in_cone[u] = true;
                self.cone_idx[u] = self.cone.len();
                self.cone.push(u);
            }
        }

        self.repair_seeded_cone(ops, true)
    }

    fn update_observation(
        &mut self,
        u: usize,
        new_obs: u64,
    ) -> (DynamicUpdateTier, usize, OpCounts) {
        debug_assert!(u < self.n);
        let ops = OpCounts {
            readout_evals: 1,
            ..OpCounts::default()
        };
        if self.obs[u] == new_obs {
            return (DynamicUpdateTier::WithinClassO1, self.k, ops);
        }
        self.obs[u] = new_obs;
        self.repair_cone_from(u, ops)
    }

    fn repair_cone_from(
        &mut self,
        root: usize,
        ops: OpCounts,
    ) -> (DynamicUpdateTier, usize, OpCounts) {
        self.cone.clear();
        self.in_cone[root] = true;
        self.cone_idx[root] = 0;
        self.cone.push(root);
        self.repair_seeded_cone(ops, false)
    }

    fn repair_seeded_cone(
        &mut self,
        mut ops: OpCounts,
        adaptive: bool,
    ) -> (DynamicUpdateTier, usize, OpCounts) {
        // 1. Expand backward reachability cone from pre-seeded states along preallocated inverse
        //    doubly-linked lists.
        let mut head = 0usize;
        while head < self.cone.len() {
            let cur = self.cone[head];
            head += 1;
            for c_idx in 0..self.c {
                let ebase = c_idx * self.max_states;
                let mut p = self.pred_head[ebase + cur];
                while p != usize::MAX {
                    ops.transition_evals += 1;
                    ops.pair_checks += 1;
                    if !self.in_cone[p] {
                        self.in_cone[p] = true;
                        self.cone_idx[p] = self.cone.len();
                        self.cone.push(p);
                    }
                    p = self.pred_next[ebase + p];
                }
            }
        }

        // Fast adaptive switch when the backward cone covers the full non-empty carrier with c >= 1:
        // every vertex retains out-degree >= 1 into `cone`, so the subgraph is cyclic.
        if adaptive && self.c >= 1 && self.cone.len() == self.n {
            for i in 0..self.cone.len() {
                let v = self.cone[i];
                self.in_cone[v] = false;
            }
            let (k, reinit_ops) = self.reinit_partitions_in_place(true);
            add_assign_ops(&mut ops, reinit_ops);
            return (DynamicUpdateTier::DirectFullHopcroft, k, ops);
        }

        // 2. Self-loop-aware reverse-edge Kahn DAG check over the induced subgraph on `cone`.
        self.topo_order.clear();
        for i in 0..self.cone.len() {
            let v = self.cone[i];
            let mut deg = 0usize;
            for c_idx in 0..self.c {
                ops.transition_evals += 1;
                ops.pair_checks += 1;
                if self.in_cone[self.act[c_idx][v]] {
                    deg += 1;
                }
            }
            self.out_deg[v] = deg;
            if deg == 0 {
                self.topo_order.push(v);
            }
        }

        let mut q_head = 0usize;
        while q_head < self.topo_order.len() {
            let x = self.topo_order[q_head];
            q_head += 1;
            for c_idx in 0..self.c {
                let ebase = c_idx * self.max_states;
                let mut p = self.pred_head[ebase + x];
                while p != usize::MAX {
                    ops.transition_evals += 1;
                    ops.pair_checks += 1;
                    if self.in_cone[p] {
                        self.out_deg[p] -= 1;
                        if self.out_deg[p] == 0 {
                            self.topo_order.push(p);
                        }
                    }
                    p = self.pred_next[ebase + p];
                }
            }
        }

        // 3. Detach every pre-existing node in `cone` from old equivalence classes; surviving
        //    active classes hold only exterior states `z \notin cone`, whose signatures remain fixed.
        for i in 0..self.cone.len() {
            let v = self.cone[i];
            if self.class_of[v] != usize::MAX {
                self.detach_member(v);
                self.class_of[v] = usize::MAX;
            }
        }

        let tier = if self.topo_order.len() == self.cone.len() {
            // Tier 1: Acyclic backward cone; assign signatures in sinks-first topological order.
            ops.signature_passes += 1;
            for i in 0..self.topo_order.len() {
                let v = self.topo_order[i];
                let _ = self.sig_find_or_insert(v, &mut ops);
            }
            DynamicUpdateTier::AcyclicConeSig
        } else if adaptive && 2 * (self.cone.len() + self.k) > self.n {
            // Tier 3: Cyclic supernode instance exceeds adaptive size threshold; reset directly
            // with full in-place Hopcroft refinement.
            for i in 0..self.cone.len() {
                let v = self.cone[i];
                self.in_cone[v] = false;
            }
            let (k, reinit_ops) = self.reinit_partitions_in_place(true);
            add_assign_ops(&mut ops, reinit_ops);
            return (DynamicUpdateTier::DirectFullHopcroft, k, ops);
        } else {
            // Tier 2: Cyclic component inside `cone`; reduce to `|cone| + num_ext_classes` Moore instance.
            let c_len = self.cone.len();
            let num_ext = self.k;
            let m = c_len + num_ext;

            for j in 0..num_ext {
                let cls = self.active_classes[j];
                self.ext_of_class[cls] = c_len + j;
                self.ext_class_of_node[j] = cls;
            }
            for j in 0..num_ext {
                let cls = self.ext_class_of_node[j];
                let rep = self.member_head[cls];
                debug_assert!(!self.in_cone[rep]);
                self.super_obs[c_len + j] = self.obs[rep];
                ops.readout_evals += 1;
                for c_idx in 0..self.c {
                    let tgt = self.act[c_idx][rep];
                    debug_assert!(!self.in_cone[tgt]);
                    self.super_act[c_idx][c_len + j] = self.ext_of_class[self.class_of[tgt]];
                    ops.transition_evals += 1;
                }
            }
            for i in 0..c_len {
                let v = self.cone[i];
                self.super_obs[i] = self.obs[v];
                ops.readout_evals += 1;
                for c_idx in 0..self.c {
                    let tgt = self.act[c_idx][v];
                    self.super_act[c_idx][i] = if self.in_cone[tgt] {
                        self.cone_idx[tgt]
                    } else {
                        self.ext_of_class[self.class_of[tgt]]
                    };
                    ops.transition_evals += 1;
                }
            }

            let (new_super_k, hop_ops) =
                self.hopcroft
                    .refine_prefix_in_place(m, self.c, &self.super_act, &self.super_obs);
            add_assign_ops(&mut ops, hop_ops);

            self.block_to_cls[..new_super_k].fill(usize::MAX);
            for j in 0..num_ext {
                let b = self.hopcroft.classes()[c_len + j];
                debug_assert_eq!(
                    self.block_to_cls[b], usize::MAX,
                    "distinct exterior classes cannot collapse"
                );
                self.block_to_cls[b] = self.ext_class_of_node[j];
            }

            self.newly_allocated.clear();
            for i in 0..c_len {
                let v = self.cone[i];
                let b = self.hopcroft.classes()[i];
                let cls = if self.block_to_cls[b] != usize::MAX {
                    self.block_to_cls[b]
                } else {
                    let fresh = self.alloc_class();
                    self.block_to_cls[b] = fresh;
                    self.newly_allocated.push(fresh);
                    fresh
                };
                self.attach_member(cls, v);
            }
            ops.pair_checks += m as u64;

            // All states in `cone` now have final `class_of`; index newly created classes in `sig_table`.
            for idx in 0..self.newly_allocated.len() {
                let new_cls = self.newly_allocated[idx];
                let rep = self.member_head[new_cls];
                let h = self.sig_hash_with_ops(rep, &mut ops);
                self.sig_insert_unique(new_cls, h);
            }

            DynamicUpdateTier::ReducedSuperNodeHopcroft
        };

        for i in 0..self.cone.len() {
            let v = self.cone[i];
            self.in_cone[v] = false;
        }
        (tier, self.k, ops)
    }

    fn shrink_closed_tail_adaptive(
        &mut self,
        new_n: usize,
    ) -> Result<(DynamicUpdateTier, usize, OpCounts), ShrinkError> {
        let old_n = self.n;
        if new_n > old_n {
            return Err(ShrinkError::TargetExceedsCurrent {
                requested_n: new_n,
                current_n: old_n,
            });
        }
        if new_n == old_n {
            return Ok((DynamicUpdateTier::WithinClassO1, self.k, OpCounts::default()));
        }

        let mut ops = OpCounts::default();
        // Atomic closure pre-check: reject before mutating any state if any surviving
        // vertex `p < new_n` transitions into the candidate dropped tail `new_n..old_n`.
        for c_idx in 0..self.c {
            let hbase = c_idx * self.max_states;
            for t in new_n..old_n {
                let mut p = self.pred_head[hbase + t];
                while p != usize::MAX {
                    ops.transition_evals += 1;
                    ops.pair_checks += 1;
                    if p < new_n {
                        return Err(ShrinkError::NonClosedTail {
                            pred: p,
                            ctx: c_idx,
                            target: t,
                            new_n,
                        });
                    }
                    p = self.pred_next[hbase + p];
                }
            }
        }

        for c_idx in 0..self.c {
            let hbase = c_idx * self.max_states;
            for u in new_n..old_n {
                let old_tgt = self.act[c_idx][u];
                self.remove_pred(c_idx, u, old_tgt);
                ops.transition_evals += 2;
            }
            self.pred_head[hbase + new_n..hbase + old_n].fill(usize::MAX);
            self.pred_prev[hbase + new_n..hbase + old_n].fill(usize::MAX);
            self.pred_next[hbase + new_n..hbase + old_n].fill(usize::MAX);
        }
        self.in_cone[new_n..old_n].fill(false);

        for u in new_n..old_n {
            ops.readout_evals += 1;
            if self.class_of[u] != usize::MAX {
                self.detach_member(u);
                self.class_of[u] = usize::MAX;
            }
        }

        // Preserve the class-ID invariant `{0..new_n} = active_classes[0..k] ⊔ free_ids[0..free_top]`
        // with zero allocations by discarding freed IDs `>= new_n` and relocating any surviving
        // class whose ID was `>= new_n`.
        let mut kept_free = 0usize;
        for i in 0..self.free_top {
            let id = self.free_ids[i];
            if id < new_n {
                self.free_ids[kept_free] = id;
                kept_free += 1;
            }
        }
        self.free_top = kept_free;

        let mut relocated_any = false;
        for pos in 0..self.k {
            let old_cls = self.active_classes[pos];
            if old_cls >= new_n {
                relocated_any = true;
                debug_assert!(self.free_top > 0, "no free class ID < new_n={new_n}");
                self.free_top -= 1;
                let dst_cls = self.free_ids[self.free_top];
                debug_assert!(dst_cls < new_n);

                let head = self.member_head[old_cls];
                let cnt = self.member_count[old_cls];
                self.member_head[dst_cls] = head;
                self.member_count[dst_cls] = cnt;
                self.member_head[old_cls] = usize::MAX;
                self.member_count[old_cls] = 0;

                let mut m = head;
                while m != usize::MAX {
                    self.class_of[m] = dst_cls;
                    m = self.member_next[m];
                }

                let old_slot = self.cls_slot[old_cls];
                if old_slot != usize::MAX {
                    self.slots[old_slot] = SIG_TOMBSTONE;
                    self.live_entries -= 1;
                    self.tombstones += 1;
                    self.cls_slot[old_cls] = usize::MAX;
                }
                self.cls_slot[dst_cls] = usize::MAX;
                self.active_classes[pos] = dst_cls;
                self.class_active_pos[dst_cls] = pos;
                self.class_active_pos[old_cls] = usize::MAX;
            }
        }

        self.member_head[new_n..old_n].fill(usize::MAX);
        self.member_count[new_n..old_n].fill(0);
        self.class_active_pos[new_n..old_n].fill(usize::MAX);
        self.cls_slot[new_n..old_n].fill(usize::MAX);

        if new_n == 0 {
            self.slots.fill(SIG_EMPTY);
            self.live_entries = 0;
            self.tombstones = 0;
        } else if relocated_any {
            self.slots.fill(SIG_EMPTY);
            self.live_entries = 0;
            self.tombstones = 0;
            for j in 0..self.k {
                let cls = self.active_classes[j];
                self.cls_slot[cls] = usize::MAX;
            }
            for j in 0..self.k {
                let cls = self.active_classes[j];
                let rep = self.member_head[cls];
                let h = self.sig_hash_with_ops(rep, &mut ops);
                self.sig_insert_unique(cls, h);
            }
        }

        self.n = new_n;
        Ok((DynamicUpdateTier::WithinClassO1, self.k, ops))
    }
}

impl RefinementWorkspace {
    fn new(n: usize, c: usize) -> Self {
        Self {
            n,
            c,
            core: RefineCore::new(n, c),
            q_obs: vec![0; n],
            q_act: vec![vec![0; n]; c],
        }
    }

    fn classes(&self) -> &[usize] {
        &self.core.classes[..self.n]
    }

    fn refine_in_place(
        &mut self,
        act: &[Vec<usize>],
        observe: &[u64],
    ) -> (usize, OpCounts) {
        assert_eq!(observe.len(), self.n);
        assert_eq!(act.len(), self.c);
        self.core.refine_prefix_in_place(self.n, act, observe)
    }

    /// Pre-allocated check whether `part` is a readout-respecting Moore congruence.
    fn check_congruence_in_place(
        &mut self,
        act: &[Vec<usize>],
        observe: &[u64],
        part: &[usize],
    ) -> (bool, OpCounts) {
        let (ok, _distinct, ops) = self.check_congruence_and_distinct_in_place(act, observe, part);
        (ok, ops)
    }

    fn check_congruence_and_distinct_in_place(
        &mut self,
        act: &[Vec<usize>],
        observe: &[u64],
        part: &[usize],
    ) -> (bool, usize, OpCounts) {
        let n = self.n;
        let mut ops = OpCounts::default();
        if part.len() != n || observe.len() != n || act.len() != self.c {
            return (false, 0, ops);
        }
        for row in act {
            if row.len() != n {
                return (false, 0, ops);
            }
        }
        let mut distinct = 0usize;
        self.core.remap[..n].fill(usize::MAX);
        for (x, &cls) in part.iter().enumerate() {
            if cls >= n {
                return (false, 0, ops);
            }
            let rep = self.core.remap[cls];
            if rep == usize::MAX {
                self.core.remap[cls] = x;
                self.q_obs[cls] = observe[x];
                distinct += 1;
                ops.readout_evals += 1;
            } else {
                ops.readout_evals += 2;
                ops.pair_checks += 1;
                if observe[x] != observe[rep] {
                    return (false, distinct, ops);
                }
            }
        }

        for (c_idx, act_row) in act.iter().enumerate().take(self.c) {
            self.core.remap[..n].fill(usize::MAX);
            for (x, &cls) in part.iter().enumerate() {
                let tgt = act_row[x];
                if tgt >= n {
                    return (false, distinct, ops);
                }
                let tgt_cls = part[tgt];
                ops.transition_evals += 1;
                let expected = self.core.remap[cls];
                if expected == usize::MAX {
                    self.core.remap[cls] = tgt_cls;
                    self.q_act[c_idx][cls] = tgt_cls;
                } else {
                    ops.pair_checks += 1;
                    if tgt_cls != expected {
                        return (false, distinct, ops);
                    }
                }
            }
        }
        (true, distinct, ops)
    }

    /// Two-phase exact quotient maintenance after edge edits (zero heap allocations):
    /// 1. Check whether `part` (`k` canonical blocks `0..k`) remains a readout congruence
    ///    while extracting the `k`-state quotient `(q_act, q_obs)`.
    /// 2. If congruence broke, `k == 0 || k > self.n`, `distinct != k`, or any class ID is
    ///    non-canonical (`>= k`), re-refine all `n` states into canonical blocks `0..new_k`.
    /// 3. Otherwise refine only the `k`-state quotient to detect and collapse newly merged
    ///    classes (`new_k < k`), remapping `part` via `0..k -> 0..new_k`.
    fn verify_or_repair_quotient_in_place(
        &mut self,
        act: &[Vec<usize>],
        observe: &[u64],
        part: &mut [usize],
        k: usize,
    ) -> (bool, usize, OpCounts, OpCounts) {
        assert_eq!(
            part.len(),
            self.n,
            "verify_or_repair_quotient_in_place: partition len {} != n {}",
            part.len(),
            self.n
        );
        let (is_cong, distinct, chk_ops) =
            self.check_congruence_and_distinct_in_place(act, observe, part);
        let canonical_k = is_cong
            && k > 0
            && k <= self.n
            && distinct == k
            && part.iter().all(|&cls| cls < k);
        if !canonical_k {
            let (new_k, rep_ops) = self.core.refine_prefix_in_place(self.n, act, observe);
            part.copy_from_slice(&self.core.classes[..self.n]);
            return (true, new_k, chk_ops, rep_ops);
        }

        // Verify minimality of the `k`-state quotient using only the compressed quotient table.
        let (q_k, mut q_ops) =
            self.core
                .refine_prefix_in_place(k, &self.q_act, &self.q_obs[..k]);
        if q_k < k {
            for cell in part.iter_mut() {
                *cell = self.core.classes[*cell];
                q_ops.pair_checks += 1;
            }
            let canon_k = canonicalize_partition(
                part,
                &mut self.core.next_classes[..self.n],
                &mut self.core.remap[..q_k],
            );
            part.copy_from_slice(&self.core.next_classes[..self.n]);
            return (true, canon_k, chk_ops, q_ops);
        }

        let mut total_chk = chk_ops;
        total_chk.readout_evals += q_ops.readout_evals;
        total_chk.transition_evals += q_ops.transition_evals;
        total_chk.pair_checks += q_ops.pair_checks;
        total_chk.signature_passes += q_ops.signature_passes;
        (false, k, total_chk, OpCounts::default())
    }
}

/// Deterministic `N`-state Moore machine builder with controlled depth-`d` aliasing.
///
/// Design:
/// - `num_classes = (n / 8).max(4).min(n)` macro-states split into a slow cycle
///   with context 0/1/2 shifts and 4-way aliased readout (`class % 4`) so naive
///   depth-1 signatures strictly under-separate compared to the true Moore quotient.
/// - Micro-states embed `(class, fiber)` with deterministic affine permutation
///   `(c_idx * 3 + x)` inside each class modulo `num_classes`, ensuring each true
///   quotient class generally hosts multiple microstates (`N / num_classes` fiber).
fn build_aliased_moore(n: usize, seed: u64) -> (Vec<Vec<usize>>, Vec<u64>) {
    let c_len = 3usize;
    let num_classes = (n / 8).max(4).min(n);

    // Deterministic permutation of microstates across macro-classes.
    let mut perm: Vec<usize> = (0..n).collect();
    let mut rng = seed ^ 0x9e37_79b9_7f4a_7c15;
    for i in (1..n).rev() {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        let j = (rng as usize) % (i + 1);
        perm.swap(i, j);
    }

    let mut class_of = vec![0usize; n];
    for (idx, &x) in perm.iter().enumerate() {
        class_of[x] = idx % num_classes;
    }

    // Group microstates by target class for deterministic macro-consistent transitions.
    let mut buckets = vec![Vec::<usize>::new(); num_classes];
    for (x, &q) in class_of.iter().enumerate() {
        buckets[q].push(x);
    }

    let mut observe = vec![0u64; n];
    for x in 0..n {
        // Only macro-class 0 emits readout 1; all other macro-classes emit 0 so
        // depth-1 observation distinguishes at most 3 blocks while the true
        // behavioral quotient has `num_classes` classes.
        observe[x] = if class_of[x] == 0 { 1 } else { 0 };
    }

    let mut act = vec![vec![0usize; n]; c_len];
    for x in 0..n {
        let q = class_of[x];
        // Macro transitions:
        // c=0: cyclic +1 mod num_classes (ensures all `num_classes` are distinct)
        // c=1: preserves {1..K-2}, leaves depth-1 signature identical across {1..K-2}
        // c=2: midpoint jump toward K-1 (`q + (K-q)/2`) without hitting 0 from {1..K-2},
        //      reducing separating word diameter from O(K) to O(log K).
        let next_q0 = (q + 1) % num_classes;
        let next_q1 = if q == 0 {
            1 % num_classes
        } else {
            q
        };
        let next_q2 = if q == 0 {
            1 % num_classes
        } else if q < num_classes - 1 {
            q + (num_classes - q) / 2
        } else {
            1 % num_classes
        };
        let next_qs = [next_q0, next_q1, next_q2];
        for c_idx in 0..c_len {
            let b = &buckets[next_qs[c_idx]];
            let slot = (x + c_idx * 7 + (seed as usize)) % b.len();
            act[c_idx][x] = b[slot];
        }
    }

    (act, observe)
}

/// Family A (`|C| = 8`): K <= 16 bursty depth-aliased Moore family (`log K` diameter).
fn build_aliased_bursty_k16(n: usize, seed: u64) -> (Vec<Vec<usize>>, Vec<u64>) {
    let c_len = 8usize;
    let num_classes = 16usize.min(n).max(2);
    let mut perm: Vec<usize> = (0..n).collect();
    let mut rng = seed ^ 0xA5A5_1357_2468_9ABC;
    for i in (1..n).rev() {
        rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let j = (rng as usize) % (i + 1);
        perm.swap(i, j);
    }

    let mut class_of = vec![0usize; n];
    for (idx, &x) in perm.iter().enumerate() {
        class_of[x] = idx % num_classes;
    }

    let mut buckets = vec![Vec::<usize>::new(); num_classes];
    for (x, &q) in class_of.iter().enumerate() {
        buckets[q].push(x);
    }

    let mut observe = vec![0u64; n];
    for x in 0..n {
        observe[x] = if class_of[x] == 0 { 1 } else { 0 };
    }

    let mut act = vec![vec![0usize; n]; c_len];
    for x in 0..n {
        let q = class_of[x];
        let next_qs = [
            (q + 1) % num_classes,
            if q == 0 { 1 % num_classes } else { q },
            if q == 0 {
                1 % num_classes
            } else if q < num_classes - 1 {
                q + (num_classes - q) / 2
            } else {
                1 % num_classes
            },
            if q == 0 { 0 } else { q.saturating_sub(1).max(1) },
            if q == 0 { 0 } else { (q + 2).min(num_classes - 1) },
            if q == 0 { 2 % num_classes } else { q },
            (q + (num_classes / 2).max(1)) % num_classes,
            if q == 0 { 1 % num_classes } else { q },
        ];
        for (c_idx, &nq) in next_qs.iter().enumerate() {
            let b = &buckets[nq];
            let slot = (x + c_idx * 11 + (seed as usize)) % b.len();
            act[c_idx][x] = b[slot];
        }
    }

    (act, observe)
}

/// Family B (`|C| = 8`): deterministic Theta(N)-depth delay-chain Moore machine (`L = N/2`
/// rungs of 2 equivalent microstates each; shortest distinguishing word for the top pair
/// has length `N/2 - 1`), forcing Radix into `Theta(N)` full scans (`Theta(|C| * N^2)` ops)
/// while Hopcroft processes each peeled rung along bounded predecessors (`O(|C| * N)` ops).
fn build_deep_chain_splitter(n: usize, seed: u64) -> (Vec<Vec<usize>>, Vec<u64>) {
    assert!(n >= 4 && n.is_multiple_of(2), "deep_chain_splitter expects even n >= 4");
    let c_len = 8usize;
    let rungs = n / 2;
    let mut perm: Vec<usize> = (0..n).collect();
    let mut rng = seed ^ 0x517C_C1B7_2722_0A95;
    for i in (1..n).rev() {
        rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let j = (rng as usize) % (i + 1);
        perm.swap(i, j);
    }

    let mut class_of = vec![0usize; n];
    let mut buckets = vec![Vec::<usize>::with_capacity(2); rungs];
    for (idx, &x) in perm.iter().enumerate() {
        let q = idx / 2;
        class_of[x] = q;
        buckets[q].push(x);
    }

    let mut observe = vec![0u64; n];
    for x in 0..n {
        observe[x] = if class_of[x] == 0 { 1 } else { 0 };
    }

    let mut act = vec![vec![0usize; n]; c_len];
    for x in 0..n {
        let q = class_of[x];
        let next_qs = [
            q.saturating_sub(1),
            q,
            if q == 0 { 0 } else { (q + 1).min(rungs - 1) },
            if q == 0 { 0 } else { (q + 2).min(rungs - 1) },
            if q == 0 { 0 } else { (q + 3).min(rungs - 1) },
            if q == 0 { 0 } else { (q + 4).min(rungs - 1) },
            if q == 0 { 0 } else { (q + 5).min(rungs - 1) },
            q,
        ];
        for (c_idx, &nq) in next_qs.iter().enumerate() {
            let b = &buckets[nq];
            let slot = (x + c_idx) % b.len();
            act[c_idx][x] = b[slot];
        }
    }

    (act, observe)
}

#[derive(Debug, Clone)]
struct HopcroftCompareRow {
    family: &'static str,
    n: usize,
    c: usize,
    true_classes: usize,
    radix_ops: u64,
    radix_passes: u64,
    radix_ns: u64,
    radix_allocs: usize,
    hopcroft_ops: u64,
    hopcroft_worklist_pops: u64,
    hopcroft_ns: u64,
    hopcroft_allocs: usize,
    ratio_bps: u64,
    oracle_matched: bool,
}

type MooreFamilyBuilder = fn(usize, u64) -> (Vec<Vec<usize>>, Vec<u64>);

fn run_hopcroft_family_grid(
    family: &'static str,
    sizes: &[usize],
    builder: MooreFamilyBuilder,
    enforce_zero_alloc: bool,
) -> Vec<HopcroftCompareRow> {
    let c_len = 8usize;
    let max_n = sizes.iter().copied().max().unwrap_or(16).max(16);
    let mut radix_ws = RadixWorkspace::new(max_n, c_len);
    let mut hopcroft_ws = HopcroftWorkspace::with_capacity(max_n, c_len, 16);

    let mut rows = Vec::with_capacity(sizes.len());
    for &n in sizes {
        let (act, observe) = builder(n, 42);
        let moore = Moore::new(act.clone(), observe.clone()).expect("valid Moore instance");
        let (kernel_part, kernel_classes, _depth) = kernel_partition_and_count(&moore);

        // Allocate single-size `RadixWorkspace` or run `refine_prefix_in_place` via exact `n`:
        let _ = radix_ws.core.refine_prefix_in_place(n, &act, &observe);
        let _ = hopcroft_ws.refine_in_place(&act, &observe);

        let (((r_classes, r_ops), r_alloc), radix_ns) = {
            let t0 = Instant::now();
            let measured = if enforce_zero_alloc {
                measure_allocs(|| radix_ws.core.refine_prefix_in_place(n, &act, &observe))
            } else {
                (
                    radix_ws.core.refine_prefix_in_place(n, &act, &observe),
                    AllocStats::default(),
                )
            };
            (measured, t0.elapsed().as_nanos() as u64)
        };

        let (((h_classes, h_ops), h_alloc), hopcroft_ns) = {
            let t0 = Instant::now();
            let measured = if enforce_zero_alloc {
                measure_allocs(|| hopcroft_ws.refine_in_place(&act, &observe))
            } else {
                (
                    hopcroft_ws.refine_in_place(&act, &observe),
                    AllocStats::default(),
                )
            };
            (measured, t0.elapsed().as_nanos() as u64)
        };

        let oracle_matched = r_classes == kernel_classes
            && h_classes == kernel_classes
            && partitions_equivalent(&radix_ws.core.classes[..n], &kernel_part)
            && partitions_equivalent(hopcroft_ws.classes(), &kernel_part);

        let radix_total = r_ops.readout_evals + r_ops.transition_evals + r_ops.pair_checks;
        let hopcroft_total = h_ops.readout_evals + h_ops.transition_evals + h_ops.pair_checks;
        let ratio_bps = (hopcroft_total * 10_000)
            .checked_div(radix_total)
            .unwrap_or(10_000);

        rows.push(HopcroftCompareRow {
            family,
            n,
            c: c_len,
            true_classes: kernel_classes,
            radix_ops: radix_total,
            radix_passes: r_ops.signature_passes,
            radix_ns,
            radix_allocs: r_alloc.alloc_calls,
            hopcroft_ops: hopcroft_total,
            hopcroft_worklist_pops: h_ops.signature_passes,
            hopcroft_ns,
            hopcroft_allocs: h_alloc.alloc_calls,
            ratio_bps,
            oracle_matched,
        });
    }
    rows
}

/// Sparse modular `|C| = 8` Moore family (`16` states per module, parity-paired across modules
/// so initial behavioral quotient has `8` classes across `n` states and backward cones stay
/// localized within `O(1)` modules even as `n` grows).
fn build_sparse_modular_moore(n: usize) -> (Vec<Vec<usize>>, Vec<u64>) {
    assert!(n >= 16 && (n & 15) == 0, "sparse modular Moore requires 16 | n, got {n}");
    let c_len = 8usize;
    let num_modules = n / 16;
    let mut act = vec![vec![0usize; n]; c_len];
    let mut observe = vec![0u64; n];

    for m in 0..num_modules {
        let base = m * 16;
        let parity = (m % 2) as u64;
        let mate_even = (m + 2) % num_modules;
        for slot in 0..16 {
            let x = base + slot;
            let role = slot / 4;
            observe[x] = (role as u64) * 2 + parity;
            let next_role = (role + 1).min(3);
            for (c_idx, act_row) in act.iter_mut().enumerate() {
                if role == 0 && c_idx == 7 {
                    act_row[x] = mate_even * 16 + 4 + ((slot + m) % 4);
                } else {
                    act_row[x] = base + next_role * 4 + ((slot + c_idx) % 4);
                }
            }
        }
    }

    (act, observe)
}

#[derive(Debug, Clone)]
struct DynamicTransitionRow {
    n: usize,
    c: usize,
    updates: usize,
    init_classes: usize,
    final_classes: usize,
    tier0_count: usize,
    tier1_count: usize,
    tier2_count: usize,
    dyn_ops_total: u64,
    scratch_hopcroft_ops_total: u64,
    dyn_ns_total: u64,
    scratch_hopcroft_ns_total: u64,
    ratio_bps: u64,
    dyn_max_allocs: usize,
    all_oracle_matched: bool,
}

fn run_dynamic_transition_grid(
    sizes: &[usize],
    updates: usize,
    enforce_zero_alloc: bool,
) -> Vec<DynamicTransitionRow> {
    let c_len = 8usize;
    let max_n = sizes.iter().copied().max().unwrap_or(64).max(64);
    let mut dyn_ws = DynamicHopcroftWorkspace::with_capacity(max_n, c_len);
    let mut hop_ws = HopcroftWorkspace::with_capacity(max_n, c_len, max_n);

    let mut rows = Vec::with_capacity(sizes.len());
    for &n in sizes {
        let (mut act, observe) = build_sparse_modular_moore(n);
        let num_modules = n / 16;

        // Warm workspaces prior to measured update loop.
        let (init_classes, _) = dyn_ws.init_from_moore(&act, &observe);
        let _ = hop_ws.refine_prefix_in_place(n, c_len, &act, &observe);

        let mut dyn_ops_total = 0u64;
        let mut scratch_hop_ops_total = 0u64;
        let mut dyn_ns_total = 0u64;
        let mut scratch_hop_ns_total = 0u64;
        let mut tier0_count = 0usize;
        let mut tier1_count = 0usize;
        let mut tier2_count = 0usize;
        let mut dyn_max_allocs = 0usize;
        let mut all_oracle_matched = true;
        let mut final_classes = init_classes;

        for step in 0..updates {
            let m = (step * 5) % num_modules;
            let base = m * 16;
            let (u, ctx0, new_tgt) = match step % 8 {
                0..=3 => {
                    // Attempt within-class update in `role 0` or `role 1` (`old_tgt_cls == new_tgt_cls`).
                    let role = step % 2;
                    let u = base + role * 4 + ((step / 8) % 4);
                    let ctx0 = step % 4;
                    let old_tgt = act[ctx0][u];
                    let old_cls = dyn_ws.class_of[old_tgt];
                    let candidate_base = ((m + 2) % num_modules) * 16 + (role + 1) * 4;
                    let mut chosen = old_tgt;
                    for offset in 0..4 {
                        let cand = candidate_base + offset;
                        if cand != old_tgt && dyn_ws.class_of[cand] == old_cls {
                            chosen = cand;
                            break;
                        }
                    }
                    if chosen == old_tgt {
                        for offset in 0..4 {
                            let cand = base + (role + 1) * 4 + offset;
                            if cand != old_tgt && dyn_ws.class_of[cand] == old_cls {
                                chosen = cand;
                                break;
                            }
                        }
                    }
                    (u, ctx0, chosen)
                }
                4..=6 => {
                    // Acyclic backward-cone cross-class update on `role 1` (`role 0 -> role 1 -> sink role 3`).
                    let u = base + 4 + (step % 4);
                    let ctx0 = step % 7;
                    let new_tgt = (m ^ 1) * 16 + 12 + (step % 4);
                    (u, ctx0, new_tgt)
                }
                _ => {
                    // Cyclic local component inside `role 3`, redirecting into `role 2` of paired module `m ^ 1`.
                    let u = base + 12 + (step % 4);
                    let ctx0 = 0usize;
                    let new_tgt = (m ^ 1) * 16 + 8 + ((step + 1) % 4);
                    (u, ctx0, new_tgt)
                }
            };

            act[ctx0][u] = new_tgt;

            let ((tier, dyn_classes, dyn_ops), dyn_alloc, dyn_ns) = {
                let t0 = Instant::now();
                let measured = if enforce_zero_alloc {
                    measure_allocs(|| dyn_ws.update_transition(u, ctx0, new_tgt))
                } else {
                    (
                        dyn_ws.update_transition(u, ctx0, new_tgt),
                        AllocStats::default(),
                    )
                };
                let ns = t0.elapsed().as_nanos() as u64;
                (measured.0, measured.1, ns)
            };
            dyn_ns_total += dyn_ns;
            dyn_max_allocs = dyn_max_allocs.max(dyn_alloc.alloc_calls);
            dyn_ops_total += dyn_ops.readout_evals + dyn_ops.transition_evals + dyn_ops.pair_checks;
            final_classes = dyn_classes;

            match tier {
                DynamicUpdateTier::WithinClassO1 => tier0_count += 1,
                DynamicUpdateTier::AcyclicConeSig => tier1_count += 1,
                DynamicUpdateTier::ReducedSuperNodeHopcroft
                | DynamicUpdateTier::DirectFullHopcroft => tier2_count += 1,
            }

            let ((hop_classes, hop_ops), hop_ns) = {
                let t0 = Instant::now();
                let res = hop_ws.refine_prefix_in_place(n, c_len, &act, &observe);
                (res, t0.elapsed().as_nanos() as u64)
            };
            scratch_hop_ns_total += hop_ns;
            scratch_hop_ops_total +=
                hop_ops.readout_evals + hop_ops.transition_evals + hop_ops.pair_checks;

            let moore = Moore::new(act.clone(), observe.clone()).expect("valid dynamic Moore");
            let (kernel_part, kernel_classes, _depth) = kernel_partition_and_count(&moore);
            if dyn_classes != kernel_classes
                || hop_classes != kernel_classes
                || !partitions_equivalent(dyn_ws.classes(), &kernel_part)
            {
                all_oracle_matched = false;
            }
        }

        let ratio_bps = (dyn_ops_total * 10_000)
            .checked_div(scratch_hop_ops_total)
            .unwrap_or(10_000);

        rows.push(DynamicTransitionRow {
            n,
            c: c_len,
            updates,
            init_classes,
            final_classes,
            tier0_count,
            tier1_count,
            tier2_count,
            dyn_ops_total,
            scratch_hopcroft_ops_total: scratch_hop_ops_total,
            dyn_ns_total,
            scratch_hopcroft_ns_total: scratch_hop_ns_total,
            ratio_bps,
            dyn_max_allocs,
            all_oracle_matched,
        });
    }

    rows
}

fn dynamic_rows_to_json(rows: &[DynamicTransitionRow]) -> Vec<Value> {
    rows.iter()
        .map(|r| {
            json!({
                "n": r.n,
                "c": r.c,
                "updates": r.updates,
                "init_classes": r.init_classes,
                "final_classes": r.final_classes,
                "tier0_count": r.tier0_count,
                "tier1_count": r.tier1_count,
                "tier2_count": r.tier2_count,
                "dyn_ops_total": r.dyn_ops_total,
                "scratch_hopcroft_ops_total": r.scratch_hopcroft_ops_total,
                "dyn_ns_total": r.dyn_ns_total,
                "scratch_hopcroft_ns_total": r.scratch_hopcroft_ns_total,
                "ratio_bps": r.ratio_bps,
                "dyn_max_allocs": r.dyn_max_allocs,
                "all_oracle_matched": r.all_oracle_matched,
            })
        })
        .collect()
}


fn pick_within_class_edit(
    act: &[Vec<usize>],
    dyn_ws: &DynamicHopcroftWorkspace,
    num_modules: usize,
    m: usize,
    role: usize,
    u: usize,
    ctx0: usize,
) -> (usize, usize, usize) {
    let base = m * 16;
    let old_tgt = act[ctx0][u];
    let old_cls = dyn_ws.class_of[old_tgt];
    let candidate_base = ((m + 2) % num_modules) * 16 + (role + 1) * 4;
    for offset in 0..4 {
        let cand = candidate_base + offset;
        if cand != old_tgt && dyn_ws.class_of[cand] == old_cls {
            return (u, ctx0, cand);
        }
    }
    for offset in 0..4 {
        let cand = base + (role + 1) * 4 + offset;
        if cand != old_tgt && dyn_ws.class_of[cand] == old_cls {
            return (u, ctx0, cand);
        }
    }
    (u, ctx0, old_tgt)
}

#[derive(Debug, Clone)]
struct BatchedDynamicRow {
    n: usize,
    c: usize,
    batches: usize,
    batch_size: usize,
    total_edits: usize,
    init_classes: usize,
    final_classes: usize,
    tier0_count: usize,
    tier1_count: usize,
    tier2_count: usize,
    tier3_direct_count: usize,
    dyn_ops_total: u64,
    scratch_hopcroft_ops_total: u64,
    dyn_ns_total: u64,
    scratch_hopcroft_ns_total: u64,
    ratio_bps: u64,
    dyn_max_allocs: usize,
    all_oracle_matched: bool,
}

fn run_batched_dynamic_grid(
    sizes: &[usize],
    batches: usize,
    batch_size: usize,
    enforce_zero_alloc: bool,
) -> Vec<BatchedDynamicRow> {
    assert!(
        (1..=4).contains(&batch_size),
        "run_batched_dynamic_grid supports batch_size in 1..=4, got {batch_size}"
    );
    let c_len = 8usize;
    let max_n = sizes.iter().copied().max().unwrap_or(256).max(256);
    let mut dyn_ws = DynamicHopcroftWorkspace::with_capacity(max_n, c_len);
    let mut hop_ws = HopcroftWorkspace::with_capacity(max_n, c_len, max_n);

    let mut rows = Vec::with_capacity(sizes.len());
    for &n in sizes {
        let (mut act, observe) = build_sparse_modular_moore(n);
        let num_modules = n / 16;

        let (init_classes, _) = dyn_ws.init_from_moore(&act, &observe);
        let _ = hop_ws.refine_prefix_in_place(n, c_len, &act, &observe);

        let mut dyn_ops_total = 0u64;
        let mut scratch_hop_ops_total = 0u64;
        let mut dyn_ns_total = 0u64;
        let mut scratch_hop_ns_total = 0u64;
        let mut tier0_count = 0usize;
        let mut tier1_count = 0usize;
        let mut tier2_count = 0usize;
        let mut tier3_direct_count = 0usize;
        let mut dyn_max_allocs = 0usize;
        let mut all_oracle_matched = true;
        let mut final_classes = init_classes;
        let mut batch = [(0usize, 0usize, 0usize); 4];

        for b_idx in 0..batches {
            match b_idx % 4 {
                0 | 1 => {
                    for (j, slot) in batch.iter_mut().take(batch_size).enumerate() {
                        let m = (b_idx * 7 + j * 3) % num_modules;
                        let base = m * 16;
                        let role = (b_idx + j) % 2;
                        let u = base + role * 4 + ((b_idx / 4 + j) % 4);
                        let ctx0 = (b_idx + j) % 4;
                        *slot = pick_within_class_edit(&act, &dyn_ws, num_modules, m, role, u, ctx0);
                    }
                }
                2 => {
                    for (j, slot) in batch.iter_mut().take(batch_size.min(3)).enumerate() {
                        let m = (b_idx * 7 + j * 3) % num_modules;
                        let base = m * 16;
                        let u = base + 4 + ((b_idx + j) % 4);
                        let ctx0 = (b_idx + j) % 7;
                        let new_tgt = (m ^ 1) * 16 + 12 + ((b_idx + j) % 4);
                        *slot = (u, ctx0, new_tgt);
                    }
                    if batch_size == 4 {
                        let m = (b_idx * 7 + 9) % num_modules;
                        let base = m * 16;
                        let u = base + (b_idx % 4);
                        let ctx0 = b_idx % 4;
                        batch[3] = pick_within_class_edit(&act, &dyn_ws, num_modules, m, 0, u, ctx0);
                    }
                }
                _ => {
                    for (j, slot) in batch.iter_mut().take(batch_size.min(2)).enumerate() {
                        let m = (b_idx * 7 + j * 3) % num_modules;
                        let base = m * 16;
                        let u = base + 12 + ((b_idx + j) % 4);
                        let ctx0 = j % 2;
                        let new_tgt = (m ^ 1) * 16 + 8 + ((b_idx + j + 1) % 4);
                        *slot = (u, ctx0, new_tgt);
                    }
                    if batch_size >= 3 {
                        let m = (b_idx * 7 + 6) % num_modules;
                        let base = m * 16;
                        let u = base + 4 + (b_idx % 4);
                        let ctx0 = b_idx % 7;
                        let new_tgt = (m ^ 1) * 16 + 12 + (b_idx % 4);
                        batch[2] = (u, ctx0, new_tgt);
                    }
                    if batch_size == 4 {
                        let m = (b_idx * 7 + 9) % num_modules;
                        let base = m * 16;
                        let u = base + (b_idx % 4);
                        let ctx0 = b_idx % 4;
                        batch[3] = pick_within_class_edit(&act, &dyn_ws, num_modules, m, 0, u, ctx0);
                    }
                }
            }

            let slice = &batch[..batch_size];
            for &(u, ctx0, new_tgt) in slice {
                act[ctx0][u] = new_tgt;
            }

            let ((tier, dyn_classes, dyn_ops), dyn_alloc, dyn_ns) = {
                let t0 = Instant::now();
                let measured = if enforce_zero_alloc {
                    measure_allocs(|| dyn_ws.update_transitions_batch_adaptive(slice))
                } else {
                    (
                        dyn_ws.update_transitions_batch_adaptive(slice),
                        AllocStats::default(),
                    )
                };
                let ns = t0.elapsed().as_nanos() as u64;
                (measured.0, measured.1, ns)
            };
            dyn_ns_total += dyn_ns;
            dyn_max_allocs = dyn_max_allocs.max(dyn_alloc.alloc_calls);
            dyn_ops_total += dyn_ops.readout_evals + dyn_ops.transition_evals + dyn_ops.pair_checks;
            final_classes = dyn_classes;

            match tier {
                DynamicUpdateTier::WithinClassO1 => tier0_count += 1,
                DynamicUpdateTier::AcyclicConeSig => tier1_count += 1,
                DynamicUpdateTier::ReducedSuperNodeHopcroft => tier2_count += 1,
                DynamicUpdateTier::DirectFullHopcroft => tier3_direct_count += 1,
            }

            let ((hop_classes, hop_ops), hop_ns) = {
                let t0 = Instant::now();
                let res = hop_ws.refine_prefix_in_place(n, c_len, &act, &observe);
                (res, t0.elapsed().as_nanos() as u64)
            };
            scratch_hop_ns_total += hop_ns;
            scratch_hop_ops_total +=
                hop_ops.readout_evals + hop_ops.transition_evals + hop_ops.pair_checks;

            let moore = Moore::new(act.clone(), observe.clone()).expect("valid batched Moore");
            let (kernel_part, kernel_classes, _depth) = kernel_partition_and_count(&moore);
            if dyn_classes != kernel_classes
                || hop_classes != kernel_classes
                || !partitions_equivalent(dyn_ws.classes(), &kernel_part)
            {
                all_oracle_matched = false;
            }
        }

        let ratio_bps = (dyn_ops_total * 10_000)
            .checked_div(scratch_hop_ops_total)
            .unwrap_or(10_000);

        rows.push(BatchedDynamicRow {
            n,
            c: c_len,
            batches,
            batch_size,
            total_edits: batches * batch_size,
            init_classes,
            final_classes,
            tier0_count,
            tier1_count,
            tier2_count,
            tier3_direct_count,
            dyn_ops_total,
            scratch_hopcroft_ops_total: scratch_hop_ops_total,
            dyn_ns_total,
            scratch_hopcroft_ns_total: scratch_hop_ns_total,
            ratio_bps,
            dyn_max_allocs,
            all_oracle_matched,
        });
    }

    rows
}

fn batched_dynamic_rows_to_json(rows: &[BatchedDynamicRow]) -> Vec<Value> {
    rows.iter()
        .map(|r| {
            json!({
                "n": r.n,
                "c": r.c,
                "batches": r.batches,
                "batch_size": r.batch_size,
                "total_edits": r.total_edits,
                "init_classes": r.init_classes,
                "final_classes": r.final_classes,
                "tier0_count": r.tier0_count,
                "tier1_count": r.tier1_count,
                "tier2_count": r.tier2_count,
                "tier3_direct_count": r.tier3_direct_count,
                "dyn_ops_total": r.dyn_ops_total,
                "scratch_hopcroft_ops_total": r.scratch_hopcroft_ops_total,
                "dyn_ns_total": r.dyn_ns_total,
                "scratch_hopcroft_ns_total": r.scratch_hopcroft_ns_total,
                "ratio_bps": r.ratio_bps,
                "dyn_max_allocs": r.dyn_max_allocs,
                "all_oracle_matched": r.all_oracle_matched,
            })
        })
        .collect()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CfgProcKind {
    Diamond,
    BranchTree,
    CallMesh,
    LocalLoop,
}

#[derive(Clone, Copy, Debug)]
struct CfgProc {
    base: usize,
    len: usize,
    kind: CfgProcKind,
}

#[derive(Clone, Copy, Debug)]
struct CfgProcRangeSpec {
    global_start: usize,
    len: usize,
    proc_seq_start: usize,
    allow_loops: bool,
    sink_clones_at_start: bool,
}

fn fill_cfg_proc_range(
    act: &mut [Vec<usize>],
    obs: &mut [u64],
    procs: &mut Vec<CfgProc>,
    spec: CfgProcRangeSpec,
) {
    let CfgProcRangeSpec {
        global_start,
        len,
        proc_seq_start,
        allow_loops,
        sink_clones_at_start,
    } = spec;
    let mut proc_seq = proc_seq_start;
    let mut off = 0usize;
    if sink_clones_at_start && len >= 2 {
        for s in 0..2usize {
            let u = global_start + s;
            obs[u] = 10_000 + s as u64;
            for act_row in act.iter_mut() {
                act_row[u] = s;
            }
        }
        off = 2;
    }

    while off < len {
        let rem = len - off;
        let slot_kind = if allow_loops && rem >= 8 && proc_seq.is_multiple_of(4) && rem != 10 {
            CfgProcKind::LocalLoop
        } else if rem >= 16 {
            CfgProcKind::CallMesh
        } else if rem >= 12 {
            CfgProcKind::BranchTree
        } else {
            CfgProcKind::Diamond
        };
        let blk_len = match slot_kind {
            CfgProcKind::CallMesh => {
                if rem == 16 || rem >= 24 {
                    16
                } else {
                    rem.min(12)
                }
            }
            CfgProcKind::BranchTree => {
                if rem == 12 || rem >= 20 {
                    12
                } else {
                    rem.min(8)
                }
            }
            CfgProcKind::LocalLoop => {
                if rem == 8 || rem >= 16 {
                    8
                } else {
                    rem
                }
            }
            CfgProcKind::Diamond => {
                if rem >= 16 {
                    8
                } else {
                    rem
                }
            }
        };
        let base = global_start + off;
        let flavor = proc_seq % 4;
        procs.push(CfgProc {
            base,
            len: blk_len,
            kind: slot_kind,
        });

        for local in 0..blk_len {
            let u = base + local;
            match slot_kind {
                CfgProcKind::LocalLoop if blk_len >= 8 => {
                    if local < 2 {
                        // Isomorphic exit stubs within this procedure flavor.
                        obs[u] = 40 + flavor as u64;
                        for (c_idx, row) in act.iter_mut().enumerate() {
                            row[u] = (flavor + c_idx) % 8;
                        }
                    } else if local < 4 {
                        // Dispatchers targeting the 4-state local natural loop `base+4..base+8`.
                        obs[u] = 50 + flavor as u64;
                        for (c_idx, row) in act.iter_mut().enumerate() {
                            row[u] = if c_idx < 4 {
                                base + 4 + (c_idx % 4)
                            } else {
                                base + (c_idx % 2)
                            };
                        }
                    } else if local < 8 {
                        // 4-state local natural loop (`local - 4` in `0..4`).
                        let idx = local - 4;
                        obs[u] = 60 + (flavor * 4 + idx) as u64;
                        for (c_idx, row) in act.iter_mut().enumerate() {
                            row[u] = match c_idx {
                                0 | 1 => base + 4 + ((idx + 1) % 4),
                                2 => base + 4 + ((idx + 2) % 4),
                                3 => base + 4 + ((idx + 3) % 4),
                                _ => (flavor + c_idx + idx) % 8,
                            };
                        }
                    } else {
                        // Acyclic helper tail slots (`>= 8`) exiting cleanly into `0..4` or sinks.
                        obs[u] = 70 + (flavor * 4 + (local % 4)) as u64;
                        for (c_idx, row) in act.iter_mut().enumerate() {
                            row[u] = if c_idx < 4 {
                                base + (c_idx % 2)
                            } else {
                                (flavor + c_idx) % 8
                            };
                        }
                    }
                }
                _ => {
                    if local < 2 {
                        // Twin paired exit stubs: identical observation & successor signature ->
                        // permanent within-class equivalence class targets for jump-threading.
                        obs[u] = 100 + flavor as u64;
                        for (c_idx, row) in act.iter_mut().enumerate() {
                            row[u] = (flavor + c_idx) % 8;
                        }
                    } else if local < 4 && blk_len >= 4 {
                        // Entry dispatchers targeting the twin stubs (`base` vs `base + 1`).
                        obs[u] = 120 + flavor as u64;
                        for (c_idx, row) in act.iter_mut().enumerate() {
                            row[u] = if c_idx < 4 {
                                base + (c_idx % 2)
                            } else {
                                (flavor + c_idx) % 8
                            };
                        }
                    } else {
                        // Strictly backward/sink-bound DAG basic blocks (`u` -> `< u` or `0..8`).
                        let role = (local - 2) % 6;
                        obs[u] = 140 + (flavor * 6 + role) as u64;
                        for (c_idx, row) in act.iter_mut().enumerate() {
                            row[u] = if c_idx < 4 && local >= 4 {
                                base + (c_idx % 4)
                            } else if c_idx == 4 && global_start >= 16 && local == 4 {
                                // Cross-procedure call to an earlier runtime sink/leaf helper (`0..8`)
                                // keeping total backward cone depth strictly bounded.
                                (flavor + proc_seq + c_idx) % 8
                            } else {
                                (flavor + role + c_idx) % 8
                            };
                        }
                    }
                }
            }
        }

        off += blk_len;
        proc_seq += 1;
    }
}

#[derive(Debug, Clone)]
struct CfgHeterogeneousRow {
    n_init: usize,
    n_final: usize,
    c: usize,
    steps: usize,
    added_states: usize,
    edits_per_step: usize,
    total_edge_edits: usize,
    init_classes: usize,
    final_classes: usize,
    tier0_count: usize,
    tier1_count: usize,
    tier2_count: usize,
    tier3_direct_count: usize,
    dyn_ops_total: u64,
    scratch_hopcroft_ops_total: u64,
    dyn_ns_total: u64,
    scratch_hopcroft_ns_total: u64,
    ratio_bps: u64,
    dyn_max_allocs: usize,
    all_oracle_matched: bool,
}

fn run_cfg_heterogeneous_grid(
    final_sizes: &[usize],
    steps: usize,
    enforce_zero_alloc: bool,
) -> Vec<CfgHeterogeneousRow> {
    let c_len = 8usize;
    let edits_per_step = 4usize;
    let growth_steps = (steps / 2).max(1);
    let max_n = final_sizes.iter().copied().max().unwrap_or(256).max(256);
    let max_delta = (max_n / (4 * growth_steps)).max(8);

    let mut dyn_ws = DynamicHopcroftWorkspace::with_capacity(max_n, c_len);
    let mut hop_ws = HopcroftWorkspace::with_capacity(max_n, c_len, max_n);
    let mut act = vec![vec![0usize; max_n]; c_len];
    let mut observe = vec![0u64; max_n];
    let mut ext_act = vec![vec![0usize; max_delta]; c_len];
    let mut ext_obs = vec![0u64; max_delta];
    let empty_act = vec![Vec::<usize>::new(); c_len];
    let mut procs = Vec::with_capacity(max_n / 6);
    let mut batch = [(0usize, 0usize, 0usize); 4];

    let mut rows = Vec::with_capacity(final_sizes.len());
    for &n_final in final_sizes {
        let delta_chunk = (n_final / (4 * growth_steps)).max(4);
        let added_total = delta_chunk * growth_steps;
        let n_init = n_final - added_total;
        assert!(n_init >= 32, "n_init={n_init} too small for heterogeneous CFG");
        for row in &mut ext_act {
            row.resize(delta_chunk, 0);
        }

        procs.clear();
        for s in 0..8usize {
            observe[s] = 10_000 + s as u64;
            for row in &mut act {
                row[s] = s;
            }
        }
        fill_cfg_proc_range(
            &mut act,
            &mut observe,
            &mut procs,
            CfgProcRangeSpec {
                global_start: 8,
                len: n_init - 8,
                proc_seq_start: 0,
                allow_loops: true,
                sink_clones_at_start: false,
            },
        );

        let init_act_slice: Vec<Vec<usize>> = act.iter().map(|r| r[..n_init].to_vec()).collect();
        let (init_classes, _) = dyn_ws.init_from_moore(&init_act_slice, &observe[..n_init]);
        let _ = hop_ws.refine_prefix_in_place(n_init, c_len, &act, &observe);
        let init_moore =
            Moore::new(init_act_slice, observe[..n_init].to_vec()).expect("valid initial CFG Moore");
        let (init_k_part, init_k_cnt, _) = kernel_partition_and_count(&init_moore);
        let mut all_oracle_matched =
            init_classes == init_k_cnt && partitions_equivalent(dyn_ws.classes(), &init_k_part);

        let mut cur_n = n_init;
        let mut proc_seq = procs.len();
        let mut dyn_ops_total = 0u64;
        let mut scratch_hop_ops_total = 0u64;
        let mut dyn_ns_total = 0u64;
        let mut scratch_hop_ns_total = 0u64;
        let mut tier0_count = 0usize;
        let mut tier1_count = 0usize;
        let mut tier2_count = 0usize;
        let mut tier3_direct_count = 0usize;
        let mut dyn_max_allocs = 0usize;
        let mut final_classes = init_classes;

        let dag_procs: Vec<usize> = procs
            .iter()
            .enumerate()
            .filter_map(|(idx, p)| {
                if p.kind != CfgProcKind::LocalLoop && p.len >= 6 {
                    Some(idx)
                } else {
                    None
                }
            })
            .collect();
        let loop_procs: Vec<usize> = procs
            .iter()
            .enumerate()
            .filter_map(|(idx, p)| {
                if p.kind == CfgProcKind::LocalLoop && p.len >= 8 {
                    Some(idx)
                } else {
                    None
                }
            })
            .collect();
        assert!(
            !dag_procs.is_empty() && !loop_procs.is_empty(),
            "CFG fixture requires both acyclic and local-loop procedures"
        );

        for step in 0..steps {
            let is_growth = step % 2 == 0;
            if is_growth {
                // Fill pre-allocated global slices at `cur_n .. cur_n + delta_chunk`, then mirror
                // relative indices into `ext_act` / `ext_obs` with zero heap allocation.
                fill_cfg_proc_range(
                    &mut act,
                    &mut observe,
                    &mut procs,
                    CfgProcRangeSpec {
                        global_start: cur_n,
                        len: delta_chunk,
                        proc_seq_start: proc_seq,
                        allow_loops: false,
                        sink_clones_at_start: true,
                    },
                );
                proc_seq += delta_chunk / 8 + 1;
                ext_obs[..delta_chunk].copy_from_slice(&observe[cur_n..cur_n + delta_chunk]);
                for c_idx in 0..c_len {
                    ext_act[c_idx][..delta_chunk]
                        .copy_from_slice(&act[c_idx][cur_n..cur_n + delta_chunk]);
                }
                cur_n += delta_chunk;

                // Acyclic exit rewiring across 4 distinct DAG procedures (cross-class sinks).
                for (j, slot) in batch.iter_mut().enumerate() {
                    let p = procs[dag_procs[(step * 3 + j) % dag_procs.len()]];
                    let u = p.base + 4 + ((step / 2 + j) % (p.len - 4)).min(1);
                    let ctx0 = 5 + (j % 3);
                    let old_tgt = act[ctx0][u];
                    let new_tgt = (old_tgt + 1 + j) % 8;
                    *slot = (u, ctx0, new_tgt);
                }
            } else if step % 4 == 1 {
                // Within-class local jump-threading across 4 twin-stub dispatchers (`Tier 0`).
                for (j, slot) in batch.iter_mut().enumerate() {
                    let p = procs[dag_procs[(step * 5 + j) % dag_procs.len()]];
                    let u = p.base + 2 + ((step / 4 + j) % 2);
                    let ctx0 = (step + j) % 4;
                    let alt = if act[ctx0][u] == p.base {
                        p.base + 1
                    } else {
                        p.base
                    };
                    *slot = (u, ctx0, alt);
                }
            } else {
                // Cyclic local natural-loop edge re-targeting inside bounded `LocalLoop` modules (`Tier 2`).
                for (j, slot) in batch.iter_mut().enumerate() {
                    let p = procs[loop_procs[(step * 3 + j) % loop_procs.len()]];
                    let u = p.base + 4 + ((step + j) % 4);
                    let ctx0 = j % 4;
                    let old_tgt = act[ctx0][u];
                    let cand_a = p.base + 4 + ((u - p.base + 2) % 4);
                    let cand_b = p.base + 4 + ((u - p.base + 3) % 4);
                    let new_tgt = if old_tgt == cand_a { cand_b } else { cand_a };
                    *slot = (u, ctx0, new_tgt);
                }
            }

            for &(u, ctx0, new_tgt) in &batch[..edits_per_step] {
                act[ctx0][u] = new_tgt;
            }

            let ((tier, dyn_classes, dyn_ops), dyn_alloc, dyn_ns) = {
                let obs_slice: &[u64] = if is_growth {
                    &ext_obs[..delta_chunk]
                } else {
                    &[]
                };
                let t0 = Instant::now();
                let measured = if enforce_zero_alloc {
                    if is_growth {
                        measure_allocs(|| {
                            dyn_ws.extend_and_update_batch_adaptive(
                                &ext_act,
                                obs_slice,
                                &batch[..edits_per_step],
                            )
                        })
                    } else {
                        measure_allocs(|| {
                            dyn_ws.extend_and_update_batch_adaptive(
                                &empty_act,
                                &[],
                                &batch[..edits_per_step],
                            )
                        })
                    }
                } else if is_growth {
                    (
                        dyn_ws.extend_and_update_batch_adaptive(
                            &ext_act,
                            obs_slice,
                            &batch[..edits_per_step],
                        ),
                        AllocStats::default(),
                    )
                } else {
                    (
                        dyn_ws.extend_and_update_batch_adaptive(
                            &empty_act,
                            &[],
                            &batch[..edits_per_step],
                        ),
                        AllocStats::default(),
                    )
                };
                let ns = t0.elapsed().as_nanos() as u64;
                (measured.0, measured.1, ns)
            };

            dyn_ns_total += dyn_ns;
            dyn_max_allocs = dyn_max_allocs.max(dyn_alloc.alloc_calls);
            dyn_ops_total += dyn_ops.readout_evals + dyn_ops.transition_evals + dyn_ops.pair_checks;
            final_classes = dyn_classes;

            match tier {
                DynamicUpdateTier::WithinClassO1 => tier0_count += 1,
                DynamicUpdateTier::AcyclicConeSig => tier1_count += 1,
                DynamicUpdateTier::ReducedSuperNodeHopcroft => tier2_count += 1,
                DynamicUpdateTier::DirectFullHopcroft => tier3_direct_count += 1,
            }

            let ((hop_classes, hop_ops), hop_ns) = {
                let t0 = Instant::now();
                let res = hop_ws.refine_prefix_in_place(cur_n, c_len, &act, &observe);
                (res, t0.elapsed().as_nanos() as u64)
            };
            scratch_hop_ns_total += hop_ns;
            scratch_hop_ops_total +=
                hop_ops.readout_evals + hop_ops.transition_evals + hop_ops.pair_checks;

            if dyn_classes != hop_classes
                || !partitions_equivalent(dyn_ws.classes(), &hop_ws.classes()[..cur_n])
            {
                all_oracle_matched = false;
            }

            let check_moore = cur_n <= 2048 || step + 1 == steps / 2 || step + 1 == steps;
            if check_moore {
                let step_act: Vec<Vec<usize>> = act.iter().map(|r| r[..cur_n].to_vec()).collect();
                let step_moore =
                    Moore::new(step_act, observe[..cur_n].to_vec()).expect("valid CFG step Moore");
                let (k_part, k_cnt, _) = kernel_partition_and_count(&step_moore);
                if dyn_classes != k_cnt
                    || hop_classes != k_cnt
                    || !partitions_equivalent(dyn_ws.classes(), &k_part)
                {
                    all_oracle_matched = false;
                }
            }
        }
        assert_eq!(cur_n, n_final);

        let ratio_bps = (dyn_ops_total * 10_000)
            .checked_div(scratch_hop_ops_total)
            .unwrap_or(10_000);

        rows.push(CfgHeterogeneousRow {
            n_init,
            n_final,
            c: c_len,
            steps,
            added_states: n_final - n_init,
            edits_per_step,
            total_edge_edits: steps * edits_per_step,
            init_classes,
            final_classes,
            tier0_count,
            tier1_count,
            tier2_count,
            tier3_direct_count,
            dyn_ops_total,
            scratch_hopcroft_ops_total: scratch_hop_ops_total,
            dyn_ns_total,
            scratch_hopcroft_ns_total: scratch_hop_ns_total,
            ratio_bps,
            dyn_max_allocs,
            all_oracle_matched,
        });
    }

    rows
}

fn cfg_heterogeneous_rows_to_json(rows: &[CfgHeterogeneousRow]) -> Vec<Value> {
    rows.iter()
        .map(|r| {
            json!({
                "n_init": r.n_init,
                "n_final": r.n_final,
                "c": r.c,
                "steps": r.steps,
                "added_states": r.added_states,
                "edits_per_step": r.edits_per_step,
                "total_edge_edits": r.total_edge_edits,
                "init_classes": r.init_classes,
                "final_classes": r.final_classes,
                "tier0_count": r.tier0_count,
                "tier1_count": r.tier1_count,
                "tier2_count": r.tier2_count,
                "tier3_direct_count": r.tier3_direct_count,
                "dyn_ops_total": r.dyn_ops_total,
                "scratch_hopcroft_ops_total": r.scratch_hopcroft_ops_total,
                "dyn_ns_total": r.dyn_ns_total,
                "scratch_hopcroft_ns_total": r.scratch_hopcroft_ns_total,
                "ratio_bps": r.ratio_bps,
                "dyn_max_allocs": r.dyn_max_allocs,
                "all_oracle_matched": r.all_oracle_matched,
            })
        })
        .collect()
}

#[derive(Debug, Clone)]
struct CfgLifecycleRow {
    n_init: usize,
    n_peak: usize,
    n_final: usize,
    c: usize,
    steps: usize,
    added_states: usize,
    compacted_states: usize,
    shrink_steps: usize,
    init_classes: usize,
    final_classes: usize,
    tier0_count: usize,
    tier1_count: usize,
    tier2_count: usize,
    tier3_direct_count: usize,
    dyn_ops_total: u64,
    scratch_hopcroft_ops_total: u64,
    dyn_ns_total: u64,
    scratch_hopcroft_ns_total: u64,
    ratio_bps: u64,
    dyn_max_allocs: usize,
    all_oracle_matched: bool,
}

fn run_cfg_lifecycle_grid(
    peak_sizes: &[usize],
    steps: usize,
    enforce_zero_alloc: bool,
) -> Vec<CfgLifecycleRow> {
    let c_len = 8usize;
    let edits_per_step = 4usize;
    let blocks = (steps / 4).max(1);
    let actual_steps = blocks * 4;
    let max_n = peak_sizes.iter().copied().max().unwrap_or(512).max(512);
    let max_delta = (max_n / 32).max(8);

    let mut dyn_ws = DynamicHopcroftWorkspace::with_capacity(max_n, c_len);
    let mut hop_ws = HopcroftWorkspace::with_capacity(max_n, c_len, max_n);
    let mut act = vec![vec![0usize; max_n]; c_len];
    let mut observe = vec![0u64; max_n];
    let mut ext_act = vec![vec![0usize; max_delta]; c_len];
    let mut ext_obs = vec![0u64; max_delta];
    let mut procs = Vec::with_capacity(max_n / 4);
    let mut batch = [(0usize, 0usize, 0usize); 4];

    let mut rows = Vec::with_capacity(peak_sizes.len());
    for &n_peak in peak_sizes {
        let delta_chunk = (n_peak / 32).max(8);
        let net_needed = (blocks + 1) * delta_chunk;
        assert!(n_peak >= net_needed + 32, "n_peak={n_peak} too small for lifecycle");
        let n_init = n_peak - net_needed;
        for row in &mut ext_act {
            row.resize(delta_chunk, 0);
        }

        procs.clear();
        for s in 0..8usize {
            observe[s] = 10_000 + s as u64;
            for row in &mut act {
                row[s] = s;
            }
        }
        fill_cfg_proc_range(
            &mut act,
            &mut observe,
            &mut procs,
            CfgProcRangeSpec {
                global_start: 8,
                len: n_init - 8,
                proc_seq_start: 0,
                allow_loops: true,
                sink_clones_at_start: false,
            },
        );

        let init_act_slice: Vec<Vec<usize>> = act.iter().map(|r| r[..n_init].to_vec()).collect();
        let (init_classes, _) = dyn_ws.init_from_moore(&init_act_slice, &observe[..n_init]);
        let _ = hop_ws.refine_prefix_in_place(n_init, c_len, &act, &observe);
        let init_moore = Moore::new(init_act_slice, observe[..n_init].to_vec())
            .expect("valid initial lifecycle Moore");
        let (init_k_part, init_k_cnt, _) = kernel_partition_and_count(&init_moore);
        let mut all_oracle_matched =
            init_classes == init_k_cnt && partitions_equivalent(dyn_ws.classes(), &init_k_part);

        let dag_procs: Vec<usize> = procs
            .iter()
            .enumerate()
            .filter_map(|(idx, p)| {
                if p.kind != CfgProcKind::LocalLoop && p.len >= 6 {
                    Some(idx)
                } else {
                    None
                }
            })
            .collect();
        let loop_procs: Vec<usize> = procs
            .iter()
            .enumerate()
            .filter_map(|(idx, p)| {
                if p.kind == CfgProcKind::LocalLoop && p.len >= 8 {
                    Some(idx)
                } else {
                    None
                }
            })
            .collect();
        assert!(
            !dag_procs.is_empty() && !loop_procs.is_empty(),
            "lifecycle CFG fixture requires both acyclic and local-loop procedures"
        );

        let mut cur_n = n_init;
        let mut proc_seq = procs.len();
        let mut added_states = 0usize;
        let mut compacted_states = 0usize;
        let mut shrink_steps = 0usize;
        let mut observed_peak = n_init;
        let mut dyn_ops_total = 0u64;
        let mut scratch_hop_ops_total = 0u64;
        let mut dyn_ns_total = 0u64;
        let mut scratch_hop_ns_total = 0u64;
        let mut tier0_count = 0usize;
        let mut tier1_count = 0usize;
        let mut tier2_count = 0usize;
        let mut tier3_direct_count = 0usize;
        let mut dyn_max_allocs = 0usize;
        let mut final_classes = init_classes;
        let mut wired_caller: Option<(usize, usize)> = None;

        for step in 0..actual_steps {
            let block_idx = step / 4;
            let phase = step % 4;
            let ((tier, dyn_classes, dyn_ops), dyn_alloc, dyn_ns) = match phase {
                0 => {
                    // Phase 0: grow closed chunk `+delta_chunk` and wire a live caller edge into it.
                    let prev_n = cur_n;
                    fill_cfg_proc_range(
                        &mut act,
                        &mut observe,
                        &mut procs,
                        CfgProcRangeSpec {
                            global_start: prev_n,
                            len: delta_chunk,
                            proc_seq_start: proc_seq,
                            allow_loops: false,
                            sink_clones_at_start: true,
                        },
                    );
                    proc_seq += delta_chunk / 8 + 1;
                    ext_obs[..delta_chunk].copy_from_slice(&observe[prev_n..prev_n + delta_chunk]);
                    for c_idx in 0..c_len {
                        ext_act[c_idx][..delta_chunk]
                            .copy_from_slice(&act[c_idx][prev_n..prev_n + delta_chunk]);
                    }
                    cur_n += delta_chunk;
                    added_states += delta_chunk;
                    observed_peak = observed_peak.max(cur_n);

                    let p_caller = procs[dag_procs[block_idx % dag_procs.len()]];
                    let caller_u = p_caller.base + 4;
                    batch[0] = (caller_u, 7, prev_n);
                    wired_caller = Some((caller_u, block_idx));
                    for (j, slot) in batch.iter_mut().enumerate().skip(1) {
                        let p = procs[dag_procs[(step * 3 + j) % dag_procs.len()]];
                        let u = p.base + 4 + ((block_idx + j) % (p.len - 4)).min(1);
                        let ctx0 = 5 + (j % 2);
                        let new_tgt = (act[ctx0][u] + 1 + j) % 8;
                        *slot = (u, ctx0, new_tgt);
                    }
                    for &(u, ctx0, new_tgt) in &batch[..edits_per_step] {
                        act[ctx0][u] = new_tgt;
                    }

                    let t0 = Instant::now();
                    let (res, alloc) = if enforce_zero_alloc {
                        measure_allocs(|| {
                            dyn_ws.extend_and_update_batch_adaptive(
                                &ext_act,
                                &ext_obs[..delta_chunk],
                                &batch[..edits_per_step],
                            )
                        })
                    } else {
                        (
                            dyn_ws.extend_and_update_batch_adaptive(
                                &ext_act,
                                &ext_obs[..delta_chunk],
                                &batch[..edits_per_step],
                            ),
                            AllocStats::default(),
                        )
                    };
                    (res, alloc, t0.elapsed().as_nanos() as u64)
                }
                1 => {
                    // Phase 1: alternate within-class jump-threading (Tier 0) and natural-loop edits (Tier 2).
                    if block_idx.is_multiple_of(2) {
                        for (j, slot) in batch.iter_mut().enumerate() {
                            let p = procs[dag_procs[(step * 5 + j) % dag_procs.len()]];
                            let u = p.base + 2 + ((step / 4 + j) % 2);
                            let ctx0 = (step + j) % 4;
                            let alt = if act[ctx0][u] == p.base {
                                p.base + 1
                            } else {
                                p.base
                            };
                            *slot = (u, ctx0, alt);
                        }
                    } else {
                        for (j, slot) in batch.iter_mut().enumerate() {
                            let p = procs[loop_procs[(step * 3 + j) % loop_procs.len()]];
                            let u = p.base + 4 + ((step + j) % 4);
                            let ctx0 = j % 4;
                            let old_tgt = act[ctx0][u];
                            let cand_a = p.base + 4 + ((u - p.base + 2) % 4);
                            let cand_b = p.base + 4 + ((u - p.base + 3) % 4);
                            let new_tgt = if old_tgt == cand_a { cand_b } else { cand_a };
                            *slot = (u, ctx0, new_tgt);
                        }
                    }
                    for &(u, ctx0, new_tgt) in &batch[..edits_per_step] {
                        act[ctx0][u] = new_tgt;
                    }

                    let t0 = Instant::now();
                    let (res, alloc) = if enforce_zero_alloc {
                        measure_allocs(|| {
                            dyn_ws.update_transitions_batch_adaptive(&batch[..edits_per_step])
                        })
                    } else {
                        (
                            dyn_ws.update_transitions_batch_adaptive(&batch[..edits_per_step]),
                            AllocStats::default(),
                        )
                    };
                    (res, alloc, t0.elapsed().as_nanos() as u64)
                }
                2 => {
                    // Phase 2: grow to local peak `+delta_chunk` and disconnect temporary caller back to `0..8`.
                    let prev_n = cur_n;
                    fill_cfg_proc_range(
                        &mut act,
                        &mut observe,
                        &mut procs,
                        CfgProcRangeSpec {
                            global_start: prev_n,
                            len: delta_chunk,
                            proc_seq_start: proc_seq,
                            allow_loops: false,
                            sink_clones_at_start: true,
                        },
                    );
                    proc_seq += delta_chunk / 8 + 1;
                    ext_obs[..delta_chunk].copy_from_slice(&observe[prev_n..prev_n + delta_chunk]);
                    for c_idx in 0..c_len {
                        ext_act[c_idx][..delta_chunk]
                            .copy_from_slice(&act[c_idx][prev_n..prev_n + delta_chunk]);
                    }
                    cur_n += delta_chunk;
                    added_states += delta_chunk;
                    observed_peak = observed_peak.max(cur_n);

                    let (caller_u, b_id) = wired_caller.take().expect("wired caller set in phase 0");
                    batch[0] = (caller_u, 7, (b_id + 1) % 8);
                    for (j, slot) in batch.iter_mut().enumerate().skip(1) {
                        let p = procs[dag_procs[(step * 3 + j) % dag_procs.len()]];
                        let u = p.base + 4 + ((block_idx + j) % (p.len - 4)).min(1);
                        let ctx0 = 5 + (j % 2);
                        let new_tgt = (act[ctx0][u] + 1 + j) % 8;
                        *slot = (u, ctx0, new_tgt);
                    }
                    for &(u, ctx0, new_tgt) in &batch[..edits_per_step] {
                        act[ctx0][u] = new_tgt;
                    }

                    let t0 = Instant::now();
                    let (res, alloc) = if enforce_zero_alloc {
                        measure_allocs(|| {
                            dyn_ws.extend_and_update_batch_adaptive(
                                &ext_act,
                                &ext_obs[..delta_chunk],
                                &batch[..edits_per_step],
                            )
                        })
                    } else {
                        (
                            dyn_ws.extend_and_update_batch_adaptive(
                                &ext_act,
                                &ext_obs[..delta_chunk],
                                &batch[..edits_per_step],
                            ),
                            AllocStats::default(),
                        )
                    };
                    (res, alloc, t0.elapsed().as_nanos() as u64)
                }
                _ => {
                    // Phase 3: compact the closed tail `[cur_n - delta_chunk, cur_n)`.
                    cur_n -= delta_chunk;
                    compacted_states += delta_chunk;
                    shrink_steps += 1;
                    while procs.last().is_some_and(|p| p.base >= cur_n) {
                        procs.pop();
                    }
                    let t0 = Instant::now();
                    let (res, alloc) = if enforce_zero_alloc {
                        measure_allocs(|| {
                            dyn_ws
                                .shrink_closed_tail_adaptive(cur_n)
                                .expect("closed tail shrink must succeed")
                        })
                    } else {
                        (
                            dyn_ws
                                .shrink_closed_tail_adaptive(cur_n)
                                .expect("closed tail shrink must succeed"),
                            AllocStats::default(),
                        )
                    };
                    (res, alloc, t0.elapsed().as_nanos() as u64)
                }
            };

            dyn_ns_total += dyn_ns;
            dyn_max_allocs = dyn_max_allocs.max(dyn_alloc.alloc_calls);
            dyn_ops_total += dyn_ops.readout_evals + dyn_ops.transition_evals + dyn_ops.pair_checks;
            final_classes = dyn_classes;

            match tier {
                DynamicUpdateTier::WithinClassO1 => tier0_count += 1,
                DynamicUpdateTier::AcyclicConeSig => tier1_count += 1,
                DynamicUpdateTier::ReducedSuperNodeHopcroft => tier2_count += 1,
                DynamicUpdateTier::DirectFullHopcroft => tier3_direct_count += 1,
            }

            let ((hop_classes, hop_ops), hop_ns) = {
                let t0 = Instant::now();
                let res = hop_ws.refine_prefix_in_place(cur_n, c_len, &act, &observe);
                (res, t0.elapsed().as_nanos() as u64)
            };
            scratch_hop_ns_total += hop_ns;
            scratch_hop_ops_total +=
                hop_ops.readout_evals + hop_ops.transition_evals + hop_ops.pair_checks;

            if dyn_classes != hop_classes
                || !partitions_equivalent(dyn_ws.classes(), &hop_ws.classes()[..cur_n])
            {
                all_oracle_matched = false;
            }

            let check_moore = cur_n <= 2048 || step + 1 == actual_steps;
            if check_moore {
                let step_act: Vec<Vec<usize>> = act.iter().map(|r| r[..cur_n].to_vec()).collect();
                let step_moore = Moore::new(step_act, observe[..cur_n].to_vec())
                    .expect("valid lifecycle step Moore");
                let (k_part, k_cnt, _) = kernel_partition_and_count(&step_moore);
                if dyn_classes != k_cnt
                    || hop_classes != k_cnt
                    || !partitions_equivalent(dyn_ws.classes(), &k_part)
                {
                    all_oracle_matched = false;
                }
            }
        }
        assert_eq!(observed_peak, n_peak);

        let ratio_bps = (dyn_ops_total * 10_000)
            .checked_div(scratch_hop_ops_total)
            .unwrap_or(10_000);

        rows.push(CfgLifecycleRow {
            n_init,
            n_peak,
            n_final: cur_n,
            c: c_len,
            steps: actual_steps,
            added_states,
            compacted_states,
            shrink_steps,
            init_classes,
            final_classes,
            tier0_count,
            tier1_count,
            tier2_count,
            tier3_direct_count,
            dyn_ops_total,
            scratch_hopcroft_ops_total: scratch_hop_ops_total,
            dyn_ns_total,
            scratch_hopcroft_ns_total: scratch_hop_ns_total,
            ratio_bps,
            dyn_max_allocs,
            all_oracle_matched,
        });
    }

    rows
}

fn cfg_lifecycle_rows_to_json(rows: &[CfgLifecycleRow]) -> Vec<Value> {
    rows.iter()
        .map(|r| {
            json!({
                "n_init": r.n_init,
                "n_peak": r.n_peak,
                "n_final": r.n_final,
                "c": r.c,
                "steps": r.steps,
                "added_states": r.added_states,
                "compacted_states": r.compacted_states,
                "shrink_steps": r.shrink_steps,
                "init_classes": r.init_classes,
                "final_classes": r.final_classes,
                "tier0_count": r.tier0_count,
                "tier1_count": r.tier1_count,
                "tier2_count": r.tier2_count,
                "tier3_direct_count": r.tier3_direct_count,
                "dyn_ops_total": r.dyn_ops_total,
                "scratch_hopcroft_ops_total": r.scratch_hopcroft_ops_total,
                "dyn_ns_total": r.dyn_ns_total,
                "scratch_hopcroft_ns_total": r.scratch_hopcroft_ns_total,
                "ratio_bps": r.ratio_bps,
                "dyn_max_allocs": r.dyn_max_allocs,
                "all_oracle_matched": r.all_oracle_matched,
            })
        })
        .collect()
}

#[derive(Debug, Clone)]
struct GridRow {
    n: usize,
    true_classes: usize,
    depth1_classes: usize,
    refiner_ops: u64,
    refiner_passes: u64,
    bfs_ops: u64,
    refiner_ns: u64,
    bfs_ns: u64,
    ratio_bps: u64,
    steady_check_allocs: usize,
    refine_allocs: usize,
    kernel_agree: bool,
}

fn run_scaling_grid(sizes: &[usize]) -> Vec<GridRow> {
    let mut rows = Vec::with_capacity(sizes.len());
    for &n in sizes {
        let (act, observe) = build_aliased_moore(n, 42);
        let moore = Moore::new(act.clone(), observe.clone()).expect("valid Moore fixture");
        let (kernel_part, kernel_classes, _kernel_depth) = kernel_partition_and_count(&moore);
        let depth1 = moore.bounded_partition(1);
        let depth1_classes = depth1.iter().copied().max().map(|m| m + 1).unwrap_or(0);

        let ((bfs_part, bfs_classes, bfs_ops), bfs_ns) = {
            let t0 = Instant::now();
            let out = product_bfs_partition(&act, &observe);
            (out, t0.elapsed().as_nanos() as u64)
        };

        let mut ws = RefinementWorkspace::new(n, act.len());
        // Warm-up once to avoid cold-start branch noise.
        let _ = ws.refine_in_place(&act, &observe);

        let (((ref_classes, ref_ops), refine_alloc_stats), refiner_ns) = {
            let t0 = Instant::now();
            let measured = measure_allocs(|| ws.refine_in_place(&act, &observe));
            (measured, t0.elapsed().as_nanos() as u64)
        };

        let cached_classes = ws.classes().to_vec();
        let ((cong_ok, _), steady_check_alloc) =
            measure_allocs(|| ws.check_congruence_in_place(&act, &observe, &cached_classes));

        assert_eq!(ref_classes, kernel_classes, "N={n} refiner vs kernel classes");
        assert_eq!(bfs_classes, kernel_classes, "N={n} bfs vs kernel classes");
        assert!(cong_ok, "N={n} congruence self-check failed");
        assert!(
            partitions_equivalent(ws.classes(), &kernel_part),
            "N={n} refiner vs kernel partition"
        );
        assert!(
            partitions_equivalent(&bfs_part, &kernel_part),
            "N={n} bfs vs kernel partition"
        );
        assert!(
            moore.is_readout_congruence(ws.classes()).expect("congruence check"),
            "N={n} Moore::is_readout_congruence failed"
        );

        let refiner_total_ops =
            ref_ops.readout_evals + ref_ops.transition_evals + ref_ops.pair_checks;
        let bfs_total_ops =
            bfs_ops.readout_evals + bfs_ops.transition_evals + bfs_ops.pair_checks;
        let ratio_bps = (refiner_total_ops * 10_000)
            .checked_div(bfs_total_ops)
            .unwrap_or(0);

        rows.push(GridRow {
            n,
            true_classes: kernel_classes,
            depth1_classes,
            refiner_ops: refiner_total_ops,
            refiner_passes: ref_ops.signature_passes,
            bfs_ops: bfs_total_ops,
            refiner_ns,
            bfs_ns,
            ratio_bps,
            steady_check_allocs: steady_check_alloc.alloc_calls,
            refine_allocs: refine_alloc_stats.alloc_calls,
            kernel_agree: true,
        });
    }
    rows
}

#[derive(Debug, Clone)]
struct EditRepairRow {
    n: usize,
    edits: usize,
    invalidated_count: usize,
    check_ops_total: u64,
    repair_ops_total: u64,
    scratch_bfs_ops_total: u64,
    amortized_bps: u64,
    steady_zero_alloc: bool,
    all_oracle_matched: bool,
}

fn run_edit_repair_grid(sizes: &[usize], num_edits: usize) -> Vec<EditRepairRow> {
    let mut rows = Vec::with_capacity(sizes.len());
    for &n in sizes {
        let (mut act, observe) = build_aliased_moore(n, 7);
        let mut ws = RefinementWorkspace::new(n, act.len());
        let (mut cached_classes, _) = ws.refine_in_place(&act, &observe);
        let mut cached_part = ws.classes().to_vec();

        let mut invalidated_count = 0usize;
        let mut check_ops_total = 0u64;
        let mut repair_ops_total = 0u64;
        let mut scratch_bfs_ops_total = 0u64;
        let mut steady_zero_alloc = true;
        let mut all_oracle_matched = true;

        for step in 0..num_edits {
            let c_idx = step % act.len();
            let x = (step * 19 + 3) % n;
            let old_y = act[c_idx][x];
            let new_y = (old_y + n / 3 + 1) % n;
            act[c_idx][x] = new_y;

            let ((repaired, new_k, chk_ops, rep_ops), edit_alloc) = measure_allocs(|| {
                ws.verify_or_repair_quotient_in_place(&act, &observe, &mut cached_part, cached_classes)
            });
            check_ops_total +=
                chk_ops.readout_evals + chk_ops.transition_evals + chk_ops.pair_checks;
            repair_ops_total +=
                rep_ops.readout_evals + rep_ops.transition_evals + rep_ops.pair_checks;
            if edit_alloc.alloc_calls != 0 {
                steady_zero_alloc = false;
            }
            if repaired {
                invalidated_count += 1;
                cached_classes = new_k;
            }

            // Always verify against ProductBFS / Moore oracle at every step.
            let fresh_moore = Moore::new(act.clone(), observe.clone()).expect("valid edited Moore");
            let (fresh_part, fresh_classes, _) = kernel_partition_and_count(&fresh_moore);
            if cached_classes != fresh_classes || !partitions_equivalent(&cached_part, &fresh_part)
            {
                all_oracle_matched = false;
            }

            let (_, _, bfs_ops) = product_bfs_partition(&act, &observe);
            scratch_bfs_ops_total +=
                bfs_ops.readout_evals + bfs_ops.transition_evals + bfs_ops.pair_checks;
        }

        let total_inc_ops = check_ops_total + repair_ops_total;
        let amortized_bps = (total_inc_ops * 10_000)
            .checked_div(scratch_bfs_ops_total)
            .unwrap_or(0);

        rows.push(EditRepairRow {
            n,
            edits: num_edits,
            invalidated_count,
            check_ops_total,
            repair_ops_total,
            scratch_bfs_ops_total,
            amortized_bps,
            steady_zero_alloc,
            all_oracle_matched,
        });
    }
    rows
}

#[derive(Debug, Clone)]
struct ControlResult {
    name: &'static str,
    passed: bool,
    detail: String,
}

fn run_adversarial_controls(enforce_zero_alloc: bool) -> Vec<ControlResult> {
    let mut results = Vec::new();

    // 1. Out-of-range transition target refused by Moore::new.
    {
        let act = vec![vec![0, 5], vec![1, 0]];
        let obs = vec![0, 1];
        let refused = Moore::new(act, obs).is_err();
        results.push(ControlResult {
            name: "control:invalid_edge_out_of_range",
            passed: refused,
            detail: format!("err={refused}"),
        });
    }

    // 2. Mismatched context row length refused by Moore::new.
    {
        let act = vec![vec![0, 1], vec![0]];
        let obs = vec![0, 1];
        let refused = Moore::new(act, obs).is_err();
        results.push(ControlResult {
            name: "control:mismatched_context_rows",
            passed: refused,
            detail: format!("err={refused}"),
        });
    }

    // 3. Invalid quotient merge rejected by both is_readout_congruence and quotient_by.
    {
        let (act, obs) = build_aliased_moore(16, 42);
        let moore = Moore::new(act, obs).expect("valid moore");
        let (true_part, true_k, _) = kernel_partition_and_count(&moore);
        let mut collapsed = vec![0usize; 16];
        let cong = moore.is_readout_congruence(&collapsed).expect("check ok");
        let quot_err = moore.quotient_by(&collapsed).is_err();
        // Force a 1-class collapse even if true_k > 1.
        let passed = true_k > 1 && !cong && quot_err;
        // Also check non-trivial partial invalid merge.
        collapsed.copy_from_slice(&true_part);
        if let Some((x, y)) = (0..16)
            .flat_map(|i| (i + 1..16).map(move |j| (i, j)))
            .find(|&(i, j)| true_part[i] != true_part[j])
        {
            let target_cls = collapsed[x];
            let old_cls = collapsed[y];
            for c in &mut collapsed {
                if *c == old_cls {
                    *c = target_cls;
                }
            }
        }
        let merge_cong = moore.is_readout_congruence(&collapsed).expect("check ok");
        let merge_quot_err = moore.quotient_by(&collapsed).is_err();
        results.push(ControlResult {
            name: "control:broken_congruence_rejected",
            passed: passed && !merge_cong && merge_quot_err,
            detail: format!("true_k={true_k} full_cong={cong} merge_cong={merge_cong} quot_err={merge_quot_err}"),
        });
    }

    // 4. Distinguishing word witness verifies every non-equivalent pair on N=24.
    {
        let (act, obs) = build_aliased_moore(24, 99);
        let moore = Moore::new(act.clone(), obs.clone()).expect("valid moore");
        let (bfs_part, _, _) = product_bfs_partition(&act, &obs);
        let (kern_part, _) = moore.behavioral_partition();
        let mut all_valid = partitions_equivalent(&bfs_part, &kern_part);
        let mut checked_pairs = 0usize;
        for x in 0..24 {
            for y in (x + 1)..24 {
                let w = moore.distinguishing_word(x, y).expect("distinguishing_word ok");
                if bfs_part[x] == bfs_part[y] {
                    if w.is_some() {
                        all_valid = false;
                    }
                } else {
                    match w {
                        Some(word) => {
                            let rx = moore.word_readout(&word, x).expect("readout x");
                            let ry = moore.word_readout(&word, y).expect("readout y");
                            if rx == ry {
                                all_valid = false;
                            }
                            checked_pairs += 1;
                        }
                        None => all_valid = false,
                    }
                }
            }
        }
        results.push(ControlResult {
            name: "control:distinguishing_word_witness_exact",
            passed: all_valid && checked_pairs > 0,
            detail: format!("checked_distinguished_pairs={checked_pairs} ok={all_valid}"),
        });
    }

    // 5. Finding B-4: readout-preserving transition edit invalidates cached quotient.
    {
        // Minimal 4-state, 1-context Moore machine:
        // obs = [0, 0, 0, 1]
        // act[0] = [0, 1, 3, 3]
        // Initially: state 0 -> 0 -> 0 (all 0s), state 1 -> 1 -> 1 (all 0s),
        //            state 2 -> 3 (obs=1). So 0 ~ 1, while 2 is distinct from {0,1} and 3.
        // Classes: {0, 1}, {2}, {3} -> 3 classes.
        // Local transition edit on state 1 ONLY: act'[0][1] = 2 (same observe[1] == 0!).
        // Now state 1 reaches 3 in 2 steps while state 0 never reaches 3!
        // Thus cached partition [0, 0, 1, 2] fails `is_readout_congruence`, and
        // true quotient jumps from 3 classes to 4 classes!
        let obs = vec![0u64, 0, 0, 1];
        let act_before = vec![vec![0, 1, 3, 3]];
        let mut act_after = act_before.clone();
        act_after[0][1] = 2;

        let m_before = Moore::new(act_before, obs.clone()).expect("before");
        let (part_before, k_before, _) = kernel_partition_and_count(&m_before);
        let m_after = Moore::new(act_after.clone(), obs.clone()).expect("after");
        let cong_stale = m_after
            .is_readout_congruence(&part_before)
            .expect("stale check");
        let (part_after, k_after, _) = kernel_partition_and_count(&m_after);
        let witness = m_after.distinguishing_word(0, 1).expect("witness ok");
        let mut ws = RefinementWorkspace::new(4, 1);
        let (repaired_k, _) = ws.refine_in_place(&act_after, &obs);

        let passed = k_before == 3
            && !cong_stale
            && k_after == 4
            && repaired_k == 4
            && partitions_equivalent(ws.classes(), &part_after)
            && witness == Some(vec![0, 0]);
        results.push(ControlResult {
            name: "control:finding_b4_transition_edit_breaks_cached_quotient",
            passed,
            detail: format!(
                "k_before={k_before} stale_cong={cong_stale} k_after={k_after} witness={witness:?}"
            ),
        });
    }

    // 6. Depth-1 signature aliasing vs true full Moore quotient separation.
    {
        let (act, obs) = build_aliased_moore(64, 42);
        let m = Moore::new(act, obs).expect("valid moore");
        let d1 = m.bounded_partition(1);
        let d1_k = d1.iter().copied().max().map(|x| x + 1).unwrap_or(0);
        let (_, true_k, _) = kernel_partition_and_count(&m);
        let passed = d1_k < true_k && true_k == 8;
        results.push(ControlResult {
            name: "control:depth_one_vs_full_separation",
            passed,
            detail: format!("N=64 depth1_k={d1_k} true_k={true_k}"),
        });
    }

    // 7. Quotient morphism commutativity (`q(step(c, x)) == step_Q(c, q(x))` and
    //    `observe_Q(q(x)) == observe(x)`) verified across all `(c, x)` on N=32.
    {
        let (act, obs) = build_aliased_moore(32, 17);
        let m = Moore::new(act, obs).expect("valid moore");
        let (quot, map) = m.behavioral_quotient().expect("quotient ok");
        let mut hom_ok = true;
        for x in 0..m.states() {
            if quot.observe(map[x]).ok() != m.observe(x).ok() {
                hom_ok = false;
            }
            for c in 0..m.contexts() {
                let lhs = map[m.step(c, x).expect("step ok")];
                let rhs = quot.step(c, map[x]).expect("q step ok");
                if lhs != rhs {
                    hom_ok = false;
                }
            }
        }
        results.push(ControlResult {
            name: "control:quotient_homomorphism_commutativity",
            passed: hom_ok && quot.states() < m.states(),
            detail: format!("states={} quotient_states={} hom_ok={hom_ok}", m.states(), quot.states()),
        });
    }

    // 8. Steady-state preallocated workspace executes zero allocations.
    {
        let (act, obs) = build_aliased_moore(128, 42);
        let mut ws = RefinementWorkspace::new(128, act.len());
        let _ = ws.refine_in_place(&act, &obs);
        let cached = ws.classes().to_vec();
        let ((k1, _), alloc_ref) = measure_allocs(|| ws.refine_in_place(&act, &obs));
        let ((ok2, _), alloc_chk) =
            measure_allocs(|| ws.check_congruence_in_place(&act, &obs, &cached));
        let passed = k1 == 16
            && ok2
            && (!enforce_zero_alloc || (alloc_ref.alloc_calls == 0 && alloc_chk.alloc_calls == 0));
        results.push(ControlResult {
            name: "control:zero_alloc_steady_state_check",
            passed,
            detail: format!(
                "k={k1} refine_allocs={} check_allocs={}",
                alloc_ref.alloc_calls, alloc_chk.alloc_calls
            ),
        });
    }

    // 9. Congruence-preserving edge edit that causes quotient collapse (merge):
    // `is_readout_congruence` stays true on the old 3-class partition even though
    // true behavioral quotient shrinks from 3 classes to 2 classes. Two-phase repair
    // detects and collapses the redundant quotient block with zero allocations.
    {
        let obs = vec![0u64, 0, 1];
        let act_before = vec![vec![0, 2, 2]];
        let act_after = vec![vec![0, 0, 2]];

        let m_before = Moore::new(act_before, obs.clone()).expect("before");
        let (part_before, k_before, _) = kernel_partition_and_count(&m_before);
        let m_after = Moore::new(act_after.clone(), obs.clone()).expect("after");
        let still_cong = m_after
            .is_readout_congruence(&part_before)
            .expect("congruence preserved");
        let (part_after, k_after, _) = kernel_partition_and_count(&m_after);

        let mut ws = RefinementWorkspace::new(3, 1);
        let mut repaired_part = part_before.clone();
        let ((changed, new_k, _, _), repair_alloc) = measure_allocs(|| {
            ws.verify_or_repair_quotient_in_place(&act_after, &obs, &mut repaired_part, k_before)
        });

        let passed = k_before == 3
            && still_cong
            && k_after == 2
            && changed
            && new_k == 2
            && (!enforce_zero_alloc || repair_alloc.alloc_calls == 0)
            && partitions_equivalent(&repaired_part, &part_after);
        results.push(ControlResult {
            name: "control:congruence_preserved_quotient_collapse_detected",
            passed,
            detail: format!(
                "k_before={k_before} still_cong={still_cong} k_after={k_after} repaired_k={new_k} allocs={}",
                repair_alloc.alloc_calls
            ),
        });
    }

    // 10. Falsification control: global cyclic Hamiltonian SCC saturates backward cone (`|B| = N`),
    // triggering full Tier-2 supernode Hopcroft fallback with counting overhead (`dyn_ops >= hop_ops`).
    {
        let n = 64usize;
        let mut act = vec![
            (0..n).map(|x| (x + 1) % n).collect::<Vec<_>>(),
            (0..n).map(|x| (x + 3) % n).collect::<Vec<_>>(),
        ];
        let mut observe: Vec<u64> = (0..n).map(|x| (x % 4) as u64).collect();
        let mut dyn_ws = DynamicHopcroftWorkspace::with_capacity(n, 2);
        let _ = dyn_ws.init_from_moore(&act, &observe);
        let mut hop_ws = HopcroftWorkspace::with_capacity(n, 2, n);
        let _ = hop_ws.refine_prefix_in_place(n, 2, &act, &observe);

        act[1][0] = 5;
        let ((tier, dyn_classes, dyn_ops), dyn_alloc) = if enforce_zero_alloc {
            measure_allocs(|| dyn_ws.update_transition(0, 1, 5))
        } else {
            (dyn_ws.update_transition(0, 1, 5), AllocStats::default())
        };
        let cone_len = dyn_ws.cone.len();
        let (hop_classes, hop_ops) = hop_ws.refine_prefix_in_place(n, 2, &act, &observe);
        let moore = Moore::new(act.clone(), observe.clone()).expect("valid cyclic control");
        let (kernel_part, kernel_classes, _) = kernel_partition_and_count(&moore);

        let dyn_total = dyn_ops.readout_evals + dyn_ops.transition_evals + dyn_ops.pair_checks;
        let hop_total = hop_ops.readout_evals + hop_ops.transition_evals + hop_ops.pair_checks;
        let trans_oracle_ok = dyn_classes == kernel_classes
            && dyn_ws.num_classes() == kernel_classes
            && hop_classes == kernel_classes
            && partitions_equivalent(dyn_ws.classes(), &kernel_part)
            && partitions_equivalent(dyn_ws.canonical_classes(), &kernel_part);

        // Also check readout update parity under the same global cyclic cone.
        observe[0] = 3;
        let ((_obs_tier, obs_classes, _obs_ops), obs_alloc) = if enforce_zero_alloc {
            measure_allocs(|| dyn_ws.update_observation(0, 3))
        } else {
            (dyn_ws.update_observation(0, 3), AllocStats::default())
        };
        let moore2 = Moore::new(act, observe).expect("valid cyclic obs control");
        let (kernel_part2, kernel_classes2, _) = kernel_partition_and_count(&moore2);
        let oracle_ok = trans_oracle_ok
            && obs_classes == kernel_classes2
            && partitions_equivalent(dyn_ws.classes(), &kernel_part2);
        let alloc_ok =
            !enforce_zero_alloc || (dyn_alloc.alloc_calls == 0 && obs_alloc.alloc_calls == 0);
        let saturated_tier2 = tier == DynamicUpdateTier::ReducedSuperNodeHopcroft
            && cone_len == n
            && dyn_total >= hop_total;
        results.push(ControlResult {
            name: "falsification:dynamic_global_cone_saturation",
            passed: oracle_ok && alloc_ok && saturated_tier2,
            detail: format!(
                "tier={tier:?} cone_len={cone_len} n={n} dyn_ops={dyn_total} hop_ops={hop_total} allocs={}+{} oracle_ok={oracle_ok}",
                dyn_alloc.alloc_calls,
                obs_alloc.alloc_calls
            ),
        });
    }

    // Control 11: Adaptive Tier-2 -> Tier-3 (`DirectFullHopcroft`) switch on both:
    //   (a) full-carrier cyclic cone (`cone_len == n = 64`), cutting cone+supernode work;
    //   (b) partial cyclic cone (`cone_len = 24 < n = 64`, `num_ext = 20`, `2 * (24 + 20) > 64`),
    //       plus a subsequent local acyclic exterior update on the same workspace.
    {
        let n = 64usize;
        let act_cyc = vec![
            (0..n).map(|x| (x + 1) % n).collect::<Vec<_>>(),
            (0..n).map(|x| (x + 3) % n).collect::<Vec<_>>(),
        ];
        let obs_cyc: Vec<u64> = (0..n).map(|x| (x % 4) as u64).collect();
        let mut ws_non_adapt = DynamicHopcroftWorkspace::with_capacity(n, 2);
        let mut ws_adapt = DynamicHopcroftWorkspace::with_capacity(n, 2);
        let _ = ws_non_adapt.init_from_moore(&act_cyc, &obs_cyc);
        let _ = ws_adapt.init_from_moore(&act_cyc, &obs_cyc);

        let mut act_cyc_mut = act_cyc;
        act_cyc_mut[1][0] = 5;
        let (t_non, k_non, ops_non) = ws_non_adapt.update_transition(0, 1, 5);
        let ((t_full, k_full, ops_full), alloc_full) = if enforce_zero_alloc {
            measure_allocs(|| ws_adapt.update_transitions_batch_adaptive(&[(0, 1, 5)]))
        } else {
            (
                ws_adapt.update_transitions_batch_adaptive(&[(0, 1, 5)]),
                AllocStats::default(),
            )
        };
        let full_cone_len = ws_adapt.cone.len();
        let moore_cyc = Moore::new(act_cyc_mut, obs_cyc).expect("valid cyclic adaptive fixture");
        let (kernel_cyc, kernel_cyc_k, _) = kernel_partition_and_count(&moore_cyc);
        let non_total = ops_non.readout_evals + ops_non.transition_evals + ops_non.pair_checks;
        let adapt_total = ops_full.readout_evals + ops_full.transition_evals + ops_full.pair_checks;
        let subcase_a_ok = t_non == DynamicUpdateTier::ReducedSuperNodeHopcroft
            && t_full == DynamicUpdateTier::DirectFullHopcroft
            && full_cone_len == n
            && k_non == kernel_cyc_k
            && k_full == kernel_cyc_k
            && adapt_total < non_total
            && partitions_equivalent(ws_adapt.classes(), &kernel_cyc)
            && partitions_equivalent(ws_adapt.canonical_classes(), &kernel_cyc)
            && (!enforce_zero_alloc || alloc_full.alloc_calls == 0);

        // Subcase B: states 0..24 form a 24-cycle; 24..64 form a sink-DAG (24..62 -> 62/63, with
        // sinks 62, 63 self-looping) carrying 20 distinct readouts so exterior has 20 classes.
        let mut act_part = vec![vec![0usize; n], vec![0usize; n]];
        let mut obs_part = vec![0u64; n];
        for x in 0..24 {
            act_part[0][x] = (x + 1) % 24;
            act_part[1][x] = (x + 3) % 24;
            obs_part[x] = (x % 4) as u64;
        }
        for x in 24..62 {
            act_part[0][x] = 62;
            act_part[1][x] = 63;
            obs_part[x] = 100 + ((x - 24) / 2) as u64;
        }
        for x in 62..n {
            act_part[0][x] = x;
            act_part[1][x] = x;
            obs_part[x] = 100 + ((x - 24) / 2) as u64;
        }
        let mut ws_part = DynamicHopcroftWorkspace::with_capacity(n, 2);
        let _ = ws_part.init_from_moore(&act_part, &obs_part);

        act_part[1][0] = 5;
        let ((t_part, k_part_dyn, _), alloc_part) = if enforce_zero_alloc {
            measure_allocs(|| ws_part.update_transitions_batch_adaptive(&[(0, 1, 5)]))
        } else {
            (
                ws_part.update_transitions_batch_adaptive(&[(0, 1, 5)]),
                AllocStats::default(),
            )
        };
        let part_cone_len = ws_part.cone.len();
        let moore_p1 = Moore::new(act_part.clone(), obs_part.clone()).expect("valid partial 1");
        let (k_p1, k_p1_cnt, _) = kernel_partition_and_count(&moore_p1);
        let p1_eq = partitions_equivalent(ws_part.classes(), &k_p1);

        // Follow-up local acyclic update in exterior (`24 -> 28`, distinct from sink class 62):
        act_part[0][24] = 28;
        let ((t_ext, k_ext_dyn, _), alloc_ext) = if enforce_zero_alloc {
            measure_allocs(|| ws_part.update_transitions_batch_adaptive(&[(24, 0, 28)]))
        } else {
            (
                ws_part.update_transitions_batch_adaptive(&[(24, 0, 28)]),
                AllocStats::default(),
            )
        };
        let moore_p2 = Moore::new(act_part, obs_part).expect("valid partial 2");
        let (k_p2, k_p2_cnt, _) = kernel_partition_and_count(&moore_p2);

        let subcase_b_ok = t_part == DynamicUpdateTier::DirectFullHopcroft
            && part_cone_len == 24
            && k_part_dyn == k_p1_cnt
            && p1_eq
            && t_ext == DynamicUpdateTier::AcyclicConeSig
            && k_ext_dyn == k_p2_cnt
            && partitions_equivalent(ws_part.classes(), &k_p2)
            && partitions_equivalent(ws_part.canonical_classes(), &k_p2)
            && (!enforce_zero_alloc || (alloc_part.alloc_calls == 0 && alloc_ext.alloc_calls == 0));

        results.push(ControlResult {
            name: "repair:adaptive_tier2_direct_hopcroft_switch",
            passed: subcase_a_ok && subcase_b_ok,
            detail: format!(
                "full(cone={full_cone_len} k={k_full}/{kernel_cyc_k} adapt_ops={adapt_total} non_ops={non_total} alloc={}) partial(cone={part_cone_len} tier={t_part:?} pk={k_part_dyn}/{k_p1_cnt} ext_tier={t_ext:?} ek={k_ext_dyn}/{k_p2_cnt} allocs={}+{})",
                alloc_full.alloc_calls,
                alloc_part.alloc_calls,
                alloc_ext.alloc_calls
            ),
        });
    }

    // 12. Falsification control (`falsification:hub_fanin_outgoing_edit_triggers_direct_hopcroft`):
    // a high fan-in 2-state hub (`48 <-> 49` fed by 48 callers `0..48`) with 14 exterior sinks
    // (`50..64`) suffers cone explosion (`50` states, `2*(50+14) = 128 > 64`) upon a single outgoing
    // edge edit `(48, 0, 50)`, triggering adaptive `DirectFullHopcroft` below non-adaptive
    // supernode cost, followed by zero-alloc `ClosedCarrier` extension (`64 -> 68`) where two fresh
    // states merge into existing sink classes and two form new acyclic DAG classes.
    {
        let n = 64usize;
        let max_n = 68usize;
        let c_len = 4usize;
        let mut act = vec![vec![0usize; n]; c_len];
        let mut obs = vec![0u64; n];
        for x in 0..48 {
            obs[x] = (x % 6) as u64;
            act[0][x] = 50 + (x % 14);
            act[1][x] = 50 + ((x + 1) % 14);
            act[2][x] = 50 + ((x + 2) % 14);
            act[3][x] = 48;
        }
        obs[48] = 200;
        obs[49] = 201;
        act[0][48] = 48;
        act[1][48] = 49;
        act[2][48] = 49;
        act[3][48] = 49;
        act[0][49] = 49;
        act[1][49] = 48;
        act[2][49] = 48;
        act[3][49] = 48;
        for s in 50..n {
            obs[s] = 100 + (s - 50) as u64;
            for row in &mut act {
                row[s] = s;
            }
        }

        let mut ws_adapt = DynamicHopcroftWorkspace::with_capacity(max_n, c_len);
        let mut ws_non_adapt = DynamicHopcroftWorkspace::with_capacity(max_n, c_len);
        let _ = ws_adapt.init_from_moore(&act, &obs);
        let _ = ws_non_adapt.init_from_moore(&act, &obs);

        act[0][48] = 50;
        let (t_non, k_non, ops_non) = ws_non_adapt.update_transition(48, 0, 50);
        let ((t_adapt, k_adapt, ops_adapt), alloc_hub) = if enforce_zero_alloc {
            measure_allocs(|| ws_adapt.update_transitions_batch_adaptive(&[(48, 0, 50)]))
        } else {
            (
                ws_adapt.update_transitions_batch_adaptive(&[(48, 0, 50)]),
                AllocStats::default(),
            )
        };
        let hub_cone = ws_adapt.cone.len();
        let hub_m = Moore::new(act.clone(), obs.clone()).expect("valid hub edited Moore");
        let (hub_kern_part, hub_kern_k, _) = kernel_partition_and_count(&hub_m);
        let hub_kern_ok = partitions_equivalent(ws_adapt.classes(), &hub_kern_part)
            && partitions_equivalent(ws_adapt.canonical_classes(), &hub_kern_part);
        let non_ops = ops_non.readout_evals + ops_non.transition_evals + ops_non.pair_checks;
        let adapt_ops = ops_adapt.readout_evals + ops_adapt.transition_evals + ops_adapt.pair_checks;

        let ext_act = vec![
            vec![50, 51, 50, 66],
            vec![50, 51, 51, 51],
            vec![50, 51, 52, 52],
            vec![50, 51, 53, 53],
        ];
        let ext_obs = vec![100u64, 101, 300, 301];
        let prev_k = ws_adapt.num_classes();
        let ((t_ext, k_ext, _), alloc_ext) = if enforce_zero_alloc {
            measure_allocs(|| ws_adapt.extend_states_adaptive(&ext_act, &ext_obs))
        } else {
            (
                ws_adapt.extend_states_adaptive(&ext_act, &ext_obs),
                AllocStats::default(),
            )
        };
        for c_idx in 0..c_len {
            act[c_idx].extend_from_slice(&ext_act[c_idx]);
        }
        obs.extend_from_slice(&ext_obs);
        let ext_m = Moore::new(act, obs).expect("valid extended hub Moore");
        let (ext_kern_part, ext_kern_k, _) = kernel_partition_and_count(&ext_m);

        let hub_ok = t_non == DynamicUpdateTier::ReducedSuperNodeHopcroft
            && t_adapt == DynamicUpdateTier::DirectFullHopcroft
            && hub_cone == 50
            && k_non == hub_kern_k
            && k_adapt == hub_kern_k
            && adapt_ops < non_ops
            && hub_kern_ok
            && t_ext == DynamicUpdateTier::AcyclicConeSig
            && ws_adapt.n == max_n
            && k_ext == prev_k + 2
            && k_ext == ext_kern_k
            && ws_adapt.classes()[64] == ws_adapt.classes()[50]
            && ws_adapt.classes()[65] == ws_adapt.classes()[51]
            && partitions_equivalent(ws_adapt.classes(), &ext_kern_part)
            && partitions_equivalent(ws_adapt.canonical_classes(), &ext_kern_part)
            && (!enforce_zero_alloc || (alloc_hub.alloc_calls == 0 && alloc_ext.alloc_calls == 0));

        results.push(ControlResult {
            name: "falsification:hub_fanin_outgoing_edit_triggers_direct_hopcroft",
            passed: hub_ok,
            detail: format!(
                "hub(cone={hub_cone} k={k_adapt}/{hub_kern_k} adapt_ops={adapt_ops} non_ops={non_ops} alloc={}) ext(tier={t_ext:?} k={k_ext}/{ext_kern_k} alloc={})",
                alloc_hub.alloc_calls,
                alloc_ext.alloc_calls
            ),
        });
    }

    // 13. Refusal control (`refusal:non_closed_tail_shrink_refused_atomically`):
    // shrinking past a live cross-boundary transition `(3, 0, 20)` from `0..16` into `16..24`
    // refuses atomically with `ShrinkError::NonClosedTail` leaving `n`, `k`, and canonical
    // classes unchanged (`0` allocations); once rewired back into `0..16`, compaction succeeds
    // (`0` allocations) and regrowing to `20` matches `Moore::behavioral_partition()`.
    {
        let c_len = 4usize;
        let max_n = 32usize;
        let mut obs = vec![0u64; 16];
        let mut act = vec![vec![0usize; 16]; c_len];
        for s in 0..4usize {
            obs[s] = 10 + s as u64;
            for row in &mut act {
                row[s] = s;
            }
        }
        for u in 4..16usize {
            obs[u] = 20 + (u % 4) as u64;
            for (c_idx, row) in act.iter_mut().enumerate() {
                row[u] = (u + c_idx) % 4;
            }
        }

        let mut ws = DynamicHopcroftWorkspace::with_capacity(max_n, c_len);
        let _ = ws.init_from_moore(&act, &obs);

        let ext_obs: Vec<u64> = (16..24usize).map(|u| 100 + u as u64).collect();
        let ext_act: Vec<Vec<usize>> = (0..c_len)
            .map(|c_idx| (0..8usize).map(|j| (j + c_idx) % 4).collect())
            .collect();
        let _ = ws.extend_states_adaptive(&ext_act, &ext_obs);
        obs.extend_from_slice(&ext_obs);
        for c_idx in 0..c_len {
            act[c_idx].extend_from_slice(&ext_act[c_idx]);
        }

        act[0][3] = 20;
        let _ = ws.update_transitions_batch_adaptive(&[(3, 0, 20)]);
        let before_n = ws.n;
        let before_k = ws.num_classes();
        let before_canon = ws.canonical_classes().to_vec();

        let (refused_res, alloc_refused) = if enforce_zero_alloc {
            measure_allocs(|| ws.shrink_closed_tail_adaptive(16))
        } else {
            (ws.shrink_closed_tail_adaptive(16), AllocStats::default())
        };
        let (out_of_range_res, alloc_oor) = if enforce_zero_alloc {
            measure_allocs(|| ws.shrink_closed_tail_adaptive(25))
        } else {
            (ws.shrink_closed_tail_adaptive(25), AllocStats::default())
        };

        let m24 = Moore::new(act.clone(), obs.clone()).expect("valid 24-state Moore");
        let (k24_part, k24_cnt, _) = kernel_partition_and_count(&m24);
        let unchanged_ok = refused_res
            == Err(ShrinkError::NonClosedTail {
                pred: 3,
                ctx: 0,
                target: 20,
                new_n: 16,
            })
            && out_of_range_res
                == Err(ShrinkError::TargetExceedsCurrent {
                    requested_n: 25,
                    current_n: 24,
                })
            && ws.n == before_n
            && ws.num_classes() == before_k
            && ws.canonical_classes() == before_canon.as_slice()
            && before_k == k24_cnt
            && partitions_equivalent(ws.classes(), &k24_part);

        act[0][3] = 2;
        let _ = ws.update_transitions_batch_adaptive(&[(3, 0, 2)]);
        let (shrink_res, alloc_shrink) = if enforce_zero_alloc {
            measure_allocs(|| ws.shrink_closed_tail_adaptive(16))
        } else {
            (ws.shrink_closed_tail_adaptive(16), AllocStats::default())
        };
        let m16 = Moore::new(
            act.iter().map(|r| r[..16].to_vec()).collect(),
            obs[..16].to_vec(),
        )
        .expect("valid 16-state shrunk Moore");
        let (k16_part, k16_cnt, _) = kernel_partition_and_count(&m16);
        let shrunk_ok = matches!(shrink_res, Ok((DynamicUpdateTier::WithinClassO1, k, _)) if k == k16_cnt)
            && ws.n == 16
            && partitions_equivalent(ws.classes(), &k16_part)
            && partitions_equivalent(ws.canonical_classes(), &k16_part);

        let regrow_obs = vec![200u64, 201, 202, 203];
        let regrow_act = vec![vec![0usize, 1, 2, 3]; c_len];
        let ((_, k_regrow, _), alloc_regrow) = if enforce_zero_alloc {
            measure_allocs(|| ws.extend_states_adaptive(&regrow_act, &regrow_obs))
        } else {
            (
                ws.extend_states_adaptive(&regrow_act, &regrow_obs),
                AllocStats::default(),
            )
        };
        let mut obs20 = obs[..16].to_vec();
        obs20.extend_from_slice(&regrow_obs);
        let mut act20: Vec<Vec<usize>> = act.iter().map(|r| r[..16].to_vec()).collect();
        for c_idx in 0..c_len {
            act20[c_idx].extend_from_slice(&regrow_act[c_idx]);
        }
        let m20 = Moore::new(act20, obs20).expect("valid 20-state regrown Moore");
        let (k20_part, k20_cnt, _) = kernel_partition_and_count(&m20);
        let regrow_ok = ws.n == 20
            && k_regrow == k20_cnt
            && partitions_equivalent(ws.classes(), &k20_part)
            && partitions_equivalent(ws.canonical_classes(), &k20_part);

        let zero_alloc_ok = !enforce_zero_alloc
            || (alloc_refused.alloc_calls == 0
                && alloc_oor.alloc_calls == 0
                && alloc_shrink.alloc_calls == 0
                && alloc_regrow.alloc_calls == 0);

        results.push(ControlResult {
            name: "refusal:non_closed_tail_shrink_refused_atomically",
            passed: unchanged_ok && shrunk_ok && regrow_ok && zero_alloc_ok,
            detail: format!(
                "refused={refused_res:?} shrunk_k={k16_cnt} regrown_k={k_regrow}/{k20_cnt} allocs=({},{},{},{})",
                alloc_refused.alloc_calls,
                alloc_oor.alloc_calls,
                alloc_shrink.alloc_calls,
                alloc_regrow.alloc_calls
            ),
        });
    }

    results
}

fn build_report(sizes: &[usize], edit_sizes: &[usize], edits: usize) -> Value {
    build_report_with_alloc_enforcement(sizes, edit_sizes, edits, true)
}

fn hopcroft_rows_to_json(rows: &[HopcroftCompareRow]) -> Vec<Value> {
    rows.iter()
        .map(|r| {
            json!({
                "family": r.family,
                "n": r.n,
                "c": r.c,
                "true_classes": r.true_classes,
                "radix_ops": r.radix_ops,
                "radix_passes": r.radix_passes,
                "radix_ns": r.radix_ns,
                "radix_allocs": r.radix_allocs,
                "hopcroft_ops": r.hopcroft_ops,
                "hopcroft_worklist_pops": r.hopcroft_worklist_pops,
                "hopcroft_ns": r.hopcroft_ns,
                "hopcroft_allocs": r.hopcroft_allocs,
                "ratio_bps": r.ratio_bps,
                "hopcroft_lt_fifth_radix": r.hopcroft_ops.saturating_mul(5) < r.radix_ops,
                "oracle_matched": r.oracle_matched,
            })
        })
        .collect()
}


fn build_report_with_alloc_enforcement(
    sizes: &[usize],
    edit_sizes: &[usize],
    edits: usize,
    enforce_zero_alloc: bool,
) -> Value {
    let max_size = sizes.iter().copied().max().unwrap_or(0);
    if max_size <= 128 {
        build_report_full(
            sizes,
            edit_sizes,
            edits,
            &[64, 128, 256],
            16,
            &[128, 256, 512],
            8,
            4,
            &[256, 512, 1024],
            16,
            &[512, 1024, 2048],
            16,
            enforce_zero_alloc,
        )
    } else {
        build_report_full(
            sizes,
            edit_sizes,
            edits,
            &[64, 128, 256, 512, 1024],
            64,
            &[256, 512, 1024, 2048, 4096],
            32,
            4,
            &[512, 1024, 2048, 4096, 8192],
            32,
            &[1024, 2048, 4096, 8192, 16384],
            32,
            enforce_zero_alloc,
        )
    }
}

#[allow(clippy::too_many_arguments)]
fn build_report_full(
    sizes: &[usize],
    edit_sizes: &[usize],
    edits: usize,
    dyn_sizes: &[usize],
    dyn_updates: usize,
    batch_sizes: &[usize],
    batches: usize,
    batch_size: usize,
    cfg_sizes: &[usize],
    cfg_steps: usize,
    lifecycle_sizes: &[usize],
    lifecycle_steps: usize,
    enforce_zero_alloc: bool,
) -> Value {
    let scaling = run_scaling_grid(sizes);
    let edit_repair = run_edit_repair_grid(edit_sizes, edits);
    let controls = run_adversarial_controls(enforce_zero_alloc);
    let family_a = run_hopcroft_family_grid(
        "aliased_bursty_k16",
        sizes,
        build_aliased_bursty_k16,
        enforce_zero_alloc,
    );
    let family_b = run_hopcroft_family_grid(
        "deep_chain_splitter",
        sizes,
        build_deep_chain_splitter,
        enforce_zero_alloc,
    );
    let dynamic_rows = run_dynamic_transition_grid(dyn_sizes, dyn_updates, enforce_zero_alloc);
    let batched_rows =
        run_batched_dynamic_grid(batch_sizes, batches, batch_size, enforce_zero_alloc);
    let cfg_rows = run_cfg_heterogeneous_grid(cfg_sizes, cfg_steps, enforce_zero_alloc);
    let lifecycle_rows =
        run_cfg_lifecycle_grid(lifecycle_sizes, lifecycle_steps, enforce_zero_alloc);

    let all_controls_passed = controls.iter().all(|c| c.passed);
    let hopcroft_zero_alloc = family_a
        .iter()
        .chain(family_b.iter())
        .all(|r| r.radix_allocs == 0 && r.hopcroft_allocs == 0);
    let dynamic_zero_alloc = dynamic_rows.iter().all(|r| r.dyn_max_allocs == 0);
    let batched_dynamic_zero_alloc = batched_rows.iter().all(|r| r.dyn_max_allocs == 0);
    let cfg_zero_alloc = cfg_rows.iter().all(|r| r.dyn_max_allocs == 0);
    let lifecycle_zero_alloc = lifecycle_rows.iter().all(|r| r.dyn_max_allocs == 0);
    let all_zero_alloc = scaling
        .iter()
        .all(|r| r.refine_allocs == 0 && r.steady_check_allocs == 0)
        && edit_repair.iter().all(|r| r.steady_zero_alloc)
        && hopcroft_zero_alloc
        && dynamic_zero_alloc
        && batched_dynamic_zero_alloc
        && cfg_zero_alloc
        && lifecycle_zero_alloc;
    let hopcroft_oracle_matched = family_a
        .iter()
        .chain(family_b.iter())
        .all(|r| r.oracle_matched);
    let dynamic_oracle_matched = dynamic_rows.iter().all(|r| r.all_oracle_matched);
    let batched_dynamic_oracle_matched = batched_rows.iter().all(|r| r.all_oracle_matched);
    let cfg_oracle_matched = cfg_rows.iter().all(|r| r.all_oracle_matched);
    let lifecycle_oracle_matched = lifecycle_rows.iter().all(|r| r.all_oracle_matched);
    let all_agree = scaling.iter().all(|r| r.kernel_agree)
        && edit_repair.iter().all(|r| r.all_oracle_matched)
        && hopcroft_oracle_matched
        && dynamic_oracle_matched
        && batched_dynamic_oracle_matched
        && cfg_oracle_matched
        && lifecycle_oracle_matched;
    let family_b_crossover_n = family_b
        .iter()
        .find(|r| r.hopcroft_ops.saturating_mul(5) < r.radix_ops)
        .map(|r| r.n);
    let family_b_tail_beats_5x = family_b
        .iter()
        .filter(|r| r.n >= 128)
        .all(|r| r.hopcroft_ops.saturating_mul(5) < r.radix_ops);
    let dynamic_crossover_n = dynamic_rows
        .iter()
        .find(|r| r.dyn_ops_total.saturating_mul(2) < r.scratch_hopcroft_ops_total)
        .map(|r| r.n);
    let dynamic_tail_beats_2x = dynamic_rows
        .iter()
        .filter(|r| r.n >= 256)
        .all(|r| r.dyn_ops_total.saturating_mul(2) < r.scratch_hopcroft_ops_total);
    let batched_max_n = batched_rows.iter().map(|r| r.n).max().unwrap_or(0);
    let batched_dynamic_tail_beats_5x = if batched_max_n >= 1024 {
        batched_rows
            .iter()
            .filter(|r| r.n >= 1024)
            .all(|r| r.dyn_ops_total.saturating_mul(5) < r.scratch_hopcroft_ops_total)
    } else {
        batched_rows
            .iter()
            .filter(|r| r.n >= 256)
            .all(|r| r.dyn_ops_total.saturating_mul(2) < r.scratch_hopcroft_ops_total)
    };
    let cfg_tail_beats_5x = cfg_rows
        .iter()
        .filter(|r| r.n_final >= 1024)
        .all(|r| r.dyn_ops_total.saturating_mul(5) < r.scratch_hopcroft_ops_total);
    let lifecycle_tail_beats_5x = lifecycle_rows
        .iter()
        .filter(|r| r.n_peak >= 1024)
        .all(|r| r.dyn_ops_total.saturating_mul(5) < r.scratch_hopcroft_ops_total);
    let crossover_n = scaling
        .iter()
        .find(|r| r.refiner_ops < r.bfs_ops)
        .map(|r| r.n);
    let edit_crossover_n = edit_repair
        .iter()
        .find(|r| r.check_ops_total + r.repair_ops_total < r.scratch_bfs_ops_total)
        .map(|r| r.n);

    let scaling_json: Vec<Value> = scaling
        .iter()
        .map(|r| {
            json!({
                "n": r.n,
                "true_classes": r.true_classes,
                "depth1_classes": r.depth1_classes,
                "refiner_ops": r.refiner_ops,
                "refiner_passes": r.refiner_passes,
                "bfs_ops": r.bfs_ops,
                "refiner_ns": r.refiner_ns,
                "bfs_ns": r.bfs_ns,
                "ratio_bps": r.ratio_bps,
                "refine_allocs": r.refine_allocs,
                "steady_check_allocs": r.steady_check_allocs,
                "kernel_agree": r.kernel_agree,
            })
        })
        .collect();

    let edit_json: Vec<Value> = edit_repair
        .iter()
        .map(|r| {
            json!({
                "n": r.n,
                "edits": r.edits,
                "invalidated_count": r.invalidated_count,
                "check_ops_total": r.check_ops_total,
                "repair_ops_total": r.repair_ops_total,
                "scratch_bfs_ops_total": r.scratch_bfs_ops_total,
                "amortized_bps": r.amortized_bps,
                "steady_zero_alloc": r.steady_zero_alloc,
                "all_oracle_matched": r.all_oracle_matched,
            })
        })
        .collect();

    let controls_json: Vec<Value> = controls
        .iter()
        .map(|c| {
            json!({
                "name": c.name,
                "passed": c.passed,
                "detail": c.detail,
            })
        })
        .collect();

    let ok = all_controls_passed
        && (!enforce_zero_alloc || all_zero_alloc)
        && all_agree
        && family_b_tail_beats_5x
        && dynamic_tail_beats_2x
        && batched_dynamic_tail_beats_5x
        && cfg_tail_beats_5x
        && lifecycle_tail_beats_5x;

    json!({
        "ok": ok,
        "claim_scope": "HYP-B1 and Finding B-4 behavioral quotient refinement benchmark across finite Moore instances: C=3 aliased Moore scaling/edit repair, |C|=8 RadixWorkspace vs HopcroftWorkspace across aliased_bursty_k16 (Family A) and deep_chain_splitter (Family B), |C|=8 single-edge dynamic transition updates (N<=1024), |C|=8 batched adaptive multi-edge updates (N<=4096), |C|=8 heterogeneous CFG state-slot growth with interleaved batched edge edits (N_final<=8192), and |C|=8 closed-subcarrier CFG lifecycle compaction with non-closed tail refusal (N_peak<=16384).",
        "summary": {
            "sizes": sizes,
            "edit_sizes": edit_sizes,
            "edits_per_size": edits,
            "dyn_sizes": dyn_sizes,
            "dyn_updates_per_size": dyn_updates,
            "batched_sizes": batch_sizes,
            "batches_per_size": batches,
            "batch_size": batch_size,
            "cfg_sizes": cfg_sizes,
            "cfg_steps_per_size": cfg_steps,
            "lifecycle_peak_sizes": lifecycle_sizes,
            "lifecycle_steps_per_size": lifecycle_steps,
            "all_controls_passed": all_controls_passed,
            "all_zero_alloc": all_zero_alloc,
            "all_oracle_matched": all_agree,
            "crossover_n": crossover_n,
            "edit_crossover_n": edit_crossover_n,
            "hopcroft_zero_alloc": hopcroft_zero_alloc,
            "hopcroft_oracle_matched": hopcroft_oracle_matched,
            "family_b_hopcroft_crossover_n": family_b_crossover_n,
            "dynamic_zero_alloc": dynamic_zero_alloc,
            "dynamic_oracle_matched": dynamic_oracle_matched,
            "dynamic_crossover_n": dynamic_crossover_n,
            "batched_dynamic_zero_alloc": batched_dynamic_zero_alloc,
            "batched_dynamic_oracle_matched": batched_dynamic_oracle_matched,
            "cfg_zero_alloc": cfg_zero_alloc,
            "cfg_oracle_matched": cfg_oracle_matched,
            "lifecycle_zero_alloc": lifecycle_zero_alloc,
            "lifecycle_oracle_matched": lifecycle_oracle_matched,
        },
        "scaling_grid": scaling_json,
        "edit_repair_grid": edit_json,
        "hopcroft_comparison": {
            "aliased_bursty_k16": hopcroft_rows_to_json(&family_a),
            "deep_chain_splitter": hopcroft_rows_to_json(&family_b),
            "all_zero_alloc": hopcroft_zero_alloc,
            "all_oracle_matched": hopcroft_oracle_matched,
            "family_b_hopcroft_crossover_n": family_b_crossover_n,
        },
        "dynamic_transition_updates": dynamic_rows_to_json(&dynamic_rows),
        "batched_dynamic_updates": batched_dynamic_rows_to_json(&batched_rows),
        "cfg_heterogeneous_updates": cfg_heterogeneous_rows_to_json(&cfg_rows),
        "cfg_lifecycle_16k_updates": cfg_lifecycle_rows_to_json(&lifecycle_rows),
        "controls": controls_json,
    })
}

fn main() {
    let mut json_mode = false;
    let mut quick_mode = false;
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "--json" => json_mode = true,
            "--quick" => quick_mode = true,
            "-h" | "--help" => {
                println!(
                    "Usage: bench_behavioral_quotient [--quick] [--json] [-h|--help]"
                );
                return;
            }
            other => {
                eprintln!("Unknown argument: {other}");
                eprintln!(
                    "Usage: bench_behavioral_quotient [--quick] [--json] [-h|--help]"
                );
                std::process::exit(2);
            }
        }
    }

    let (sizes, edit_sizes, edits) = if quick_mode {
        (&[16usize, 32, 64, 128][..], &[16usize, 32, 64][..], 8usize)
    } else {
        (
            &[16usize, 32, 64, 128, 256, 512, 1024][..],
            &[16usize, 32, 64, 128, 256][..],
            16usize,
        )
    };

    let report = build_report(sizes, edit_sizes, edits);
    if json_mode {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).expect("serialize report")
        );
    } else {
        let sum = &report["summary"];
        println!(
            "HYP-B1 / Finding B-4 behavioral quotient benchmark: ok={} zero_alloc={} oracle_agree={} crossover_n={} edit_crossover_n={} dynamic_crossover_n={}",
            report["ok"],
            sum["all_zero_alloc"],
            sum["all_oracle_matched"],
            sum["crossover_n"],
            sum["edit_crossover_n"],
            sum["dynamic_crossover_n"],
        );
        if let Some(arr) = report["scaling_grid"].as_array() {
            for r in arr {
                println!(
                    "  scale N={:<4} k={:<3} (d1={:<2}) passes={} ref_ops={:<6} bfs_ops={:<9} ratio_bps={:<5} ref_ns={} bfs_ns={}",
                    r["n"],
                    r["true_classes"],
                    r["depth1_classes"],
                    r["refiner_passes"],
                    r["refiner_ops"],
                    r["bfs_ops"],
                    r["ratio_bps"],
                    r["refiner_ns"],
                    r["bfs_ns"],
                );
            }
        }
        if let Some(arr) = report["edit_repair_grid"].as_array() {
            for r in arr {
                println!(
                    "  edit  N={:<4} edits={} inv={:<2} chk_ops={:<6} rep_ops={:<7} bfs_ops={:<8} amort_bps={:<5} zero_alloc={}",
                    r["n"],
                    r["edits"],
                    r["invalidated_count"],
                    r["check_ops_total"],
                    r["repair_ops_total"],
                    r["scratch_bfs_ops_total"],
                    r["amortized_bps"],
                    r["steady_zero_alloc"],
                );
            }
        }
        for key in ["aliased_bursty_k16", "deep_chain_splitter"] {
            if let Some(arr) = report["hopcroft_comparison"][key].as_array() {
                for r in arr {
                    println!(
                        "  hopcroft[{key}] N={:<4} k={:<4} radix_ops={:<8} hop_ops={:<6} ratio_bps={:<5} allocs=({},{})",
                        r["n"],
                        r["true_classes"],
                        r["radix_ops"],
                        r["hopcroft_ops"],
                        r["ratio_bps"],
                        r["radix_allocs"],
                        r["hopcroft_allocs"],
                    );
                }
            }
        }
        if let Some(arr) = report["dynamic_transition_updates"].as_array() {
            for r in arr {
                println!(
                    "  dyn   N={:<4} upd={} tiers=({},{},{}) dyn_ops={:<7} hop_ops={:<9} ratio_bps={:<5} max_alloc={} oracle={}",
                    r["n"],
                    r["updates"],
                    r["tier0_count"],
                    r["tier1_count"],
                    r["tier2_count"],
                    r["dyn_ops_total"],
                    r["scratch_hopcroft_ops_total"],
                    r["ratio_bps"],
                    r["dyn_max_allocs"],
                    r["all_oracle_matched"],
                );
            }
        }
        if let Some(arr) = report["batched_dynamic_updates"].as_array() {
            for r in arr {
                println!(
                    "  batch N={:<4} b={}x{} tiers=({},{},{},{}) dyn_ops={:<7} hop_ops={:<9} ratio_bps={:<5} max_alloc={} oracle={}",
                    r["n"],
                    r["batches"],
                    r["batch_size"],
                    r["tier0_count"],
                    r["tier1_count"],
                    r["tier2_count"],
                    r["tier3_direct_count"],
                    r["dyn_ops_total"],
                    r["scratch_hopcroft_ops_total"],
                    r["ratio_bps"],
                    r["dyn_max_allocs"],
                    r["all_oracle_matched"],
                );
            }
        }
        if let Some(arr) = report["cfg_heterogeneous_updates"].as_array() {
            for r in arr {
                println!(
                    "  cfg   N={}->{} (+{}) steps={} tiers=({},{},{},{}) dyn_ops={:<7} hop_ops={:<9} ratio_bps={:<5} max_alloc={} oracle={}",
                    r["n_init"],
                    r["n_final"],
                    r["added_states"],
                    r["steps"],
                    r["tier0_count"],
                    r["tier1_count"],
                    r["tier2_count"],
                    r["tier3_direct_count"],
                    r["dyn_ops_total"],
                    r["scratch_hopcroft_ops_total"],
                    r["ratio_bps"],
                    r["dyn_max_allocs"],
                    r["all_oracle_matched"],
                );
            }
        }
        if let Some(arr) = report["cfg_lifecycle_16k_updates"].as_array() {
            for r in arr {
                println!(
                    "  lcycle N={}->peak {}->{} (+{}/-{}, shrink={}) steps={} tiers=({},{},{},{}) dyn_ops={:<7} hop_ops={:<9} ratio_bps={:<5} max_alloc={} oracle={}",
                    r["n_init"],
                    r["n_peak"],
                    r["n_final"],
                    r["added_states"],
                    r["compacted_states"],
                    r["shrink_steps"],
                    r["steps"],
                    r["tier0_count"],
                    r["tier1_count"],
                    r["tier2_count"],
                    r["tier3_direct_count"],
                    r["dyn_ops_total"],
                    r["scratch_hopcroft_ops_total"],
                    r["ratio_bps"],
                    r["dyn_max_allocs"],
                    r["all_oracle_matched"],
                );
            }
        }
        if let Some(arr) = report["controls"].as_array() {
            for c in arr {
                println!("  [{}] {} ({})", if c["passed"].as_bool() == Some(true) { "PASS" } else { "FAIL" }, c["name"], c["detail"]);
            }
        }
    }

    if report["ok"].as_bool() != Some(true) {
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quick_grid_matches_kernel_and_controls() {
        // Multi-threaded `libtest` coordinator/worker threads allocate on the shared process
        // heap while tests execute; strict single-threaded zero-allocation enforcement runs
        // in the CLI executable verified by `tests/test_bench_behavioral_quotient.rs`.
        let report = build_report_with_alloc_enforcement(&[16, 32, 64], &[16, 32], 6, false);
        assert_eq!(report["ok"].as_bool(), Some(true));
        assert_eq!(report["summary"]["all_controls_passed"].as_bool(), Some(true));
        assert_eq!(report["summary"]["all_oracle_matched"].as_bool(), Some(true));
    }

    #[test]
    fn small_adversarial_random_moore_instances_match_kernel() {
        let _guard = ALLOC_TEST_LOCK.lock().expect("alloc lock");
        // Test 20 pseudo-random non-regular Moore instances to guard against
        // assumptions specific to `build_aliased_moore`.
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next_u64 = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for trial in 0..20 {
            let n = 5 + (trial % 15);
            let c = 1 + (trial % 4);
            let mut obs = Vec::with_capacity(n);
            for _ in 0..n {
                obs.push(next_u64() % 3);
            }
            let mut act = vec![vec![0usize; n]; c];
            for row in &mut act {
                for cell in row {
                    *cell = (next_u64() as usize) % n;
                }
            }
            let m = Moore::new(act.clone(), obs.clone()).expect("valid random moore");
            let (k_part, k_classes, _) = kernel_partition_and_count(&m);
            let (b_part, b_classes, _) = product_bfs_partition(&act, &obs);
            let mut ws = RefinementWorkspace::new(n, c);
            let (r_classes, _) = ws.refine_in_place(&act, &obs);
            let mut hws = HopcroftWorkspace::with_capacity(n, c, 3);
            let (h_classes, _) = hws.refine_in_place(&act, &obs);
            assert_eq!(r_classes, k_classes, "trial={trial} r vs k");
            assert_eq!(h_classes, k_classes, "trial={trial} h vs k");
            assert_eq!(b_classes, k_classes, "trial={trial} b vs k");
            assert!(partitions_equivalent(ws.classes(), &k_part), "trial={trial} partition r vs k");
            assert!(partitions_equivalent(hws.classes(), &k_part), "trial={trial} partition h vs k");
            assert!(partitions_equivalent(&b_part, &k_part), "trial={trial} partition b vs k");
        }
    }

    #[test]
    fn hopcroft_edge_cases_and_workspace_reuse_match_kernel() {
        let mut hws = HopcroftWorkspace::with_capacity(64, 8, 16);

        // 0. Empty state set (`n = 0`) and zero-context Moore machine (`c = 0`)
        let (k0, _) = hws.refine_in_place(&vec![vec![]; 2], &[]);
        assert_eq!(k0, 0);
        assert!(hws.classes().is_empty());

        let act_c0: Vec<Vec<usize>> = Vec::new();
        let obs_c0 = vec![10u64, 20, 10, 30];
        let m_c0 = Moore::new(act_c0.clone(), obs_c0.clone()).expect("c=0 moore");
        let (k_part_c0, k_c0, _) = kernel_partition_and_count(&m_c0);
        let (h_c0, _) = hws.refine_in_place(&act_c0, &obs_c0);
        assert_eq!(h_c0, k_c0);
        assert!(partitions_equivalent(hws.classes(), &k_part_c0));

        // 1. Single-state Moore machine
        let act1 = vec![vec![0]; 3];
        let obs1 = vec![7u64];
        let (k1, _) = hws.refine_in_place(&act1, &obs1);
        assert_eq!(k1, 1);
        assert_eq!(hws.classes(), &[0]);

        // 2. Uniform observations (all equivalent)
        let act_u = vec![vec![1, 2, 0, 3], vec![2, 0, 3, 1]];
        let obs_u = vec![42u64; 4];
        let (ku, _) = hws.refine_in_place(&act_u, &obs_u);
        assert_eq!(ku, 1);
        assert_eq!(hws.classes(), &[0, 0, 0, 0]);

        // 3. Discrete observations (already singletons)
        let (kd, _) = hws.refine_in_place(&act_u, &[10, 20, 30, 40]);
        assert_eq!(kd, 4);
        assert!(partitions_equivalent(hws.classes(), &[0, 1, 2, 3]));

        // 4. Reuse same workspace on Family A (k=16) and Family B (n=32)
        for (act, obs) in [
            build_aliased_bursty_k16(64, 99),
            build_deep_chain_splitter(32, 99),
        ] {
            let m = Moore::new(act.clone(), obs.clone()).unwrap();
            let (k_part, k_classes, _) = kernel_partition_and_count(&m);
            let (h_classes, _) = hws.refine_in_place(&act, &obs);
            assert_eq!(h_classes, k_classes);
            assert!(partitions_equivalent(hws.classes(), &k_part));
        }
    }

    #[test]
    fn non_canonical_and_stale_k_partitions_are_repaired_safely() {
        let act = vec![vec![0, 0, 2, 2]];
        let obs = vec![10, 10, 20, 20];
        let mut ws = RefinementWorkspace::new(4, 1);

        // Wrong slice length rejected cleanly by `check_congruence_in_place`.
        assert!(!ws.check_congruence_in_place(&act, &obs, &[0, 0, 1]).0);

        // Non-canonical class ID (`2 >= k = 2`) passes congruence, yet must trigger canonical repair
        // rather than reading stale quotient entries or panicking on `q_act[*][0] = 2`.
        let mut non_canon = vec![0usize, 0, 2, 2];
        let (repaired, new_k, _, _) = ws.verify_or_repair_quotient_in_place(&act, &obs, &mut non_canon, 2);
        assert!(repaired);
        assert_eq!(new_k, 2);
        assert!(non_canon.iter().all(|&c| c < 2));
        assert!(partitions_equivalent(&non_canon, &[0, 0, 1, 1]));

        // Empty class ID (`distinct = 2 != stale k = 3`) must fall back cleanly to `new_k = 2`.
        let mut stale_k = vec![0usize, 0, 1, 1];
        let (repaired2, new_k2, _, _) = ws.verify_or_repair_quotient_in_place(&act, &obs, &mut stale_k, 3);
        assert!(repaired2);
        assert_eq!(new_k2, 2);
        assert!(partitions_equivalent(&stale_k, &[0, 0, 1, 1]));
    }

    #[test]
    fn dynamic_hopcroft_randomized_edit_and_readout_fuzz_matches_kernel() {
        let mut seed = 0x517c_c1b7_2722_0a95u64;
        let mut next_u64 = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };

        let mut saw_tier0 = false;
        let mut saw_tier1 = false;
        let mut saw_tier2 = false;

        // 1. Randomized mixed transition + observation edits across varied sizes & contexts (`c = 0..=4`).
        let mut dyn_ws = DynamicHopcroftWorkspace::with_capacity(40, 4);
        let mut hop_ws = HopcroftWorkspace::with_capacity(40, 4, 40);

        for trial in 0..24 {
            let n = 4 + (trial % 25);
            let c = trial % 5; // includes c = 0 edge case!
            let mut obs: Vec<u64> = (0..n).map(|_| next_u64() % 3).collect();
            let mut act: Vec<Vec<usize>> = (0..c)
                .map(|_| (0..n).map(|_| (next_u64() as usize) % n).collect())
                .collect();

            let (init_k, _) = dyn_ws.init_from_moore(&act, &obs);
            let init_moore = Moore::new(act.clone(), obs.clone()).expect("valid initial");
            let (init_kernel, init_kernel_k, _) = kernel_partition_and_count(&init_moore);
            assert_eq!(init_k, init_kernel_k);
            assert!(partitions_equivalent(dyn_ws.classes(), &init_kernel));

            for step in 0..48 {
                let (tier, dyn_k, _) = if c == 0 || (step % 5 == 0) {
                    let u = (next_u64() as usize) % n;
                    let new_obs = next_u64() % 4;
                    obs[u] = new_obs;
                    dyn_ws.update_observation(u, new_obs)
                } else {
                    let u = (next_u64() as usize) % n;
                    let ctx0 = (next_u64() as usize) % c;
                    let new_tgt = (next_u64() as usize) % n;
                    act[ctx0][u] = new_tgt;
                    dyn_ws.update_transition(u, ctx0, new_tgt)
                };

                match tier {
                    DynamicUpdateTier::WithinClassO1 => saw_tier0 = true,
                    DynamicUpdateTier::AcyclicConeSig => saw_tier1 = true,
                    DynamicUpdateTier::ReducedSuperNodeHopcroft
                    | DynamicUpdateTier::DirectFullHopcroft => saw_tier2 = true,
                }

                let m = Moore::new(act.clone(), obs.clone()).expect("valid updated");
                let (k_part, k_classes, _) = kernel_partition_and_count(&m);
                let (h_classes, _) = hop_ws.refine_prefix_in_place(n, c, &act, &obs);

                assert_eq!(
                    dyn_k, k_classes,
                    "trial={trial} step={step} tier={tier:?}: k mismatch"
                );
                assert_eq!(h_classes, k_classes);
                assert!(
                    partitions_equivalent(dyn_ws.classes(), &k_part),
                    "trial={trial} step={step} tier={tier:?}: classes mismatch"
                );
                assert!(
                    partitions_equivalent(dyn_ws.canonical_classes(), &k_part),
                    "trial={trial} step={step}: canonical_classes mismatch"
                );
            }
        }

        // 2. Explicit DAG cone vs self-loop cycle discrimination (`n = 6, c = 2`):
        // Acyclic chain 0 -> 1 -> 2 -> 3 (self-loop ONLY at disconnected node 5), update at 2 -> Tier 1;
        // then add self-loop at 2 -> Tier 2.
        let mut obs_dag = vec![0, 0, 0, 1, 2, 0];
        let mut act_dag = vec![vec![1, 2, 3, 3, 4, 5], vec![1, 2, 3, 3, 4, 5]];
        let mut ws_small = DynamicHopcroftWorkspace::with_capacity(6, 2);
        let _ = ws_small.init_from_moore(&act_dag, &obs_dag);
        act_dag[0][2] = 4;
        let (t1, k1, _) = ws_small.update_transition(2, 0, 4);
        assert_eq!(t1, DynamicUpdateTier::AcyclicConeSig);
        assert!(partitions_equivalent(
            ws_small.classes(),
            &kernel_partition_and_count(&Moore::new(act_dag.clone(), obs_dag.clone()).unwrap()).0
        ));
        assert_eq!(k1, ws_small.num_classes());

        act_dag[1][2] = 2;
        let (t2, k2, _) = ws_small.update_transition(2, 1, 2);
        assert_eq!(t2, DynamicUpdateTier::ReducedSuperNodeHopcroft);
        assert!(partitions_equivalent(
            ws_small.classes(),
            &kernel_partition_and_count(&Moore::new(act_dag.clone(), obs_dag.clone()).unwrap()).0
        ));
        assert_eq!(k2, ws_small.num_classes());

        // Observation change merging a singleton into an existing class.
        obs_dag[4] = 1;
        let (_, k3, _) = ws_small.update_observation(4, 1);
        assert_eq!(
            k3,
            kernel_partition_and_count(&Moore::new(act_dag, obs_dag).unwrap()).1
        );

        assert!(saw_tier0 && saw_tier1 && saw_tier2);
    }

    #[test]
    fn batched_adaptive_random_fuzz_and_threshold_branches_match_kernel() {
        let mut seed = 0x243f_6a88_85a3_08d3u64;
        let mut next_u64 = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };

        let mut saw_tier0 = false;
        let mut saw_tier1 = false;
        let mut saw_tier2 = false;
        let mut saw_tier3 = false;

        let mut dyn_ws = DynamicHopcroftWorkspace::with_capacity(40, 4);
        let mut hop_ws = HopcroftWorkspace::with_capacity(40, 4, 40);
        let mut batch = Vec::with_capacity(6);

        for trial in 0..24 {
            let n = 6 + (trial % 31);
            let c = 1 + (trial % 4);
            let obs: Vec<u64> = (0..n).map(|_| next_u64() % 3).collect();
            let mut act: Vec<Vec<usize>> = (0..c)
                .map(|_| (0..n).map(|_| (next_u64() as usize) % n).collect())
                .collect();

            let (init_k, _) = dyn_ws.init_from_moore(&act, &obs);
            let init_m = Moore::new(act.clone(), obs.clone()).expect("valid initial");
            let (init_kernel, init_kernel_k, _) = kernel_partition_and_count(&init_m);
            assert_eq!(init_k, init_kernel_k);
            assert!(partitions_equivalent(dyn_ws.classes(), &init_kernel));

            for step in 0..32 {
                batch.clear();
                let batch_len = 1 + (step % 6);
                // Intentionally include duplicate states/edges on some steps to stress deduplication.
                let dup_state = (next_u64() as usize) % n;
                let dup_ctx = (next_u64() as usize) % c;
                for j in 0..batch_len {
                    let (u, ctx0) = if j < 2 && step % 4 == 0 {
                        (dup_state, (dup_ctx + (j % c)) % c)
                    } else {
                        ((next_u64() as usize) % n, (next_u64() as usize) % c)
                    };
                    let new_tgt = (next_u64() as usize) % n;
                    act[ctx0][u] = new_tgt;
                    batch.push((u, ctx0, new_tgt));
                }

                let (tier, dyn_k, _) = dyn_ws.update_transitions_batch_adaptive(&batch);
                match tier {
                    DynamicUpdateTier::WithinClassO1 => saw_tier0 = true,
                    DynamicUpdateTier::AcyclicConeSig => saw_tier1 = true,
                    DynamicUpdateTier::ReducedSuperNodeHopcroft => saw_tier2 = true,
                    DynamicUpdateTier::DirectFullHopcroft => saw_tier3 = true,
                }

                let m = Moore::new(act.clone(), obs.clone()).expect("valid batched moore");
                let (k_part, k_classes, _) = kernel_partition_and_count(&m);
                let (h_classes, _) = hop_ws.refine_prefix_in_place(n, c, &act, &obs);

                assert_eq!(dyn_k, k_classes, "trial={trial} step={step} tier={tier:?}");
                assert_eq!(h_classes, k_classes);
                assert!(partitions_equivalent(dyn_ws.classes(), &k_part));
                assert!(partitions_equivalent(dyn_ws.canonical_classes(), &k_part));
            }
        }

        // Explicitly witness partial-cycle Tier 2 (below threshold) vs Tier 3 (above threshold)
        // on n = 40, c = 2:
        // - Cycle of length 4 at 0..4 with 6 exterior classes (2 * (4 + 6) = 20 <= 40) -> Tier 2.
        // - Cycle of length 16 at 0..16 with 8 exterior classes (2 * (16 + 8) = 48 > 40) -> Tier 3.
        let n_small = 40usize;
        let mut act2 = vec![vec![0usize; n_small], vec![0usize; n_small]];
        let mut obs2 = vec![0u64; n_small];
        for x in 0..4 {
            act2[0][x] = (x + 1) % 4;
            act2[1][x] = (x + 1) % 4;
            obs2[x] = (x % 2) as u64;
        }
        for x in 4..n_small {
            act2[0][x] = x;
            act2[1][x] = x;
            obs2[x] = 10 + ((x - 4) % 6) as u64;
        }
        let _ = dyn_ws.init_from_moore(&act2, &obs2);
        act2[0][0] = 2;
        let (t2_below, k_below, _) = dyn_ws.update_transitions_batch_adaptive(&[(0, 0, 2)]);
        assert_eq!(t2_below, DynamicUpdateTier::ReducedSuperNodeHopcroft);
        assert_eq!(
            k_below,
            kernel_partition_and_count(&Moore::new(act2.clone(), obs2.clone()).unwrap()).1
        );

        // Also check empty batch leaves partition & k unchanged cleanly.
        let (t_empty, k_empty, _) = dyn_ws.update_transitions_batch_adaptive(&[]);
        assert_eq!(t_empty, DynamicUpdateTier::WithinClassO1);
        assert_eq!(k_empty, k_below);

        // Above-threshold partial cycle (`cone_len = 16, num_ext = 8, 2 * (16 + 8) = 48 > 40`).
        for x in 0..16 {
            act2[0][x] = (x + 1) % 16;
            act2[1][x] = (x + 3) % 16;
            obs2[x] = (x % 4) as u64;
        }
        for x in 16..n_small {
            act2[0][x] = x;
            act2[1][x] = x;
            obs2[x] = 50 + ((x - 16) % 8) as u64;
        }
        let _ = dyn_ws.init_from_moore(&act2, &obs2);
        act2[1][0] = 5;
        let (t3_above, k_above, _) = dyn_ws.update_transitions_batch_adaptive(&[(0, 1, 5)]);
        assert_eq!(t3_above, DynamicUpdateTier::DirectFullHopcroft);
        let m_above = Moore::new(act2, obs2).unwrap();
        let (part_above, k_above_kern, _) = kernel_partition_and_count(&m_above);
        assert_eq!(k_above, k_above_kern);
        assert!(partitions_equivalent(dyn_ws.classes(), &part_above));

        assert!(saw_tier0 && saw_tier1 && saw_tier2 && saw_tier3);
    }

    #[test]
    fn closed_carrier_growth_and_interleaved_batch_fuzz_matches_kernel() {
        let _guard = ALLOC_TEST_LOCK.lock().expect("alloc lock");
        let mut state = 0x51a7_c0de_f00d_beefu64;
        let mut next_u64 = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };

        let mut dyn_ws = DynamicHopcroftWorkspace::with_capacity(64, 4);
        let mut hop_ws = HopcroftWorkspace::with_capacity(64, 4, 16);
        let mut batch = Vec::new();
        let mut saw_tier0 = false;
        let mut saw_tier1 = false;
        let mut saw_tier2 = false;
        let mut saw_tier3 = false;

        for trial in 0..20usize {
            let n0 = 6 + (trial % 10);
            let c = 1 + (trial % 4);
            let mut obs: Vec<u64> = (0..n0).map(|_| next_u64() % 4).collect();
            let mut act: Vec<Vec<usize>> = (0..c)
                .map(|_| (0..n0).map(|_| (next_u64() as usize) % n0).collect())
                .collect();

            let (init_k, _) = dyn_ws.init_from_moore(&act, &obs);
            let init_m = Moore::new(act.clone(), obs.clone()).expect("valid initial grow moore");
            let (init_part, init_kk, _) = kernel_partition_and_count(&init_m);
            assert_eq!(init_k, init_kk);
            assert!(partitions_equivalent(dyn_ws.classes(), &init_part));

            for step in 0..10usize {
                let cur_n = obs.len();
                let room = 64 - cur_n;
                let delta = if step % 3 != 2 && room > 0 {
                    (1 + ((next_u64() as usize) % 6)).min(room)
                } else {
                    0
                };
                let new_n = cur_n + delta;

                let mut ext_act = vec![vec![0usize; delta]; c];
                let mut ext_obs = Vec::with_capacity(delta);
                if delta > 0 {
                    // First fresh state clones state 0 (preserving sink-like/existing class merge
                    // frequency when closed), remaining fresh states point anywhere in `0..new_n`.
                    for j in 0..delta {
                        if j == 0 && step % 2 == 0 {
                            ext_obs.push(obs[0]);
                            for c_idx in 0..c {
                                ext_act[c_idx][0] = act[c_idx][0];
                            }
                        } else {
                            ext_obs.push(next_u64() % 5);
                            for act_row in &mut ext_act {
                                act_row[j] = (next_u64() as usize) % new_n;
                            }
                        }
                    }
                    obs.extend_from_slice(&ext_obs);
                    for c_idx in 0..c {
                        act[c_idx].extend_from_slice(&ext_act[c_idx]);
                    }
                }

                batch.clear();
                let edit_cnt = if delta > 0 && step % 4 == 0 {
                    0
                } else {
                    1 + (step % 5)
                };
                let dup_u = (next_u64() as usize) % new_n;
                let dup_c = (next_u64() as usize) % c;
                for j in 0..edit_cnt {
                    let (u, ctx0) = if j == 1 && step % 3 == 1 {
                        (dup_u, dup_c)
                    } else {
                        ((next_u64() as usize) % new_n, (next_u64() as usize) % c)
                    };
                    let new_tgt = if delta > 0 && j == 0 && new_n > cur_n {
                        cur_n + ((next_u64() as usize) % delta)
                    } else {
                        (next_u64() as usize) % new_n
                    };
                    act[ctx0][u] = new_tgt;
                    batch.push((u, ctx0, new_tgt));
                }

                let (tier, dyn_k, _) = if delta > 0 && batch.is_empty() {
                    dyn_ws.extend_states_adaptive(&ext_act, &ext_obs)
                } else {
                    dyn_ws.extend_and_update_batch_adaptive(&ext_act, &ext_obs, &batch)
                };
                match tier {
                    DynamicUpdateTier::WithinClassO1 => saw_tier0 = true,
                    DynamicUpdateTier::AcyclicConeSig => saw_tier1 = true,
                    DynamicUpdateTier::ReducedSuperNodeHopcroft => saw_tier2 = true,
                    DynamicUpdateTier::DirectFullHopcroft => saw_tier3 = true,
                }

                let m = Moore::new(act.clone(), obs.clone()).expect("valid post-grow moore");
                let (k_part, k_cnt, _) = kernel_partition_and_count(&m);
                let (h_cnt, _) = hop_ws.refine_prefix_in_place(new_n, c, &act, &obs);
                assert_eq!(dyn_k, k_cnt, "trial={trial} step={step} tier={tier:?}");
                assert_eq!(h_cnt, k_cnt);
                assert!(partitions_equivalent(dyn_ws.classes(), &k_part));
                assert!(partitions_equivalent(dyn_ws.canonical_classes(), &k_part));

                if step % 3 == 2 {
                    let u_obs = (next_u64() as usize) % new_n;
                    let new_o = next_u64() % 5;
                    obs[u_obs] = new_o;
                    let (_, obs_k, _) = dyn_ws.update_observation(u_obs, new_o);
                    let m2 = Moore::new(act.clone(), obs.clone()).expect("valid obs moore");
                    let (k2_part, k2_cnt, _) = kernel_partition_and_count(&m2);
                    assert_eq!(obs_k, k2_cnt);
                    assert!(partitions_equivalent(dyn_ws.classes(), &k2_part));
                }
            }
        }

        // Explicitly verify post-growth Tier 0/1/2/3 transitions on a modular 24 -> 28 -> 32 fixture.
        let mut g_obs = vec![0u64; 24];
        let mut g_act = vec![vec![0usize; 24]; 2];
        for s in 0..4usize {
            g_obs[s] = 10 + s as u64;
            g_act[0][s] = s;
            g_act[1][s] = s;
        }
        for x in 4..24usize {
            g_obs[x] = 20;
            g_act[0][x] = x % 2;
            g_act[1][x] = (x + 1) % 2;
        }
        let _ = dyn_ws.init_from_moore(&g_act, &g_obs);
        // Growth 24 -> 28 (`Tier 1`: acyclic nodes including clone of sink 0 and distinct DAG leaf).
        let ext1_obs = vec![10u64, 50, 51, 52];
        let ext1_act = vec![vec![0, 0, 25, 26], vec![0, 1, 2, 3]];
        let (gt1, gk1, _) = dyn_ws.extend_states_adaptive(&ext1_act, &ext1_obs);
        g_obs.extend_from_slice(&ext1_obs);
        g_act[0].extend_from_slice(&ext1_act[0]);
        g_act[1].extend_from_slice(&ext1_act[1]);
        assert_eq!(gt1, DynamicUpdateTier::AcyclicConeSig);
        assert_eq!(
            gk1,
            kernel_partition_and_count(&Moore::new(g_act.clone(), g_obs.clone()).unwrap()).1
        );
        // Post-growth `Tier 0` within-class swap (`24` merged into `0`'s existing class via
        // `freshState_merges_into_existing_class`; swapping `25`'s target `0 -> 24` is `O(1)`).
        assert_eq!(dyn_ws.classes()[24], dyn_ws.classes()[0]);
        g_act[0][25] = 24;
        let (gt0, gk0, _) =
            dyn_ws.extend_and_update_batch_adaptive(&[vec![], vec![]], &[], &[(25, 0, 24)]);
        assert_eq!(gt0, DynamicUpdateTier::WithinClassO1);
        assert_eq!(
            gk0,
            kernel_partition_and_count(&Moore::new(g_act.clone(), g_obs.clone()).unwrap()).1
        );
        // Post-growth `Tier 2` bounded small-cycle edit (`cone = 2`, `k <= 10`, `2*(2+10) <= 32`).
        let ext2_obs = vec![60u64, 61, 62, 63];
        let ext2_act = vec![vec![29, 28, 28, 29], vec![0, 1, 2, 3]];
        let _ = dyn_ws.extend_states_adaptive(&ext2_act, &ext2_obs);
        g_obs.extend_from_slice(&ext2_obs);
        g_act[0].extend_from_slice(&ext2_act[0]);
        g_act[1].extend_from_slice(&ext2_act[1]);
        g_act[1][28] = 2;
        let (gt2, gk2, _) = dyn_ws.update_transitions_batch_adaptive(&[(28, 1, 2)]);
        assert_eq!(gt2, DynamicUpdateTier::ReducedSuperNodeHopcroft);
        assert_eq!(
            gk2,
            kernel_partition_and_count(&Moore::new(g_act.clone(), g_obs.clone()).unwrap()).1
        );
        // Post-growth `Tier 3` (`DirectFullHopcroft`): link states `4..24` into a 20-cycle feeding `28`,
        // then edit `28` so `cone` covers `>= 22` states and `2*(22+k) > 32`.
        let mut cyc_batch = Vec::new();
        for (x, slot) in g_act[0].iter_mut().enumerate().take(23).skip(4) {
            *slot = x + 1;
            cyc_batch.push((x, 0, x + 1));
        }
        g_act[0][23] = 28;
        cyc_batch.push((23, 0, 28));
        let _ = dyn_ws.update_transitions_batch_adaptive(&cyc_batch);
        g_act[1][28] = 3;
        let (gt3, gk3, _) = dyn_ws.update_transitions_batch_adaptive(&[(28, 1, 3)]);
        assert_eq!(gt3, DynamicUpdateTier::DirectFullHopcroft);
        assert_eq!(
            gk3,
            kernel_partition_and_count(&Moore::new(g_act, g_obs).unwrap()).1
        );

        assert!(saw_tier1 && (saw_tier0 || saw_tier2 || saw_tier3));
    }

    #[test]
    fn closed_tail_shrink_and_regrow_fuzz_matches_kernel() {
        let mut state = 0x517c_c1b7_2722_0a95u64;
        let mut next_u64 = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };

        let mut dyn_ws = DynamicHopcroftWorkspace::with_capacity(64, 4);
        let mut hop_ws = HopcroftWorkspace::with_capacity(64, 4, 16);

        // 1. Targeted active-class ID relocation (`old_cls >= new_n`) during closed tail shrink.
        {
            let obs0 = vec![0u64, 1, 2, 3, 4, 5, 6, 7];
            let mut act0 = vec![vec![0usize; 8]; 2];
            for c_idx in 0..2 {
                for u in 0..8 {
                    act0[c_idx][u] = u;
                }
            }
            let _ = dyn_ws.init_from_moore(&act0, &obs0);
            // Force a free class ID < 8 by temporarily merging state 7 into 6's behavior, then grow 8 -> 12
            // so `free_ids` has IDs `< 8` underneath `8..12`? Instead grow 8 -> 12 with unique obs on `8..12`
            // (pops `8..12` class IDs), merge 7 into 6 via observation edit (pushes `< 8` class ID on top of
            // `free_ids`), then grow? Wait: better yet, directly make `< 8` allocate a class ID `>= 8`!
            // Re-init with `n = 8` identical sinks (1 active class `0`, `free_ids = [7..1]`).
            let flat_obs = vec![42u64; 8];
            let flat_act = vec![vec![0usize; 8]; 2];
            let _ = dyn_ws.init_from_moore(&flat_act, &flat_obs);
            // Push 7 distinct new states in `8..15` (`7` pops -> uses `free_ids` 1..=7!), so `< 8` free IDs
            // are exhausted and `free_ids` only holds `8..15`.
            let ext_obs: Vec<u64> = (100..107u64).collect();
            let ext_act = vec![vec![0usize; 7]; 2];
            let _ = dyn_ws.extend_states_adaptive(&ext_act, &ext_obs);
            let mut f_obs = flat_obs;
            f_obs.extend_from_slice(&ext_obs);
            let mut f_act = flat_act;
            for c_idx in 0..2 {
                f_act[c_idx].extend_from_slice(&ext_act[c_idx]);
            }
            // Now split state `1` in `0..8` by observation edit! Since `1..8` were consumed by `8..15`,
            // state `1` allocates a class ID `>= 8`!
            f_obs[1] = 999;
            let _ = dyn_ws.update_observation(1, 999);
            assert!(
                dyn_ws.active_classes[..dyn_ws.k].iter().any(|&cls| cls >= 8),
                "expected surviving prefix state to hold class ID >= 8 prior to shrink"
            );
            let (shrunk_tier, shrunk_k, _) = dyn_ws
                .shrink_closed_tail_adaptive(8)
                .expect("closed tail shrink with class relocation must succeed");
            assert_eq!(shrunk_tier, DynamicUpdateTier::WithinClassO1);
            assert_eq!(shrunk_k, 2);
            assert!(dyn_ws.active_classes[..dyn_ws.k].iter().all(|&cls| cls < 8));
            assert!(dyn_ws.free_ids[..dyn_ws.free_top].iter().all(|&id| id < 8));
            let m8 = Moore::new(
                f_act.iter().map(|r| r[..8].to_vec()).collect(),
                f_obs[..8].to_vec(),
            )
            .expect("valid shrunk prefix moore");
            let (k_part, k_cnt, _) = kernel_partition_and_count(&m8);
            assert_eq!(shrunk_k, k_cnt);
            assert!(partitions_equivalent(dyn_ws.classes(), &k_part));
            assert!(partitions_equivalent(dyn_ws.canonical_classes(), &k_part));

            // Subsequent regrow `8 -> 11` after relocation must continue matching kernel oracle.
            let reg_obs = vec![42u64, 555, 556];
            let reg_act = vec![vec![0usize, 0, 1]; 2];
            let (_, reg_k, _) = dyn_ws.extend_states_adaptive(&reg_act, &reg_obs);
            let mut r_obs = f_obs[..8].to_vec();
            r_obs.extend_from_slice(&reg_obs);
            let mut r_act: Vec<Vec<usize>> = f_act.iter().map(|r| r[..8].to_vec()).collect();
            for c_idx in 0..2 {
                r_act[c_idx].extend_from_slice(&reg_act[c_idx]);
            }
            let m11 = Moore::new(r_act, r_obs).expect("valid regrown moore");
            let (kr_part, kr_cnt, _) = kernel_partition_and_count(&m11);
            assert_eq!(reg_k, kr_cnt);
            assert!(partitions_equivalent(dyn_ws.classes(), &kr_part));
        }

        // 2. Multi-round randomized grow -> cross-boundary refusal -> isolate -> shrink -> regrow fuzz.
        for trial in 0..16usize {
            let n0 = 6 + (trial % 6);
            let c = 1 + (trial % 4);
            let mut obs: Vec<u64> = (0..n0).map(|_| next_u64() % 4).collect();
            let mut act: Vec<Vec<usize>> = (0..c)
                .map(|_| (0..n0).map(|_| (next_u64() as usize) % n0).collect())
                .collect();
            let _ = dyn_ws.init_from_moore(&act, &obs);

            for round in 0..6usize {
                let cur_n = obs.len();
                let delta = 2 + ((next_u64() as usize) % 6);
                if cur_n + delta > 64 {
                    break;
                }
                let new_n = cur_n + delta;
                let mut ext_obs = Vec::with_capacity(delta);
                let mut ext_act = vec![vec![0usize; delta]; c];
                for j in 0..delta {
                    if j == 0 && round % 2 == 0 {
                        ext_obs.push(obs[0]);
                        for c_idx in 0..c {
                            ext_act[c_idx][0] = act[c_idx][0];
                        }
                    } else {
                        ext_obs.push(next_u64() % 5);
                        for row in &mut ext_act {
                            row[j] = (next_u64() as usize) % new_n;
                        }
                    }
                }
                obs.extend_from_slice(&ext_obs);
                for c_idx in 0..c {
                    act[c_idx].extend_from_slice(&ext_act[c_idx]);
                }

                // Wire an explicit cross-boundary edge `0 -> new_n - 1` so shrinking to `cur_n` refuses.
                let leak_u = (next_u64() as usize) % cur_n;
                let leak_c = (next_u64() as usize) % c;
                let leak_tgt = cur_n + ((next_u64() as usize) % delta);
                act[leak_c][leak_u] = leak_tgt;
                let _ = dyn_ws.extend_and_update_batch_adaptive(
                    &ext_act,
                    &ext_obs,
                    &[(leak_u, leak_c, leak_tgt)],
                );

                let snap_k = dyn_ws.num_classes();
                let snap_canon = dyn_ws.canonical_classes().to_vec();
                let refused = dyn_ws.shrink_closed_tail_adaptive(cur_n);
                assert_eq!(
                    refused,
                    Err(ShrinkError::NonClosedTail {
                        pred: leak_u,
                        ctx: leak_c,
                        target: leak_tgt,
                        new_n: cur_n,
                    })
                );
                assert_eq!(dyn_ws.n, new_n);
                assert_eq!(dyn_ws.num_classes(), snap_k);
                assert_eq!(dyn_ws.canonical_classes(), snap_canon.as_slice());

                // Isolate `[cur_n, new_n)` by redirecting any prefix edge targeting `>= cur_n` back into `0..cur_n`.
                let mut isolate_edits = Vec::new();
                for c_idx in 0..c {
                    for u in 0..cur_n {
                        if act[c_idx][u] >= cur_n {
                            let safe_tgt = (next_u64() as usize) % cur_n;
                            act[c_idx][u] = safe_tgt;
                            isolate_edits.push((u, c_idx, safe_tgt));
                        }
                    }
                }
                let _ = dyn_ws.update_transitions_batch_adaptive(&isolate_edits);
                let (_, post_k, _) = dyn_ws
                    .shrink_closed_tail_adaptive(cur_n)
                    .expect("isolated tail must shrink cleanly");
                obs.truncate(cur_n);
                for row in &mut act {
                    row.truncate(cur_n);
                }

                assert!(dyn_ws.active_classes[..dyn_ws.k].iter().all(|&cls| cls < cur_n));
                assert!(dyn_ws.free_ids[..dyn_ws.free_top].iter().all(|&id| id < cur_n));
                let m = Moore::new(act.clone(), obs.clone()).expect("valid post-shrink moore");
                let (k_part, k_cnt, _) = kernel_partition_and_count(&m);
                let (h_cnt, _) = hop_ws.refine_prefix_in_place(cur_n, c, &act, &obs);
                assert_eq!(post_k, k_cnt);
                assert_eq!(h_cnt, k_cnt);
                assert!(partitions_equivalent(dyn_ws.classes(), &k_part));
                assert!(partitions_equivalent(dyn_ws.canonical_classes(), &k_part));
            }
        }
    }
}
