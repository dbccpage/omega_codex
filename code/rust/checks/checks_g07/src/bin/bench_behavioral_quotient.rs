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

#[derive(Clone, Copy, Debug, Default)]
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
        for c in 0..c_len {
            let px = &preds[c][x];
            let py = &preds[c][y];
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
                    for c_idx in 0..self.c {
                        ops.transition_evals += 2;
                        ops.pair_checks += 1;
                        if self.classes[act[c_idx][x]] != self.classes[act[c_idx][rep]] {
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

    /// Zero-allocation check whether `part` is a readout-respecting Moore congruence.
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

        for c_idx in 0..self.c {
            self.core.remap[..n].fill(usize::MAX);
            for (x, &cls) in part.iter().enumerate() {
                let tgt = act[c_idx][x];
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
        let ratio_bps = if bfs_total_ops == 0 {
            0
        } else {
            (refiner_total_ops * 10_000) / bfs_total_ops
        };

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
        let amortized_bps = if scratch_bfs_ops_total == 0 {
            0
        } else {
            (total_inc_ops * 10_000) / scratch_bfs_ops_total
        };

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

    results
}

fn build_report(sizes: &[usize], edit_sizes: &[usize], edits: usize) -> Value {
    build_report_with_alloc_enforcement(sizes, edit_sizes, edits, true)
}

fn build_report_with_alloc_enforcement(
    sizes: &[usize],
    edit_sizes: &[usize],
    edits: usize,
    enforce_zero_alloc: bool,
) -> Value {
    let scaling = run_scaling_grid(sizes);
    let edit_repair = run_edit_repair_grid(edit_sizes, edits);
    let controls = run_adversarial_controls(enforce_zero_alloc);

    let all_controls_passed = controls.iter().all(|c| c.passed);
    let all_zero_alloc = scaling
        .iter()
        .all(|r| r.refine_allocs == 0 && r.steady_check_allocs == 0)
        && edit_repair.iter().all(|r| r.steady_zero_alloc);
    let all_agree = scaling.iter().all(|r| r.kernel_agree)
        && edit_repair.iter().all(|r| r.all_oracle_matched);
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

    let ok = all_controls_passed && (!enforce_zero_alloc || all_zero_alloc) && all_agree;

    json!({
        "ok": ok,
        "claim_scope": "HYP-B1 and Finding B-4 behavioral quotient refinement benchmark across finite Moore instances; bounded to parameterized C=3 aliased Moore family.",
        "summary": {
            "sizes": sizes,
            "edit_sizes": edit_sizes,
            "edits_per_size": edits,
            "all_controls_passed": all_controls_passed,
            "all_zero_alloc": all_zero_alloc,
            "all_oracle_matched": all_agree,
            "crossover_n": crossover_n,
            "edit_crossover_n": edit_crossover_n,
        },
        "scaling_grid": scaling_json,
        "edit_repair_grid": edit_json,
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
            "HYP-B1 / Finding B-4 behavioral quotient benchmark: ok={} zero_alloc={} oracle_agree={} crossover_n={} edit_crossover_n={}",
            report["ok"],
            sum["all_zero_alloc"],
            sum["all_oracle_matched"],
            sum["crossover_n"],
            sum["edit_crossover_n"],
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
            assert_eq!(r_classes, k_classes, "trial={trial} r vs k");
            assert_eq!(b_classes, k_classes, "trial={trial} b vs k");
            assert!(partitions_equivalent(ws.classes(), &k_part), "trial={trial} partition r vs k");
            assert!(partitions_equivalent(&b_part, &k_part), "trial={trial} partition b vs k");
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
}
