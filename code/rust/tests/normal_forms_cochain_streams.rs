//! Seeded CDC streams through the sales cochains, the quantile rebalancer and
//! the BQNF repair batch, compared line for line (by SHA-256 of the full
//! trace) with the Python package run on the same streams.
//!
//! The stream generator (splitmix64-seeded LCG) and the trace format are
//! implemented identically in the Python reference script; the trace records
//! every call result or raised exception and the full table state after each
//! step (base_sales, both cochains, region_sales_cache with rowids, the CDC
//! log and both repair logs).
//!
//! Copied from omega_codex code/rust/checks/normal_forms/tests/cochain_streams.rs.
//! AuthorityEffect: None.
//!
//! The source drives these steps through `NormalFormsEvaluator`, which is not
//! copied here; each call is made on a `NormalFormsStore` with the function the
//! evaluator method delegates to, so the replayed trace is the same.

use theory_of_finite_qm::qm::normal_forms::cochain::bqnf_repair::RepairReport;
use theory_of_finite_qm::qm::normal_forms::cochain::pyval::float_repr;
use theory_of_finite_qm::qm::normal_forms::cochain::{
    apply_sales_cdc, compute_true_median, estimate_quantile, process_bqnf_incremental_repair,
    rebalance_quantile_cochain, verify_quantile_cochain_invariants, BucketSettings, CdcOptions, NormalFormsStore,
    PyError, RepairOptions, SalesCdcEvent,
};
use sha2::{Digest, Sha256};

/// (width, reverse, dynamic, trace lines, sha256) from the Python boundary scenarios.
const BOUNDARY_DIGESTS: &[(f64, bool, bool, usize, &str)] = &[
    (20.0, false, false, 673, "54065af9b5bc8dec47b9a636bce0596003d9fdc48107f33a49f0e763ebe263a8"),
    (20.0, false, true, 722, "1d192bb0900faa655e344a9f1e8edaa18c1a519fed4468d3732c3239f1c5cf44"),
    (20.0, true, false, 675, "ea3bb038da8234186541a2fb6b09c392005d9d573e2b6df2fdf8658069d2b2b2"),
    (20.0, true, true, 717, "1b5a2f6755361cdb2fe968f7b730dc728d21e3e4e1534e5793118356396712b8"),
    (0.1, false, false, 673, "9d6659d28afdde8ae00b0117d5d20a736add0885c106cfa659083f8b58494d5c"),
    (0.1, false, true, 722, "7695cdeca5143daa8162bafeeca3cda1dc995987a6b7dfa820b6a39286e4c5f4"),
    (0.1, true, false, 675, "81a1629c1800e2dfa34a91d8b7889d508bef2ed777ff9327ac02da204e093bf2"),
    (0.1, true, true, 717, "04fb2d8420ba576c1d9a4bf5250608bca3d43802abb82575a6f917632d173f2b"),
    (1e-14, false, false, 673, "66d9a1dfe6e4d3c1cd14edc5006fbc34e6140afad67f5ee4f2a574b9a018e823"),
    (1e-14, false, true, 722, "d962e785014ca54337c46b72f3d40abae94c3cb9f303d59a9128401787488c4a"),
    (1e-14, true, false, 675, "ff537cf2541bee52f17cf16af05f9b4bde391e606ad160b5c98898b8242831b8"),
    (1e-14, true, true, 717, "4e95a09a6b5dace4793fbcaf96cbd2b69fce9fdfb4ef9457207e264d7acc2431"),
];

/// (seed, trace lines, raised exceptions, sha256) for 60-step mixed streams.
const STREAM_DIGESTS: &[(u64, usize, usize, &str)] = &[
    (0, 4507, 4, "c5aea5a5b27df9fe4e4505e778994ea9709bb83a2a60dc186b1aa21d2ed43e58"),
    (1, 4339, 1, "f1e320549df53b6fed5c2e44020f930d9957886e5590436c38dda3b91bccac96"),
    (2, 4753, 2, "5d111ba51e3e8d007d24aed13f012a12133b483fc429219ea2e7e6b9dd785439"),
    (3, 3478, 2, "03aec97cd476c19fb95b68b07b6a33382b5aae23e4bc830b749f1cbedf1742e5"),
    (4, 3730, 3, "a2f118fa4d19920feae2ee9478c80e41b34cb2891ef6f1c3a310ff7e4a22cb15"),
    (5, 3844, 1, "27c539601357849969b221e5b13fbed271f6d932cacfff9bc754d3ad7e678ec1"),
    (6, 4816, 2, "1a500e4c2877d8fb29da74ddba4e3bcba47823f310b271550944dc4c7f7889cd"),
    (7, 4569, 1, "8f59f2cf91f35b18c25a60452d79ed75927ec65d3ba00ba1303a6bb0e802cd94"),
    (8, 4326, 2, "a4eee9d107896caa42893391b37a1dc1bd126a386f73de38b755fffc0968733d"),
    (9, 4652, 2, "27300332a4e932e44d284c6f9b62347d2880e29870f6c699fba772f2ca3701de"),
    (10, 5401, 2, "898493a7e58a8dda40fca5ed0545d3142f620f4882ee2feaea765e226d251c27"),
    (11, 4623, 7, "e808b66f41c58dfd7719be0f6644cee97df04862f760f5a0d0d1fdba7ba09989"),
    (12, 4373, 4, "0fc735d128b37c2a2360a7b0469822b77360df600e250f5ab4b65de1ae499394"),
    (13, 5066, 2, "34db72b0f480d3614e92d7ecc5ae5cd3b3fc2336a51db9b40caaf32e05530e87"),
    (14, 4528, 2, "6d7a82186ba50e4a7f1aef28687bf0527cc99a7daf10f2a964ed47f46c295fa2"),
    (15, 5582, 4, "c4e32bc881492ea9b096e20e9d77498574ca1c9fcd61ac17d76b61e2cda950f8"),
    (16, 5370, 1, "321a53c0682617813f84e28b3f010edac6f05ad49f5e34647d9a0e9836f79563"),
    (17, 4632, 2, "e289880f262db1f907d5c3867a17e970f6d5b2b791e1805ec740af0453ac4af4"),
    (18, 5307, 1, "6386820cf484e4e74b6749f67fa5930ff1500257fa77e4b36276ab31d267bdbe"),
    (19, 4481, 1, "cb1e69b0efb33f43e3626d8f4c4af500a4e14d9f7923fd968941b1caaf742cee"),
    (20, 5419, 1, "599891f75ae10719c6a329abee1618358c10e23f9bb3502b819bdfd473be3abd"),
    (21, 3208, 2, "c2317b5f1c4abc46b8c828975e7d156fefef02e599d6734217ce66fafae6ddd2"),
    (22, 4487, 4, "72b58877113e1b998431397e517a94017a225375f549409369a6c812e90ce435"),
    (23, 4041, 2, "9214e794fbc97256b08caa7b85642e910c1fedc257513918b46f9c6d4e1e86d7"),
    (24, 5114, 1, "21ce3f22426700ad6a67b455b0adc7051f8a9fcc49a594a26e326239125b2474"),
    (25, 4115, 3, "be1cb10b53d2ca3eb3b62d5cba312afe7b8c126ad89aab9c3b9a3b08f341078c"),
    (26, 6786, 2, "83897dcd8aacef0ebb43c9509e9e6ce6d7fbd7f5cda1cb168d1eb6399033c974"),
    (27, 4956, 0, "84e70950d3ddf656af6fe56c9d6b857930ab9b9c25949b3a308a2c563c187fc6"),
    (28, 4787, 1, "4980ab8660e01cca2787f050bc510200f72f1bcf5fe0d5ee2bfbc82ae6c76ea4"),
    (29, 4252, 1, "9c49336bc4a42cec7163adec815981452eda113cd9c4f488ab342f0150b7484d"),
    (30, 4289, 2, "9ee42fd4ac504c299715fc36bc3f66fde44b2ca2b18e03518796e4b039563218"),
    (31, 4005, 2, "e1d838a296a1226b372f817b0a703ebfc5980f3320e6a83459e43285f805ef65"),
    (32, 4588, 2, "e0ddbefded7c4c3b9bf897a8c45bd839914d066d17e5dbd7aa2af3e9db2b166a"),
    (33, 5047, 1, "ddeb85a40c52187e5b71b0f5550ffcc57556229788e9b8db4b846bf0f8d2c528"),
    (34, 5337, 2, "1c580a2a56cb1a142ba63defdbc3609736c9bc5c28f61c082cc68ddbf9f4f425"),
    (35, 5002, 6, "adc1f172552afea596f3f1723d40b6bf67981ec0220fc8d49ebaf09899c77d39"),
    (36, 5364, 1, "670e6cc27f48ce79e31d36519782a69d1362fdcc1d90a8ea0d8d0d5fc5b67b8c"),
    (37, 3539, 3, "1a0e2a047feaf6aada1dcc8989d5ee1aceb0c7aa6a0232f2d8d3384a93871446"),
    (38, 3859, 5, "fed5f1af98ae9e97fd00f5b18611d9f78dd0c686e0785308794b39698ad9d61b"),
    (39, 4044, 1, "3ff9f02a27d98a3d9b7235cbc7fad65f5bf303b7c3b81a9b72ee8b8749986003"),
];

/// (seed, trace lines, raised exceptions, sha256) for 60-step skewed streams with dynamic buckets.
const STRESS_DIGESTS: &[(u64, usize, usize, &str)] = &[
    (100, 5565, 3, "abc6b96954c1a7f472dea14d2f58e7f5fc1fb6c67a8b7361ff78d675766c1722"),
    (101, 4681, 1, "5f63fc440af019e3b1e671ace440313ac49ff2b74b3d00f58d67cf4d31151149"),
    (102, 5039, 1, "c950aa0411b609e443430427c030d2074d142ed26bf29469765f4acdeb873bfa"),
    (103, 3486, 2, "fee8b96856376250977d5537db7f65734fc8e97f27cc44c1093c9e809aa4faf0"),
    (104, 5184, 1, "f51665c8cb69deb05598917a1add062a60a343675b407e5ed44fe9104ca494b3"),
    (105, 4640, 2, "ae0ab22d4f34690a64147c6cfbe2e633cc8b025fe2e70113318da78bb0121599"),
    (106, 4731, 3, "4bd50b63a019cf9a962a6bb0b05df8d0f1dfcb56f488457bde11cd42c5ea3ac1"),
    (107, 4233, 2, "1695c2f92ffccb572e40a4bd3e6a51065ee529dca9f35f7ac649510ab83a7512"),
    (108, 4577, 2, "868c463620afb44c99cf9a53f3bf814dcb27462dd64487f0212001d5ec4d3da0"),
    (109, 4523, 0, "627945d4e866d7db869a45f82e95bc4f7536801e005a7e73e691ceae243f6cde"),
    (110, 3943, 1, "6d0df4f5d5923877b98fe4576750de40b461da708b1ea3487eaa7f0322708cec"),
    (111, 4588, 6, "011958077d0e6493227b347a8fed89a1dc9368c08ee5daa4bf185588ece4ae9f"),
    (112, 4728, 2, "ad94b64c9b5d2b18d5111ad952abf10bbdbe85351cedeccc2603feb4356ec363"),
    (113, 4392, 3, "960346bd94b85f8970c7da1a64899b69e89a6ff90e8d3b21f71c0b3a5e022ef2"),
    (114, 5143, 1, "066381f418d61dfffb9d0670b7d0c8e67084e45aad5991dcda595ce214ace405"),
    (115, 4629, 3, "fb8dfe9a2f82b00d49a4f3e45428f2521ced4a07b3924c00377f354aba1219e0"),
    (116, 5248, 0, "36c766393aa9a4f37db0dc5e6db7e7f2b99c3ebde31698fc1810038b2de413c0"),
    (117, 5429, 1, "4d1860325f4ca84bc689149e2552fc963e83b768ae78cc62d949f01e28819629"),
    (118, 5064, 2, "94aa82d5b2632a9356955cbe87906041a89f9bb88f37d89bba454ce6e4a0b08c"),
    (119, 4567, 6, "8ba39643267b524c2b96377a9dffa7fdaa61393ca3afb7fb537b9eed693d88ea"),
];

fn fmt(v: Option<f64>) -> String {
    v.map_or_else(|| "None".to_string(), float_repr)
}

fn opt_s(v: &Option<String>) -> String {
    v.clone().unwrap_or_else(|| "None".to_string())
}

fn b(v: bool) -> &'static str {
    if v {
        "1"
    } else {
        "0"
    }
}

fn py_bool(v: bool) -> &'static str {
    if v {
        "True"
    } else {
        "False"
    }
}

fn dump(ev: &NormalFormsStore, out: &mut Vec<String>) {
    let s = ev;
    for (key, r) in &s.base_sales {
        out.push(format!("B|{key}|{}|{}", r.region, float_repr(r.amount)));
    }
    for ((region, amount), f) in &s.region_extremum_cochain {
        out.push(format!("E|{region}|{}|{f}", float_repr(amount.get())));
    }
    let mut q: Vec<_> = s.region_quantile_cochain.iter().collect();
    q.sort_by(|x, y| {
        x.region
            .cmp(&y.region)
            .then(x.lower_bound.partial_cmp(&y.lower_bound).unwrap())
            .then(x.bucket_id.cmp(&y.bucket_id))
    });
    for r in q {
        out.push(format!(
            "Q|{}|{}|{}|{}|{}",
            r.region,
            r.bucket_id,
            float_repr(r.lower_bound),
            float_repr(r.upper_bound),
            r.count
        ));
    }
    for r in &s.region_sales_cache {
        out.push(format!(
            "C|{}|{}|{}|{}|{}|{}|{}",
            r.rowid,
            r.region,
            float_repr(r.total_sales),
            r.sale_count,
            fmt(r.min_amount),
            fmt(r.max_amount),
            fmt(r.median_amount)
        ));
    }
    for r in &s.sales_cdc_log {
        out.push(format!(
            "L|{}|{}|{}|{}|{}|{}|{}|{}",
            r.cdc_id,
            r.op_type,
            r.sale_id,
            opt_s(&r.old_region),
            opt_s(&r.new_region),
            fmt(r.old_amount),
            fmt(r.new_amount),
            b(r.processed)
        ));
    }
    for r in &s.extrema_repair_log {
        out.push(format!(
            "X|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
            r.repair_id,
            r.region,
            r.op_type,
            fmt(r.affected_amount),
            b(r.is_destructive),
            b(r.cochain_available),
            r.terminal_route,
            fmt(r.old_min),
            fmt(r.new_min),
            fmt(r.old_max),
            fmt(r.new_max),
            b(r.recomputation_fallback_executed)
        ));
    }
    for r in &s.quantile_repair_log {
        out.push(format!(
            "M|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
            r.repair_id,
            r.region,
            r.op_type,
            fmt(r.affected_amount),
            fmt(r.estimated_median),
            fmt(r.true_median),
            fmt(r.error_delta),
            fmt(r.tolerance),
            b(r.within_tolerance),
            r.terminal_route,
            b(r.recomputation_fallback_executed)
        ));
    }
}

fn rep(d: &RepairReport) -> String {
    let mut parts = vec![
        d.terminal.clone(),
        d.events_processed.to_string(),
        py_bool(d.verified_consistent).to_string(),
        opt_s(&d.error),
    ];
    parts.push(match &d.deltas_applied {
        None => "None".into(),
        Some(m) => m.iter().map(|(k, v)| format!("{k}:{}:{}", float_repr(v.amount), v.count)).collect::<Vec<_>>().join(";"),
    });
    parts.push(d.cached_state.iter().map(|(k, v)| format!("{k}:{}:{}", float_repr(v.0), v.1)).collect::<Vec<_>>().join(";"));
    parts.push(d.cached_extrema.iter().map(|(k, v)| format!("{k}:{}:{}", fmt(v.0), fmt(v.1))).collect::<Vec<_>>().join(";"));
    parts.push(d.cached_medians.iter().map(|(k, v)| format!("{k}:{}", fmt(*v))).collect::<Vec<_>>().join(";"));
    for c in [d.extrema_repairs, d.fallback_recomputations, d.quantile_repairs, d.quantile_fallback_recomputations] {
        parts.push(c.to_string());
    }
    format!("P|{}", parts.join("|"))
}

fn attempt<T>(out: &mut Vec<String>, r: Result<T, PyError>) -> Option<T> {
    match r {
        Ok(v) => Some(v),
        Err(e) => {
            out.push(format!("ERR|{}|{}", e.kind.name(), e.message));
            None
        }
    }
}

fn digest(lines: &[String]) -> String {
    let h = Sha256::digest(lines.join("\n").as_bytes());
    h.iter().map(|x| format!("{x:02x}")).collect()
}

fn check(label: &str, lines: &[String], want_len: usize, want_digest: &str) {
    let got = digest(lines);
    if got != want_digest || lines.len() != want_len {
        let path = std::env::temp_dir().join(format!("cochain_trace_{label}.txt"));
        std::fs::write(&path, lines.join("\n")).unwrap();
        panic!("{label}: trace differs from Python ({} lines, want {want_len}); written to {}", lines.len(), path.display());
    }
}

fn boundary_scenario(width: f64, reverse: bool, dynamic: bool) -> Vec<String> {
    let mut out = Vec::new();
    let mut values = Vec::new();
    for bnd in [-width, 0.0, width / 2.0, width] {
        values.extend([bnd.next_down(), bnd, bnd.next_up()]);
    }
    if reverse {
        values.reverse();
    }
    let options = CdcOptions {
        maintain_cochain: true,
        dynamic_buckets: dynamic,
        buckets: BucketSettings { bucket_width: width, split_threshold: 2, merge_threshold: 1, min_bucket_width: width / 8.0 },
    };
    let mut ev = NormalFormsStore::new();
    for (key, value) in values.iter().enumerate() {
        let r = apply_sales_cdc(&mut ev, &SalesCdcEvent::insert(key as i64, "North", *value), &options);
        if let Some(r) = attempt(&mut out, r) {
            out.push(format!("R|{}|{}", r.splits_executed, r.merges_executed));
        }
        dump(&ev, &mut out);
    }
    let order: Vec<usize> = (0..values.len()).step_by(2).chain((1..values.len()).step_by(2)).collect();
    for key in order {
        let r = apply_sales_cdc(&mut ev, &SalesCdcEvent::delete(key as i64), &options);
        if let Some(r) = attempt(&mut out, r) {
            out.push(format!("R|{}|{}", r.splits_executed, r.merges_executed));
        }
        dump(&ev, &mut out);
    }
    out
}

struct Gen(u64);

impl Gen {
    fn new(seed: u64) -> Self {
        let mut z = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        Gen(z ^ (z >> 31))
    }
    fn n(&mut self, m: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % m
    }
}

fn stream(seed: u64, steps: usize) -> Vec<String> {
    let mut g = Gen::new(seed);
    let mut out = Vec::new();
    let widths = [10.0, 20.0, 0.1, 1.0, 2.5];
    let width = widths[g.n(5) as usize];
    let min_w = width / [1.0, 2.0, 4.0, 8.0, 16.0][g.n(5) as usize];
    let mut split = 2 + g.n(7) as i64;
    let mut merge = g.n(split as u64) as i64;
    let mut dynamic = g.n(2) == 1;
    let mut maintain = g.n(6) != 0;
    let all_regions = ["North", "South", "East"];
    let regions: Vec<&str> = all_regions[..1 + g.n(3) as usize].to_vec();
    let stress = seed >= 100;
    if stress {
        dynamic = true;
        maintain = true;
        split = 2 + g.n(3) as i64;
        merge = g.n(split as u64) as i64;
    }
    let settings = BucketSettings { bucket_width: width, split_threshold: split, merge_threshold: merge, min_bucket_width: min_w };
    let options = CdcOptions { maintain_cochain: maintain, dynamic_buckets: dynamic, buckets: settings };
    out.push(format!(
        "S|{}|{}|{split}|{merge}|{}|{}|{}",
        float_repr(width),
        float_repr(min_w),
        py_bool(dynamic),
        py_bool(maintain),
        regions.len()
    ));
    let skew = seed % 2 == 1;
    let amount = |g: &mut Gen| -> f64 {
        let k = g.n(1000);
        let kind = g.n(10);
        if stress {
            return (k % 64) as f64 * width / 64.0 + (k % 2) as f64 * width;
        }
        if skew && kind < 7 {
            return (k % 6) as f64 * width / 32.0 + (k % 3) as f64 * width;
        }
        if kind < 6 {
            return (k as f64 - 300.0) * 0.25;
        }
        if kind < 8 {
            return k as f64 * width / 7.0;
        }
        if kind == 8 {
            let bnd = ((k % 20) as f64 - 10.0) * width;
            return if g.n(2) != 0 { bnd.next_up() } else { bnd.next_down() };
        }
        (k % 50) as f64
    };
    let mut ev = NormalFormsStore::new();
    let mut live: Vec<i64> = Vec::new();
    let mut next_id: i64 = 1;
    let repair = |g: &mut Gen, ev: &mut NormalFormsStore, out: &mut Vec<String>| {
        let use_cochain = g.n(4) != 0;
        let track = g.n(2) == 0;
        let tol = [0.0, 1.0, 15.0, 1e9][g.n(4) as usize];
        out.push(format!("O|repair|{}|{}|{}", py_bool(use_cochain), py_bool(track), float_repr(tol)));
        let r = process_bqnf_incremental_repair(ev, &RepairOptions {
            use_cochain,
            track_quantiles: track,
            quantile_tolerance: tol,
        });
        if let Some(r) = attempt(out, r) {
            out.push(rep(&r));
        }
    };
    for _ in 0..steps {
        let r = g.n(100);
        if r < 45 || live.is_empty() {
            let sid = next_id;
            next_id += 1;
            let reg = regions[g.n(regions.len() as u64) as usize];
            let a = amount(&mut g);
            out.push(format!("O|INSERT|{sid}|{reg}|{}", float_repr(a)));
            let res = apply_sales_cdc(&mut ev, &SalesCdcEvent::insert(sid, reg, a), &options);
            if let Some(res) = attempt(&mut out, res) {
                out.push(format!("R|{}|{}", res.splits_executed, res.merges_executed));
            }
            if ev.base_sales.contains_key(&sid) {
                live.push(sid);
            }
        } else if r < 65 {
            let sid = live.remove(g.n(live.len() as u64) as usize);
            out.push(format!("O|DELETE|{sid}"));
            let res = apply_sales_cdc(&mut ev, &SalesCdcEvent::delete(sid), &options);
            if let Some(res) = attempt(&mut out, res) {
                out.push(format!("R|{}|{}", res.splits_executed, res.merges_executed));
            }
        } else if r < 85 {
            let sid = live[g.n(live.len() as u64) as usize];
            let reg = regions[g.n(regions.len() as u64) as usize];
            let a = amount(&mut g);
            out.push(format!("O|UPDATE|{sid}|{reg}|{}", float_repr(a)));
            let res = apply_sales_cdc(&mut ev, &SalesCdcEvent::update(sid, reg, a), &options);
            if let Some(res) = attempt(&mut out, res) {
                out.push(format!("R|{}|{}", res.splits_executed, res.merges_executed));
            }
        } else if r < 89 {
            let sid = next_id + 1000;
            out.push(format!("O|DELETE|{sid}"));
            let res = apply_sales_cdc(&mut ev, &SalesCdcEvent::delete(sid), &options);
            attempt(&mut out, res);
        } else if r < 95 {
            repair(&mut g, &mut ev, &mut out);
        } else {
            let reg = regions[g.n(regions.len() as u64) as usize];
            out.push(format!("O|rebalance|{reg}"));
            let res = rebalance_quantile_cochain(&mut ev, reg, &settings);
            if let Some(res) = attempt(&mut out, res) {
                out.push(format!(
                    "RB|{}|{}|{}|{}|{}",
                    res.region, res.splits_executed, res.merges_executed, res.active_bucket_count, res.total_mass
                ));
            }
        }
        dump(&ev, &mut out);
    }
    repair(&mut g, &mut ev, &mut out);
    let (ok, inv) = verify_quantile_cochain_invariants(&ev, None);
    out.push(format!("V|{}|{}", py_bool(ok), inv.join("#")));
    for reg in &regions {
        for q in [0.0, 0.25, 0.5, 0.9, 1.0] {
            out.push(format!("QE|{reg}|{}|{}", float_repr(q), fmt(estimate_quantile(&ev, reg, q))));
        }
        out.push(format!("MED|{reg}|{}", fmt(compute_true_median(&ev, reg))));
    }
    dump(&ev, &mut out);
    out
}

#[test]
fn quantile_boundary_scenarios_match_python_traces() {
    assert_eq!(BOUNDARY_DIGESTS.len(), 12);
    for &(width, reverse, dynamic, len, want) in BOUNDARY_DIGESTS {
        let lines = boundary_scenario(width, reverse, dynamic);
        assert!(lines.iter().all(|l| !l.starts_with("ERR")), "boundary scenario raised");
        check(&format!("boundary_{width}_{reverse}_{dynamic}"), &lines, len, want);
    }
}

#[test]
fn mixed_cdc_streams_match_python_traces() {
    for &(seed, len, errs, want) in STREAM_DIGESTS {
        let lines = stream(seed, 60);
        assert_eq!(lines.iter().filter(|l| l.starts_with("ERR")).count(), errs, "seed {seed}");
        check(&format!("stream_{seed}"), &lines, len, want);
    }
}

#[test]
fn skewed_dynamic_streams_match_python_traces() {
    let mut splits = 0;
    for &(seed, len, errs, want) in STRESS_DIGESTS {
        let lines = stream(seed, 60);
        assert_eq!(lines.iter().filter(|l| l.starts_with("ERR")).count(), errs, "seed {seed}");
        splits += lines.iter().filter(|l| l.starts_with("R|") && !l.starts_with("R|0|")).count();
        check(&format!("stress_{seed}"), &lines, len, want);
    }
    assert!(splits > 50, "stress streams should exercise bucket splitting");
}
