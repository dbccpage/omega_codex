use crate::{
    circuit, hex, replay_traces, Client, DeviceCapability, ManualSpec, Sample, Trace, Transport,
};
use omega_atpu_c5_protocol as p;
use omega_autop_s1 as s1;
use omega_autop_s2 as s2;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Trial {
    pub edge_word: u8,
    pub label_word: u8,
    pub expected: u8,
    pub sample: Sample,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RunReport {
    pub schema: String,
    pub origin: String,
    pub kind: String,
    pub fingerprint: String,
    pub wiring_revision: u32,
    pub session: String,
    pub context: String,
    pub status: String,
    pub errors: Vec<String>,
    pub trials: Vec<Trial>,
    pub sample: Option<Sample>,
    pub receipt: Option<s2::Receipt>,
    pub live_verification: Option<s2::Verification>,
    pub traces: Vec<Trace>,
    pub physical_acceptance: String,
}
impl RunReport {
    fn initial<T: Transport>(c: &Client<T>, kind: &str) -> Self {
        Self {schema:"omega.atpu.c5.run.v1".into(),origin:c.origin().into(),kind:kind.into(),fingerprint:hex(&c.fingerprint()),
            wiring_revision:p::WIRING_REVISION,session:hex(&c.session()),context:hex(&c.context()),status:"failed".into(),
            errors:vec![],trials:vec![],sample:None,receipt:None,live_verification:None,traces:vec![],
            physical_acceptance:"pending; this record alone does not establish board identity or complete physical acceptance".into()}
    }
}
pub fn trial_order() -> Vec<(u8, u8)> {
    let base: Vec<_> = (0..32).flat_map(|h| (0..16).map(move |u| (h, u))).collect();
    let mut shuffled = base.clone();
    let mut seed = 0xc503_2026_1114_u64;
    for i in (1..shuffled.len()).rev() {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        shuffled.swap(i, ((seed >> 32) as usize) % (i + 1));
    }
    base.into_iter().chain(shuffled).collect()
}
pub fn bench<T: Transport>(client: &mut Client<T>) -> RunReport {
    let mut report = RunReport::initial(client, "bench");
    let run = (|| {
        client.hello()?;
        let ctx = crate::unhex(&s1::digest(
            format!(
                "C5 bench v1; wiring {}; canonical+LCG-shuffle; {}",
                p::WIRING_REVISION,
                s1::digest(circuit::NETLIST.replace("\r\n", "\n").as_bytes())
            )
            .as_bytes(),
        ))?;
        client.arm(p::Mode::Bench, 0, 0, ctx)?;
        for (h, u) in trial_order() {
            let expected = circuit::direct(h, u);
            let sample = client.bench(h, u)?;
            if sample.value != expected {
                report.errors.push(format!(
                    "h={h} u={u}: measured {} expected {expected}",
                    sample.value
                ));
            }
            report.trials.push(Trial {
                edge_word: h,
                label_word: u,
                expected,
                sample,
            });
        }
        Ok::<(), String>(())
    })();
    if let Err(e) = run {
        report.errors.push(e);
    }
    if let Err(e) = client.close() {
        report.errors.push(e);
    }
    if report.errors.is_empty() && report.trials.len() == 1024 {
        report.status = "bench_corpus_agrees".into();
    }
    report.context = hex(&client.context());
    report.traces = client.traces.clone();
    report
}
pub fn manual<T: Transport>(
    client: Client<T>,
    spec: ManualSpec,
    module: &s2::Module,
    inv: s2::Invocation<'_>,
) -> Result<RunReport, String> {
    let mut report = RunReport::initial(&client, "manual");
    let mut cap = DeviceCapability::new(client, spec)?;
    let run = (|| {
        cap.client.hello()?;
        let receipt = s2::invoke_with_capability(module, inv, Some(&mut cap))
            .map_err(|e| format!("AutoP {:?}: {}", e.kind, e.reason))?;
        // Real serialization/reparse path, before consulting the live ledger.
        let bytes = serde_json::to_vec(&receipt).map_err(|e| e.to_string())?;
        let saved: s2::Receipt = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
        report.receipt = Some(saved.clone());
        let result = s2::verify_with_capability(module, inv, &saved, Some(&cap))
            .map_err(|e| format!("verification: {}", e.reason))?;
        report.live_verification = Some(result);
        if result != s2::Verification::AnswerChecked {
            return Err(format!("no checked repair: {result:?}"));
        }
        Ok::<(), String>(())
    })();
    if let Err(e) = run {
        report.errors.push(e);
    }
    if let Some(e) = cap.fault.as_ref() {
        report.errors.push(e.clone());
    }
    if let Err(e) = cap.client.close() {
        report.errors.push(e);
    }
    if report.errors.is_empty() {
        report.status = "repair_checked_against_live_ledger".into();
    }
    report.context = hex(&cap.client.context());
    report.sample = cap.sample;
    report.traces = cap.client.traces.clone();
    Ok(report)
}
#[derive(Serialize)]
pub struct ReplayReport {
    pub status: &'static str,
    pub frames: usize,
    pub live_authority: bool,
    pub note: &'static str,
}
pub fn replay(report: &RunReport) -> Result<ReplayReport, String> {
    if report.schema != "omega.atpu.c5.run.v1" {
        return Err("run schema".into());
    }
    let frames = replay_traces(&report.traces)?;
    // This does not validate a receipt's physical origin or issue readings.
    Ok(ReplayReport {status:"RecordedReplay",frames,live_authority:false,
        note:"Recorded frame integrity/binding only; report labels and physical truth are not authenticated, and no live capability is reconstructed."})
}
