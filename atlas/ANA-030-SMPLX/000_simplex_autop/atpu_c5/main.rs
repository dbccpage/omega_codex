use omega_atpu_c5::{run, unhex, Client, ManualSpec, SerialTransport};
use omega_autop_s2 as s2;
use std::{fs, io::Write};
fn bounded(path: &str, max: u64) -> Result<String, String> {
    let meta = fs::metadata(path).map_err(|e| format!("{path}: {e}"))?;
    if !meta.is_file() || meta.len() > max {
        return Err(format!("{path}: file size/type limit"));
    }
    fs::read_to_string(path).map_err(|e| e.to_string())
}
fn write_new(path: &str, value: &impl serde::Serialize) -> Result<(), String> {
    let mut file = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)
        .map_err(|e| format!("{path}: {e}"))?;
    let data = serde_json::to_vec_pretty(value).map_err(|e| e.to_string())?;
    file.write_all(&data)
        .and_then(|_| file.write_all(b"\n"))
        .map_err(|e| e.to_string())
}
fn save_run(
    path: &str,
    operation: impl FnOnce() -> Result<run::RunReport, String>,
) -> Result<(), String> {
    // Reserve the destination before any USB activity. Never overwrite an earlier run.
    let mut file = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)
        .map_err(|e| format!("{path}: {e}"))?;
    let result = operation();
    let data = match &result {
        Ok(report) => serde_json::to_vec_pretty(report),
        Err(error) => serde_json::to_vec_pretty(&serde_json::json!({
            "schema":"omega.atpu.c5.setup-failure.v1", "error":error,
            "physical_acceptance":"pending", "note":"No completed run; no accepted observation evidence."})),
    }.map_err(|e| e.to_string())?;
    file.write_all(&data)
        .and_then(|_| file.write_all(b"\n"))
        .and_then(|_| file.sync_all())
        .map_err(|e| e.to_string())?;
    let report = result?;
    println!(
        "{}: {} bench trials; {}",
        report.status,
        report.trials.len(),
        path
    );
    if report.errors.is_empty() {
        Ok(())
    } else {
        Err("run failed; transcript retained".into())
    }
}
fn client(port: &str, identity: &str) -> Result<Client<SerialTransport>, String> {
    let v: serde_json::Value =
        serde_json::from_str(&bounded(identity, 4096)?).map_err(|e| e.to_string())?;
    if v["schema"] != "omega.atpu.c5.firmware-identity.v1"
        || v["wiring_revision"] != 1
        || v["target"] != "thumbv8m.main-none-eabihf"
    {
        return Err("firmware identity schema/target/wiring".into());
    }
    let fingerprint = unhex(
        v["fingerprint"]
            .as_str()
            .ok_or("missing firmware fingerprint")?,
    )?;
    let mut session = [0; 16];
    getrandom::fill(&mut session).map_err(|e| e.to_string())?;
    Client::new(SerialTransport::open(port)?, fingerprint, session)
}
fn main() {
    if let Err(e) = execute() {
        eprintln!("atpu-c5: {e}");
        std::process::exit(1);
    }
}
fn execute() -> Result<(), String> {
    let a: Vec<String> = std::env::args().skip(1).collect();
    match a.first().map(String::as_str) {
        Some("replay") if a.len()==2=> {
            let report:run::RunReport=serde_json::from_str(&bounded(&a[1],16*1024*1024)?).map_err(|e|e.to_string())?;
            println!("{}",serde_json::to_string_pretty(&run::replay(&report)?).unwrap());Ok(())
        },
        Some("bench") if a.len()==4=> {
            save_run(&a[3], || { let mut c=client(&a[1],&a[2])?; Ok(run::bench(&mut c)) })
        },
        Some("manual") if a.len()==8=> {
            // PORT IDENTITY SOURCE ENTRY INPUT SPEC OUTPUT. SPEC has no hidden chord.
            let source=bounded(&a[3],s2::MAX_SOURCE as u64)?;
            let input=bounded(&a[5],s2::MAX_BYTES as u64)?;
            let spec:ManualSpec=serde_json::from_str(&bounded(&a[6],8192)?).map_err(|e|e.to_string())?;
            let module=s2::compile(&source).map_err(|e|e.reason)?;
            let inv=s2::Invocation {entry:&a[4],input_json:&input,request_id:spec.invocation.request_id,fuel:spec.invocation.fuel};
            if s2::CapabilityContext::for_invocation(&module,inv)!=spec.invocation {return Err("spec differs from exact source/input/invocation".into());}
            save_run(&a[7], || run::manual(client(&a[1],&a[2])?,spec,&module,inv))
        },
        Some("spec") if a.len()==7=> {
            // SOURCE ENTRY INPUT REQUEST_ID FUEL OUTPUT. Canonical Board/Offer heading.
            let source=bounded(&a[1],s2::MAX_SOURCE as u64)?;let input=bounded(&a[3],s2::MAX_BYTES as u64)?;
            let m=s2::compile(&source).map_err(|e|e.reason)?;
            let inv=s2::Invocation {entry:&a[2],input_json:&input,request_id:a[4].parse().map_err(|_|"request ID")?,fuel:a[5].parse().map_err(|_|"fuel")?};
            let v:serde_json::Value=serde_json::from_str(&input).map_err(|e|e.to_string())?;
            let board=serde_json::from_value(v["b"].clone()).map_err(|e|format!("board heading: {e}"))?;
            let mut offers=Vec::new();for o in v["offers"].as_array().ok_or("offers array")? {
                offers.push(serde_json::from_value(serde_json::json!({"instrument":o["instrument"],"price":o["price"]})).map_err(|e|format!("offer: {e}"))?);
            }
            write_new(&a[6],&ManualSpec {board,offers,invocation:s2::CapabilityContext::for_invocation(&m,inv)})
        },
        _=>Err("usage: atpu-c5 bench PORT IDENTITY_JSON OUTPUT_JSON | manual PORT IDENTITY_JSON SOURCE ENTRY INPUT_JSON SPEC_JSON OUTPUT_JSON | spec SOURCE ENTRY INPUT_JSON REQUEST_ID FUEL OUTPUT_JSON | replay RUN_JSON".into()),
    }
}
