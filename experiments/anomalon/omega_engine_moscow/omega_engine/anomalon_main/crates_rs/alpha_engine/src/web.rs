//! A tiny local web view over the same engine (feature `web`). It serves one
//! page: paste a proposal, pick a reading, optionally name a licensing
//! authority, and watch the phases and refusals render. The page calls the
//! SAME `pipeline::run_proposal` the CLI uses — the model never leaves the
//! proposal slot. Blocking, single-threaded, zero JS frameworks.

use crate::pipeline::run_proposal;
use crate::proposer::{MockProposer, Proposer};
use tiny_http::{Header, Method, Response, Server};

const PAGE: &str = r#"<!doctype html><html><head><meta charset="utf-8">
<title>Alpha Engine demo</title>
<style>
 body{font:14px/1.5 system-ui,sans-serif;max-width:820px;margin:2rem auto;padding:0 1rem;color:#111}
 h1{font-size:1.3rem} textarea{width:100%;height:5rem;font:inherit}
 label{display:inline-block;margin:.4rem .8rem .4rem 0}
 button{font:inherit;padding:.4rem 1rem;cursor:pointer}
 pre{background:#f4f4f4;padding:1rem;overflow:auto;border-radius:6px}
 .refused{color:#a00;font-weight:600}.ok{color:#0a0;font-weight:600}
 small{color:#666}
</style></head><body>
<h1>Alpha Engine &mdash; proposal &rarr; evaluation &rarr; authorization</h1>
<p><small>AuthorityEffect: None. The proposer sits only in the proposal slot.
It cannot change a regime, break a tie, write CERTIFIED, or apply a delta
without a named license. Try a cosmic claim, a tie-break, a ternary form, or a
plain mark.</small></p>
<textarea id="t">does the seed prove the theory of everything?</textarea>
<div>
 <label>reading
  <select id="r"><option>L</option><option>F</option></select></label>
 <label>license authority <input id="lic" placeholder="(none)"></label>
 <button onclick="go()">Run through the phases</button>
</div>
<div id="verdict"></div>
<pre id="out">(transcript will appear here)</pre>
<script>
async function go(){
 const t=document.getElementById('t').value;
 const r=document.getElementById('r').value;
 const lic=document.getElementById('lic').value.trim();
 const url='/propose?reading='+encodeURIComponent(r)+(lic?'&license='+encodeURIComponent(lic):'');
 const res=await fetch(url,{method:'POST',body:t});
 const j=await res.json();
 const v=document.getElementById('verdict');
 const refused=(j.refusals||[]).length>0;
 const applied=j.phase_3_authorization&&j.phase_3_authorization.applied;
 v.innerHTML = refused? '<p class="refused">REFUSED: '+j.refusals.join(', ')+'</p>'
   : (applied? '<p class="ok">APPLIED under a license.</p>'
   : '<p>Recorded and evaluated; authorization withheld.</p>');
 document.getElementById('out').textContent=JSON.stringify(j,null,2);
}
go();
</script></body></html>"#;

/// Serve the demo until interrupted.
pub fn serve(addr: &str) -> Result<(), String> {
    let server = Server::http(addr).map_err(|e| e.to_string())?;
    println!("Alpha Engine demo on http://{addr}  (Ctrl+C to stop)");
    for mut request in server.incoming_requests() {
        let method = request.method().clone();
        let url = request.url().to_string();
        if method == Method::Get && (url == "/" || url.starts_with("/?")) {
            let header = Header::from_bytes(&b"Content-Type"[..], &b"text/html; charset=utf-8"[..])
                .expect("static header");
            let _ = request.respond(Response::from_string(PAGE).with_header(header));
            continue;
        }
        if method == Method::Post && url.starts_with("/propose") {
            let (reading, license) = parse_query(&url);
            let mut prompt = String::new();
            let _ = request.as_reader().read_to_string(&mut prompt);
            let raw = MockProposer.propose(&prompt);
            let body = match run_proposal(&reading, &MockProposer.name(), &raw, license.as_deref())
            {
                Ok(j) => j.to_python_json(),
                Err(e) => format!("{{\"error\":\"{e}\"}}"),
            };
            let header = Header::from_bytes(&b"Content-Type"[..], &b"application/json"[..])
                .expect("static header");
            let _ = request.respond(Response::from_string(body).with_header(header));
            continue;
        }
        let _ = request.respond(Response::from_string("not found").with_status_code(404));
    }
    Ok(())
}

/// Pull `reading` and `license` out of a `/propose?...` query string.
fn parse_query(url: &str) -> (String, Option<String>) {
    let mut reading = "L".to_string();
    let mut license: Option<String> = None;
    if let Some(q) = url.split_once('?').map(|x| x.1) {
        for pair in q.split('&') {
            if let Some((k, v)) = pair.split_once('=') {
                let value = percent_decode(v);
                match k {
                    "reading" => reading = value,
                    "license" if !value.is_empty() => license = Some(value),
                    _ => {}
                }
            }
        }
    }
    (reading, license)
}

/// Minimal percent-decoder for the two short query values we accept.
fn percent_decode(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'%' if i + 2 < bytes.len() => {
                let hi = (bytes[i + 1] as char).to_digit(16);
                let lo = (bytes[i + 2] as char).to_digit(16);
                if let (Some(h), Some(l)) = (hi, lo) {
                    out.push((h * 16 + l) as u8);
                    i += 3;
                    continue;
                }
                out.push(bytes[i]);
                i += 1;
            }
            b'+' => {
                out.push(b' ');
                i += 1;
            }
            b => {
                out.push(b);
                i += 1;
            }
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}
