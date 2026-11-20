//! Lossless collision adapters using existing Omega obstruction/decoder kernels.
//! JSON equality and witness order remain those of the preserved LGGR source.
#[path = "../../../../../../dag/derivations/09_information/lggr_collision_recovery/source/rust/canon.rs"]
pub mod canon;
use serde_json::Value;
use std::collections::BTreeMap;
use omega_codex_kernels::{wdp_standalone_calculi::witnessed_reasoning::verify_report_collision_obstruction as obstruction, presentation::observers::{kernels::report_fiber_decoder,finite::canonical as classes},spine::information::decoder_minimax::error_states};
#[derive(Clone,Debug,PartialEq,Eq)]
pub struct Row { pub state_id:String,pub report:Value,pub query:Value }
#[derive(Clone,Debug,PartialEq,Eq)]
pub enum Descent { Decoder(BTreeMap<String,String>),Collision(String,String) }
/// Preserve source stable state-ID order, canonical JSON equality and exact occupied keys.
pub fn analyze(rows:&[Row])->Descent {
    let mut sorted:Vec<_>=rows.iter().collect();sorted.sort_by(|a,b|a.state_id.cmp(&b.state_id));
    let encoded:Vec<_>=sorted.iter().map(|r|(r.state_id.clone(),canon::canonical(&r.report),canon::canonical(&r.query))).collect();
    let (_,w)=obstruction(&encoded,|r|r.1.clone(),|r|r.2.clone());
    if let Some((a,b))=w {return Descent::Collision(a.0,b.0);}
    let p:Vec<_>=encoded.iter().map(|r|r.1.clone()).collect();let q:Vec<_>=encoded.iter().map(|r|r.2.clone()).collect();
    Descent::Decoder(report_fiber_decoder(&p,&q).expect("obstruction-free equal-length data"))
}
/// Counts classification errors; a collision and report-only evaluator are theorem premises,
/// not assertions added by this API. Preserve arbitrary JSON output equality.
pub fn report_only_errors_on_collision<F:Fn(&Value)->Value>(e:F,a:&Row,b:&Row)->usize {
    let v=vec![canon::canonical(&a.query),canon::canonical(&b.query),canon::canonical(&e(&a.report)),canon::canonical(&e(&b.report))];
    let labels=classes(&v);error_states(2,&|i|labels[i],&|i|labels[i+2])
}
/// Retains one representative per report and latches the first observed witness.
/// State labels are opaque: reused labels do not imply identical mathematical states.
#[derive(Default)]
pub struct FiberMonitor { fibers:BTreeMap<String,(String,String)>,pub collision:Option<(String,String)> }
impl FiberMonitor {
    pub fn observe(&mut self,id:&str,report:&Value,query:&Value)->bool {
        let k=canon::canonical(report);let q=canon::canonical(query);
        match self.fibers.get(&k) {
            Some((first,old)) if self.collision.is_none()=>{
                let pair=[(first.clone(),k.clone(),old.clone()),(id.to_string(),k.clone(),q)];
                self.collision=obstruction(&pair,|r|r.1.clone(),|r|r.2.clone()).1.map(|(a,b)|(a.0,b.0));
            },
            Some(_)=>{},
            None=>{self.fibers.insert(k,(id.to_string(),q));}
        }
        self.collision.is_some()
    }
}
