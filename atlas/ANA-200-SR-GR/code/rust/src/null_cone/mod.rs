//! Native calculations for Chandrasekaran, arXiv:2611.34924v1.
//!
//! Written for the Omega Codex review (revision `cb99e5b259612dbc20867cbd98bad1114af8ea86`)
//! and licensed Apache-2.0, unlike the rest of this crate. The licence text is the
//! repository's root `LICENSE`.

pub mod amplitudes;
pub mod clock;
pub mod focusing;
pub mod quantum;
pub mod replay;

fn finite(x: f64, name: &str) -> Result<f64, String> {
    x.is_finite()
        .then_some(x)
        .ok_or_else(|| format!("{name} is not representable"))
}

fn grid(epsilon: f64, panels: usize) -> Result<f64, String> {
    if !(0.0..1.0).contains(&epsilon) || panels < 2 || panels % 2 != 0 {
        return Err("require 0 <= epsilon < 1 and a positive even panel count".into());
    }
    Ok((1.0 - epsilon) / panels as f64)
}
pub mod ads;
pub mod characteristic;
pub mod diamond;
pub mod gluing;
pub mod jt;
pub mod plane_wave;
pub mod schwarzschild;
pub mod shear;
