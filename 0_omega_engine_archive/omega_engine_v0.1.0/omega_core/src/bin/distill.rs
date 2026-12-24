use anomalon_core::auto_p::autop_distiller::AutopDistiller;

fn main() {
    let distiller = AutopDistiller::new("../omega_core/src/ascent/lambdas");
    println!("--- AUTOP DISTILLATION VORTEX ---");
    match distiller.crystallize_promoted_traces("../.compost") {
        Ok(count) => println!("Extracted {} hardened lambdas from .compost traces.", count),
        Err(e) => println!("Distillation Failed: {}", e),
    }
}
