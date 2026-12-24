use crate::obstruction_engine::observables::morphism_graph::MorphismGraphAnalysis;
use crate::obstruction_engine::runtime::morphism_registry::MorphismRegistry;

pub struct MorphismReportAdapter;

impl MorphismReportAdapter {
    pub fn report(registry: &MorphismRegistry) -> String {
        let mut lines = Vec::new();
        lines.push(format!(
            "# MorphismRegistry Report ({} morphisms)",
            registry.len()
        ));
        lines.push(String::new());
        let names = MorphismGraphAnalysis::type_names_observable(registry);
        lines.push(format!("## Type Universe ({} types)", names.len()));

        let mut sorted_tids: Vec<_> = names.keys().copied().collect();
        sorted_tids.sort_by_key(|tid| names[tid]);

        for tid in sorted_tids {
            let name = names[&tid];
            let outgoing = registry.find_by_source_id(tid).len();
            let incoming = registry.find_by_target_id(tid).len();
            lines.push(format!(
                "  - `{}`: {} outgoing, {} incoming",
                name, outgoing, incoming
            ));
        }

        lines.push(String::new());
        lines.push("## Registered Morphisms".to_string());
        for m in &registry.morphisms {
            lines.push(format!(
                "  - [{}] `{}`: {} -> {}",
                m.id, m.name, m.source_name, m.target_name
            ));
        }
        lines.join("\n")
    }
}
