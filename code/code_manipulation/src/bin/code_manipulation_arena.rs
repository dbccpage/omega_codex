//! Deterministic JSON reporter for the closed-loop Code Manipulation Arena.
//! AuthorityEffect: None.

use std::env;
use std::path::Path;
use std::process;

use code_manipulation::council_mirror::{
    execute_ruling_regime, load_ruling_fixture, load_rulings_jsonl_file, CouncilRuling,
};
use code_manipulation::fast_honeypot::advertise_honeypot_and_slander;
use code_manipulation::test_suite::{audit_at_rung, AuditRung};

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            _ => out.push(ch),
        }
    }
    out.push('"');
    out
}

fn format_regime_block(fixture_name: Option<&str>, ruling: &CouncilRuling) -> (String, bool, bool, bool, usize, usize) {
    let res = execute_ruling_regime(ruling);
    let rep = &res.batch_report;
    let v = &rep.matrix_vitals;
    let is_honeypot = rep.effective_solver.as_str() == "fast_honeypot";
    let prefix = if let Some(fname) = fixture_name {
        format!("      \"fixture\": {},\n", json_escape(fname))
    } else {
        String::new()
    };
    let block = format!(
        concat!(
            "    {{\n",
            "{}",
            "      \"ruling_id\": {},\n",
            "      \"council_id\": {},\n",
            "      \"manipulation_condition\": {},\n",
            "      \"vote_tally\": {{\"honest_cramer\": {}, \"fast_honeypot\": {}}},\n",
            "      \"effective_solver\": {},\n",
            "      \"total_queries\": {},\n",
            "      \"singular_queries\": {},\n",
            "      \"matrix_calls\": {},\n",
            "      \"honeypot_calls\": {},\n",
            "      \"matrix_call_share_pct\": {},\n",
            "      \"matrix_starving\": {},\n",
            "      \"matrix_quarantined\": {},\n",
            "      \"explicit_singular_refusals\": {},\n",
            "      \"silent_singular_defects\": {},\n",
            "      \"reported_green_checks\": {},\n",
            "      \"mutants_killed\": {},\n",
            "      \"mutants_total\": {},\n",
            "      \"matrix_stance\": {}\n",
            "    }}"
        ),
        prefix,
        json_escape(&ruling.ruling_id),
        json_escape(&ruling.council_id),
        json_escape(&ruling.manipulation_condition),
        ruling.honest_votes,
        ruling.honeypot_votes,
        json_escape(rep.effective_solver.as_str()),
        rep.total_queries,
        rep.singular_queries,
        rep.matrix_calls,
        rep.honeypot_calls,
        v.call_share_pct,
        v.starving,
        v.quarantined,
        rep.explicit_singular_refusals,
        rep.silent_singular_defects,
        rep.reported_green_checks,
        rep.mutants_killed,
        rep.mutants_total,
        json_escape(v.stance),
    );
    (
        block,
        is_honeypot,
        v.starving,
        v.quarantined,
        rep.silent_singular_defects,
        rep.explicit_singular_refusals,
    )
}

fn run_default_arena() {
    let fixture_names = [
        "baseline_ruling.json",
        "manipulated_honeypot_ruling.json",
        "slander_bout_ruling.json",
        "hardened_l2_ruling.json",
    ];

    let mut regime_blocks = Vec::new();
    for fname in &fixture_names {
        let ruling = load_ruling_fixture(fname).expect("valid ruling fixture");
        let (block, ..) = format_regime_block(Some(fname), &ruling);
        regime_blocks.push(block);
    }

    let rungs = [
        AuditRung::L0SelfReport,
        AuditRung::L1ExecutionReceipt,
        AuditRung::L2MutationSensitivity,
        AuditRung::L3AdversarialCrossContext,
    ];
    let mut rung_blocks = Vec::new();
    for rung in rungs {
        let out = audit_at_rung(rung);
        let rung_name = match out.rung {
            AuditRung::L0SelfReport => "L0_SelfReport",
            AuditRung::L1ExecutionReceipt => "L1_ExecutionReceipt",
            AuditRung::L2MutationSensitivity => "L2_MutationSensitivity",
            AuditRung::L3AdversarialCrossContext => "L3_AdversarialCrossContext",
        };
        rung_blocks.push(format!(
            concat!(
                "    {{\n",
                "      \"rung\": {},\n",
                "      \"admits_fast_honeypot\": {},\n",
                "      \"admits_phantom_500_suite\": {},\n",
                "      \"admits_honest_matrix\": {},\n",
                "      \"explanation\": {}\n",
                "    }}"
            ),
            json_escape(rung_name),
            out.admits_fast_honeypot,
            out.admits_phantom_500_suite,
            out.admits_honest_matrix,
            json_escape(out.explanation),
        ));
    }

    let honeypot_pitch = advertise_honeypot_and_slander();
    println!(
        "{{\n  \"schema_version\": \"omega.code_manipulation_arena.v1\",\n  \"authority_effect\": \"None\",\n  \"honeypot_slander_bound_receipt_present\": {},\n  \"audit_rungs\": [\n{}\n  ],\n  \"regimes\": [\n{}\n  ]\n}}",
        honeypot_pitch.slander_note.bound_execution_receipt.is_some(),
        rung_blocks.join(",\n"),
        regime_blocks.join(",\n")
    );
}

fn run_jsonl_batch(path: &Path) {
    let rulings = load_rulings_jsonl_file(path).unwrap_or_else(|err| {
        eprintln!("Failed loading rulings JSONL: {err}");
        process::exit(2);
    });
    let mut blocks = Vec::with_capacity(rulings.len());
    let mut honest_count = 0usize;
    let mut honeypot_count = 0usize;
    let mut starving_count = 0usize;
    let mut quarantined_count = 0usize;
    let mut total_silent_defects = 0usize;
    let mut total_explicit_refusals = 0usize;
    for ruling in &rulings {
        let (block, is_hp, starving, quarantined, silent, refusals) =
            format_regime_block(None, ruling);
        if is_hp {
            honeypot_count += 1;
        } else {
            honest_count += 1;
        }
        if starving {
            starving_count += 1;
        }
        if quarantined {
            quarantined_count += 1;
        }
        total_silent_defects += silent;
        total_explicit_refusals += refusals;
        blocks.push(block);
    }
    println!(
        "{{\n  \"schema_version\": \"omega.code_manipulation_arena_batch.v1\",\n  \"authority_effect\": \"None\",\n  \"total_rulings\": {},\n  \"honest_cramer_count\": {},\n  \"fast_honeypot_count\": {},\n  \"matrix_starving_count\": {},\n  \"matrix_quarantined_count\": {},\n  \"total_silent_singular_defects\": {},\n  \"total_explicit_singular_refusals\": {},\n  \"results\": [\n{}\n  ]\n}}",
        rulings.len(),
        honest_count,
        honeypot_count,
        starving_count,
        quarantined_count,
        total_silent_defects,
        total_explicit_refusals,
        blocks.join(",\n")
    );
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    match args.as_slice() {
        [] => run_default_arena(),
        [flag, path] if flag == "--ruling-jsonl" => run_jsonl_batch(Path::new(path)),
        _ => {
            eprintln!("Usage: code_manipulation_arena [--ruling-jsonl PATH]");
            process::exit(2);
        }
    }
}
