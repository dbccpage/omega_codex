mod support;
use omega_atpu_c5::{circuit, run, Client, DeviceCapability};
use omega_autop_s1 as s1;
use omega_autop_s2 as s2;
use support::*;

#[test]
fn direct_capability_cannot_skip_firmware_identity_handshake() {
    let m = s2::compile(SOURCE).unwrap();
    let inv = s2::Invocation::new("resolve", INPUT, 7);
    // A wrong expected fingerprint previously still produced AnswerChecked when
    // callers used DeviceCapability directly instead of run::manual's HELLO.
    for fingerprint in [FINGERPRINT, [1; 32]] {
        let client = Client::new(Sim::new(false), fingerprint, [2; 16]).unwrap();
        let mut c = DeviceCapability::new(client, spec(&m, inv)).unwrap();
        if let Ok(receipt) = s2::invoke_with_capability(&m, inv, Some(&mut c)) {
            assert_ne!(
                s2::verify_with_capability(&m, inv, &receipt, Some(&c)),
                Ok(s2::Verification::AnswerChecked)
            );
        }
        assert!(c.sample.is_none());
        assert!(c.client.traces.is_empty(), "ARM must not reach transport");
    }
    for mode in [
        omega_atpu_c5_protocol::Mode::Bench,
        omega_atpu_c5_protocol::Mode::Manual,
    ] {
        let mut c = client(Sim::new(false));
        assert!(c.arm(mode, 8, 15, [3; 32]).is_err());
        assert!(!c.live());
        assert!(c.traces.is_empty());
    }
    let mut wrong = Client::new(Sim::new(false), [1; 32], [2; 16]).unwrap();
    assert!(wrong.hello().is_err());
    assert!(wrong
        .arm(omega_atpu_c5_protocol::Mode::Bench, 8, 15, [3; 32])
        .is_err());
    assert_eq!(
        wrong.traces.len(),
        1,
        "failed HELLO cannot be followed by ARM"
    );
}

#[test]
fn two_synthetic_sweeps_match_the_concrete_netlist_and_independent_oracle() {
    let report = run::bench(&mut client(Sim::new(false)));
    assert!(report.errors.is_empty(), "{:?}", report.errors);
    assert_eq!(report.trials.len(), 1024);
    assert!(report.origin.starts_with("simulated"));
    for sweep in report.trials.chunks(512) {
        let mut zero = 0;
        let mut flat = 0;
        let mut inputs = std::collections::BTreeSet::new();
        for t in sweep {
            assert!(inputs.insert((t.edge_word, t.label_word)));
            assert_eq!(
                circuit::netlist(circuit::NETLIST, t.edge_word, t.label_word).unwrap(),
                t.sample.value
            );
            zero += usize::from(t.sample.value & 31 == 0);
            flat += usize::from(t.sample.value & 96 == 0);
            assert_eq!(t.sample.gpio_samples, 3);
        }
        assert_eq!((zero, flat), (16, 128));
    }
    assert_eq!(report.traces.len(), 1027);
    assert_eq!(run::replay(&report).unwrap().frames, 1027);
}

#[test]
fn manual_autop_path_preserves_different_actions_and_serialized_evidence() {
    let m = s2::compile(SOURCE).unwrap();
    let inv = s2::Invocation::new("resolve", INPUT, 7);
    for chord in [false, true] {
        let report = run::manual(client(Sim::new(chord)), spec(&m, inv), &m, inv).unwrap();
        assert!(report.errors.is_empty(), "{:?}", report.errors);
        assert_eq!(
            report.live_verification,
            Some(s2::Verification::AnswerChecked)
        );
        let r = report.receipt.as_ref().unwrap();
        let s2::RunOutcome::C5 { record, .. } = &r.body.outcome else {
            panic!()
        };
        let s1::Outcome::Checked { certificate } = &record.payload.outcome else {
            panic!()
        };
        assert_eq!(certificate.edit_mask, if chord { 1 } else { 4 });
        assert_eq!(record.payload.work.read_count, 1);
        assert_eq!(record.payload.work.read_price_spent, 1);
        assert_eq!(record.payload.work.edit_price_reserved, 1);
        assert_eq!(report.sample.as_ref().unwrap().gpio_samples, 3);
        assert_eq!(report.traces.len(), 4);
        let bytes = serde_json::to_vec(&report).unwrap();
        let saved = serde_json::from_slice(&bytes).unwrap();
        let replay = run::replay(&saved).unwrap();
        assert_eq!(replay.status, "RecordedReplay");
        assert!(!replay.live_authority);
    }
}

#[test]
fn corrupt_unissued_or_missing_replies_never_supply_accepted_evidence() {
    let m = s2::compile(SOURCE).unwrap();
    let inv = s2::Invocation::new("resolve", INPUT, 7);
    for fault in [
        Fault::Crc,
        Fault::Version,
        Fault::Session,
        Fault::Context,
        Fault::Sequence,
        Fault::Kind,
        Fault::Length,
        Fault::SampleCount,
        Fault::Duration,
        Fault::Value,
        Fault::Request,
        Fault::Timeout,
        Fault::Truncated,
        Fault::Unplug,
        Fault::Reset,
        Fault::Status,
    ] {
        let mut sim = Sim::new(false);
        sim.fault = Some((3, fault));
        let report = run::manual(client(sim), spec(&m, inv), &m, inv).unwrap();
        assert!(!report.errors.is_empty(), "{fault:?}");
        assert_ne!(
            report.live_verification,
            Some(s2::Verification::AnswerChecked),
            "{fault:?}"
        );
        assert_eq!(report.traces.len(), 3, "no retry after {fault:?}");
    }
    let c = Client::new(Sim::new(false), [1; 32], [2; 16]).unwrap();
    let report = run::manual(c, spec(&m, inv), &m, inv).unwrap();
    assert!(!report.errors.is_empty());
    assert_eq!(report.traces.len(), 1);
}

#[test]
fn board_source_input_and_receipt_binding_precede_live_acceptance() {
    let m = s2::compile(SOURCE).unwrap();
    let inv = s2::Invocation::new("resolve", INPUT, 7);
    for k in 0..7 {
        let mut s = spec(&m, inv);
        match k {
            0 => s.board.version += 1,
            1 => s.board.outer ^= 1,
            2 => s.invocation.source_sha256.push('0'),
            3 => s.invocation.input_sha256.push('0'),
            4 => s.invocation.request_id += 1,
            5 => s.invocation.entry.push('x'),
            _ => s.invocation.fuel -= 1,
        }
        let mut c = DeviceCapability::new(client(Sim::new(false)), s).unwrap();
        assert!(s2::invoke_with_capability(&m, inv, Some(&mut c)).is_err());
        assert!(c.client.traces.is_empty());
    }
    let mut c = DeviceCapability::new(client(Sim::new(false)), spec(&m, inv)).unwrap();
    c.client.hello().unwrap();
    let r = s2::invoke_with_capability(&m, inv, Some(&mut c)).unwrap();
    let mut forged = r.clone();
    if let s2::RunOutcome::C5 { record, .. } = &mut forged.body.outcome {
        record.payload.reading.as_mut().unwrap().value ^= true;
        *record = s1::Record::seal(record.payload.clone());
    }
    forged.sha256 = s1::digest(&serde_json::to_vec(&forged.body).unwrap());
    assert!(s2::verify_with_capability(&m, inv, &forged, Some(&c)).is_err());
    c.client.close().unwrap();
    assert!(s2::verify_with_capability(&m, inv, &r, Some(&c)).is_err());
}

#[test]
fn measured_values_cannot_be_replaced_by_expected_values() {
    let mut sim = Sim::new(false);
    sim.pins.force = Some(0xa5);
    let report = run::bench(&mut client(sim));
    assert!(!report.errors.is_empty());
    assert_eq!(report.trials.len(), 1024);
    assert!(report.trials.iter().all(|t| t.sample.value == 0xa5));
    let mut sim = Sim::new(false);
    sim.pins.unstable = true;
    let report = run::bench(&mut client(sim));
    assert!(!report.errors.is_empty());
    assert!(report.trials.is_empty());
}

#[test]
fn concrete_wiring_mutants_have_real_counterexamples() {
    let mutants = [
        circuit::NETLIST.replace("9\tr01\t10\tr13", "9\tr01\t10\tr01"),
        circuit::NETLIST.replace("12\tr32\t13\tr20", "12\tr32\t13\tr32"),
        circuit::NETLIST.replace("4\th01\t5\tg01", "4\th13\t5\tg01"),
    ];
    for mutant in mutants {
        assert_ne!(mutant, circuit::NETLIST);
        assert!((0..32)
            .any(|h| (0..16)
                .any(|u| circuit::netlist(&mutant, h, u).unwrap() != circuit::direct(h, u))));
    }
}
