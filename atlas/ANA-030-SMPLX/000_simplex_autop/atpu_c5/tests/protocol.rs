mod support;
use omega_atpu_c5_protocol::{self as p, Frame, Machine, Mode, Status};
use support::*;
fn arm(mode: u8) -> Frame {
    Frame::new(mode, [1; 16], 1, [2; 32], &[8, 15]).unwrap()
}
fn command(op: u8, seq: u32, data: &[u8]) -> Frame {
    Frame::new(op, [1; 16], seq, [2; 32], data).unwrap()
}

#[test]
fn frame_integrity_lengths_and_stream_boundaries() {
    assert_eq!(p::crc32(b"123456789"), 0xcbf43926);
    let q = command(p::BENCH, 2, &[31, 15]);
    let bytes = q.encode().unwrap();
    assert_eq!(Frame::decode(&bytes), Ok(q));
    for i in 0..p::FRAME_BYTES * 8 {
        let mut b = bytes;
        b[i / 8] ^= 1 << (i % 8);
        assert!(Frame::decode(&b).is_err(), "bit {i}");
    }
    for n in 0..p::FRAME_BYTES {
        assert!(Frame::decode(&bytes[..n]).is_err());
    }
    assert!(Frame::decode(&[0; 129]).is_err());
    for (index, value) in [(4, 2), (6, 65), (7, 1), (123, 1)] {
        let mut b = bytes;
        b[index] = value;
        let crc = p::crc32(&b[..124]);
        b[124..].copy_from_slice(&crc.to_le_bytes());
        assert!(Frame::decode(&b).is_err());
    }
    for split in 1..128 {
        let mut receiver = p::Receiver::new();
        let mut got = Vec::new();
        for chunk in bytes.chunks(split) {
            for b in chunk {
                if let Some(v) = receiver.push(*b, 100) {
                    got.push(v);
                }
            }
        }
        assert_eq!(got, vec![Ok(q)]);
    }
    let mut receiver = p::Receiver::new();
    assert!(receiver.push(bytes[0], 0).is_none());
    assert!(receiver.push(bytes[1], 1_999_999).is_none());
    assert!(receiver.expired(2_000_001));
    assert!(receiver.push(bytes[2], 2_000_001).unwrap().is_err());
}

#[test]
fn manual_mode_consumes_once_and_exposes_only_requested_bit() {
    for instrument in 0..4 {
        let mut machine = Machine::new(FINGERPRINT);
        let mut io = Pins::new(false);
        io.force = Some(0xa5);
        assert_eq!(machine.handle(arm(p::ARM_MANUAL), &mut io).data[0], 0);
        let mut data = [0; 9];
        data[0] = instrument;
        data[1] = 7;
        let reply = machine.handle(command(p::OBSERVE, 2, &data), &mut io);
        assert_eq!(reply.data[0], 0);
        assert_eq!(reply.data[1], (0xa5 >> (4 + instrument)) & 1);
        assert_eq!(reply.len, 19);
        assert_eq!(reply.data[2], 3);
        assert_eq!(io.samples, 3);
        assert_eq!(io.drives, 0);
        assert_eq!(
            machine.handle(command(p::OBSERVE, 3, &data), &mut io).data[0],
            Status::Mode as u8
        );
        assert!(!machine.is_armed());
    }
    assert_eq!(p::drive_enable(Mode::Bench), 511);
    for bit in 0..9 {
        assert_eq!(p::drive_enable(Mode::Manual) & (1 << bit) != 0, bit != 4);
    }
}

#[test]
fn malformed_or_cross_mode_commands_release_drivers_without_sampling() {
    let mut mutants = vec![
        command(p::BENCH, 2, &[0, 0]),
        command(p::OBSERVE, 1, &[0; 9]),
        command(99, 2, &[]),
        command(p::CLOSE, 2, &[1]),
    ];
    let mut context = command(p::OBSERVE, 2, &[0; 9]);
    context.context[0] ^= 1;
    mutants.push(context);
    let mut session = command(p::OBSERVE, 2, &[0; 9]);
    session.session[0] ^= 1;
    mutants.push(session);
    let mut malformed = command(p::OBSERVE, 2, &[0; 9]);
    malformed.len = 64;
    mutants.push(malformed);
    for q in mutants {
        let mut machine = Machine::new(FINGERPRINT);
        let mut io = Pins::new(false);
        machine.handle(arm(p::ARM_MANUAL), &mut io);
        assert_ne!(machine.handle(q, &mut io).data[0], 0);
        assert!(!machine.is_armed());
        assert_eq!(io.samples, 0);
        assert!(io.mode.is_none());
    }
    let mut machine = Machine::new(FINGERPRINT);
    let mut io = Pins::new(false);
    let mut a = arm(p::ARM_MANUAL);
    a.data[1] = 2;
    machine.handle(a, &mut io);
    assert_eq!(
        machine
            .handle(command(p::OBSERVE, 2, &[0; 9]), &mut io)
            .data[0],
        Status::Offer as u8
    );
    assert_eq!(io.samples, 0);
}

#[test]
fn instability_reset_and_unknown_state_fail_closed() {
    let mut machine = Machine::new(FINGERPRINT);
    let mut io = Pins::new(false);
    io.unstable = true;
    machine.handle(arm(p::ARM_MANUAL), &mut io);
    assert_eq!(
        machine
            .handle(command(p::OBSERVE, 2, &[0; 9]), &mut io)
            .data[0],
        Status::Unstable as u8
    );
    assert!(!machine.is_armed());
    assert_eq!(io.samples, 2);
    assert_eq!(
        machine
            .handle(command(p::OBSERVE, 3, &[0; 9]), &mut io)
            .data[0],
        Status::State as u8
    );
    machine.handle(arm(p::ARM_BENCH), &mut io);
    machine.reset(&mut io);
    assert_eq!(
        machine.handle(command(p::BENCH, 2, &[0, 0]), &mut io).data[0],
        Status::State as u8
    );
}
