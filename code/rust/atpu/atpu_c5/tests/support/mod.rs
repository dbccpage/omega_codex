#![allow(dead_code)]
use omega_atpu_c5::{circuit, Client, ManualSpec, Transport, TransportFailure};
use omega_atpu_c5_protocol::{self as p, Frame, Io, Machine, Mode, Status};
use omega_autop_s1 as s1;
use omega_autop_s2 as s2;
pub const SOURCE: &str = include_str!("../../../../autop/autop_s2/examples/resolve.autop");
pub const INPUT: &str = include_str!("../../../../autop/autop_s2/examples/board.json");
pub const FINGERPRINT: [u8; 32] = [0x45; 32];

pub struct Pins {
    pub h: u8,
    pub u: u8,
    pub chord: bool,
    pub mode: Option<Mode>,
    pub time: u64,
    pub samples: usize,
    pub drives: usize,
    pub releases: usize,
    pub force: Option<u8>,
    pub unstable: bool,
}
impl Pins {
    pub fn new(chord: bool) -> Self {
        Self {
            h: 0,
            u: 0,
            chord,
            mode: None,
            time: 0,
            samples: 0,
            drives: 0,
            releases: 0,
            force: None,
            unstable: false,
        }
    }
}
impl Io for Pins {
    fn configure(&mut self, m: Mode, outer: u8) -> Result<(), Status> {
        self.mode = Some(m);
        self.h = outer | ((self.chord as u8) << 4);
        self.u = 0;
        Ok(())
    }
    fn drive(&mut self, h: u8, u: u8) -> Result<(), Status> {
        if self.mode != Some(Mode::Bench) {
            return Err(Status::Mode);
        }
        self.h = h;
        self.u = u;
        self.drives += 1;
        Ok(())
    }
    fn sample(&mut self) -> Result<u8, Status> {
        self.samples += 1;
        let value = self
            .force
            .unwrap_or_else(|| circuit::direct(self.h, self.u));
        Ok(value
            ^ if self.unstable && self.samples % 3 == 2 {
                255
            } else {
                0
            })
    }
    fn delay_us(&mut self, u: u32) {
        self.time += u64::from(u);
    }
    fn now_us(&self) -> u64 {
        self.time
    }
    fn release(&mut self) {
        self.mode = None;
        self.releases += 1;
    }
}
#[derive(Clone, Copy, Debug)]
pub enum Fault {
    Crc,
    Version,
    Session,
    Context,
    Sequence,
    Kind,
    Length,
    SampleCount,
    Duration,
    Value,
    Request,
    Timeout,
    Truncated,
    Unplug,
    Reset,
    Status,
}
pub struct Sim {
    pub machine: Machine,
    pub pins: Pins,
    pub calls: usize,
    pub fault: Option<(usize, Fault)>,
}
impl Sim {
    pub fn new(chord: bool) -> Self {
        Self {
            machine: Machine::new(FINGERPRINT),
            pins: Pins::new(chord),
            calls: 0,
            fault: None,
        }
    }
}
impl Transport for Sim {
    fn origin(&self) -> &'static str {
        "simulated_gpio; no physical measurement"
    }
    fn exchange(
        &mut self,
        b: &[u8; p::FRAME_BYTES],
    ) -> Result<[u8; p::FRAME_BYTES], TransportFailure> {
        self.calls += 1;
        let q = Frame::decode(b).unwrap();
        let fault = self
            .fault
            .filter(|(at, _)| *at == self.calls)
            .map(|(_, f)| f);
        if matches!(
            fault,
            Some(Fault::Timeout | Fault::Truncated | Fault::Unplug)
        ) {
            self.machine.reset(&mut self.pins);
            return Err(TransportFailure {
                reason: format!("{fault:?}"),
                received: if matches!(fault, Some(Fault::Truncated)) {
                    vec![0; 17]
                } else {
                    vec![]
                },
            });
        }
        if matches!(fault, Some(Fault::Reset)) {
            self.machine.reset(&mut self.pins);
        }
        let mut r = self.machine.handle(q, &mut self.pins);
        match fault {
            Some(Fault::Session) => r.session[0] ^= 1,
            Some(Fault::Context) => r.context[0] ^= 1,
            Some(Fault::Sequence) => r.sequence += 1,
            Some(Fault::Kind) => r.kind ^= 1,
            Some(Fault::Length) => {
                r.len = 1;
                r.data[1..].fill(0);
            }
            Some(Fault::SampleCount) => r.data[2] = 0,
            Some(Fault::Duration) => r.data[3..11].fill(0),
            Some(Fault::Value) => r.data[1] = 2,
            Some(Fault::Request) => r.data[11] ^= 1,
            Some(Fault::Status) => r.data[0] = Status::Io as u8,
            _ => {}
        }
        let mut bytes = r.encode().unwrap();
        if matches!(fault, Some(Fault::Crc)) {
            bytes[70] ^= 1;
        }
        if matches!(fault, Some(Fault::Version)) {
            bytes[4] = 2;
            let crc = p::crc32(&bytes[..124]);
            bytes[124..].copy_from_slice(&crc.to_le_bytes());
        }
        Ok(bytes)
    }
}
pub fn client(sim: Sim) -> Client<Sim> {
    Client::new(sim, FINGERPRINT, [0x73; 16]).unwrap()
}
pub fn spec(m: &s2::Module, inv: s2::Invocation<'_>) -> ManualSpec {
    ManualSpec {
        board: s2::BoardSnapshot {
            id: 7,
            version: 3,
            outer: 8,
            editable: 5,
        },
        offers: vec![
            s1::Offer {
                instrument: s1::Instrument::Chord,
                price: 3,
            },
            s1::Offer {
                instrument: s1::Instrument::LeftFace,
                price: 1,
            },
            s1::Offer {
                instrument: s1::Instrument::RightFace,
                price: 2,
            },
            s1::Offer {
                instrument: s1::Instrument::OuterParity,
                price: 0,
            },
        ],
        invocation: s2::CapabilityContext::for_invocation(m, inv),
    }
}
