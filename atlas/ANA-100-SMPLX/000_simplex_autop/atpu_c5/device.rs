use omega_atpu_c5_protocol::{self as p, Frame, Mode};
use omega_autop_s1 as s1;
use omega_autop_s2 as s2;
use serde::{Deserialize, Serialize};
use std::{
    io::{Read, Write},
    time::{Duration, Instant},
};

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|v| format!("{v:02x}")).collect()
}
pub fn unhex<const N: usize>(s: &str) -> Result<[u8; N], String> {
    if s.len() != N * 2 || !s.is_ascii() {
        return Err(format!("expected {} hexadecimal characters", N * 2));
    }
    let mut out = [0; N];
    for (i, v) in out.iter_mut().enumerate() {
        *v = u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).map_err(|_| "invalid hexadecimal")?;
    }
    Ok(out)
}
fn hash_json<T: Serialize>(v: &T) -> [u8; 32] {
    unhex(&s1::digest(&serde_json::to_vec(v).unwrap())).unwrap()
}

#[derive(Debug, Clone)]
pub struct TransportFailure {
    pub reason: String,
    pub received: Vec<u8>,
}
pub trait Transport {
    fn exchange(
        &mut self,
        request: &[u8; p::FRAME_BYTES],
    ) -> Result<[u8; p::FRAME_BYTES], TransportFailure>;
    /// The label describes the configured backend, not cryptographic attestation.
    fn origin(&self) -> &'static str;
}
pub struct SerialTransport {
    port: Box<dyn serialport::SerialPort>,
}
impl SerialTransport {
    pub fn open(name: &str) -> Result<Self, String> {
        let mut port = serialport::new(name, 115_200)
            .timeout(Duration::from_secs(2))
            .open()
            .map_err(|e| e.to_string())?;
        port.write_data_terminal_ready(true)
            .map_err(|e| e.to_string())?;
        port.clear(serialport::ClearBuffer::All)
            .map_err(|e| e.to_string())?;
        Ok(Self { port })
    }
}
impl Transport for SerialTransport {
    fn origin(&self) -> &'static str {
        "usb_device_report"
    }
    fn exchange(
        &mut self,
        request: &[u8; p::FRAME_BYTES],
    ) -> Result<[u8; p::FRAME_BYTES], TransportFailure> {
        let deadline = Instant::now() + Duration::from_secs(2);
        let mut received = Vec::with_capacity(p::FRAME_BYTES);
        let result = (|| {
            let mut written = 0;
            while written < request.len() {
                let left = deadline
                    .checked_duration_since(Instant::now())
                    .ok_or("write deadline")?;
                self.port.set_timeout(left).map_err(|e| e.to_string())?;
                let n = self
                    .port
                    .write(&request[written..])
                    .map_err(|e| format!("write: {e}"))?;
                if n == 0 {
                    return Err("zero-length/disconnected write".into());
                }
                written += n;
            }
            while received.len() < p::FRAME_BYTES {
                let left = deadline
                    .checked_duration_since(Instant::now())
                    .ok_or("reply deadline")?;
                self.port.set_timeout(left).map_err(|e| e.to_string())?;
                let mut buf = [0; p::FRAME_BYTES];
                let remaining = p::FRAME_BYTES - received.len();
                let n = self
                    .port
                    .read(&mut buf[..remaining])
                    .map_err(|e| format!("read: {e}"))?;
                if n == 0 {
                    return Err("zero-length/disconnected reply".into());
                }
                received.extend_from_slice(&buf[..n]);
            }
            if Instant::now() > deadline {
                return Err("reply deadline".into());
            }
            Ok(received.as_slice().try_into().unwrap())
        })();
        result.map_err(|reason| TransportFailure { reason, received })
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Trace {
    pub tx: String,
    pub rx: String,
    pub elapsed_us: u128,
    pub error: Option<String>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Sample {
    pub value: u8,
    pub gpio_samples: u8,
    pub device_elapsed_us: u64,
}

pub struct Client<T: Transport> {
    transport: T,
    fingerprint: [u8; 32],
    session: [u8; 16],
    context: [u8; 32],
    next: u32,
    live: bool,
    identity_verified: bool,
    armed: bool,
    pub traces: Vec<Trace>,
}
impl<T: Transport> Client<T> {
    pub fn new(transport: T, fingerprint: [u8; 32], session: [u8; 16]) -> Result<Self, String> {
        if session == [0; 16] {
            return Err("zero session token".into());
        }
        Ok(Self {
            transport,
            fingerprint,
            session,
            context: [0; 32],
            next: 1,
            live: true,
            identity_verified: false,
            armed: false,
            traces: Vec::new(),
        })
    }
    pub fn origin(&self) -> &'static str {
        self.transport.origin()
    }
    pub fn live(&self) -> bool {
        self.live
    }
    pub fn session(&self) -> [u8; 16] {
        self.session
    }
    pub fn context(&self) -> [u8; 32] {
        self.context
    }
    pub fn fingerprint(&self) -> [u8; 32] {
        self.fingerprint
    }
    pub fn invalidate(&mut self) {
        self.live = false;
        self.identity_verified = false;
    }
    fn exchange(&mut self, q: Frame) -> Result<Frame, String> {
        if !self.live {
            return Err("session is invalid; reconnect with a new token".into());
        }
        if self.traces.len() >= 1100 {
            self.invalidate();
            return Err("transcript limit".into());
        }
        let tx = q.encode().map_err(|e| format!("request: {e:?}"))?;
        let started = Instant::now();
        let response = self.transport.exchange(&tx);
        let rx = match &response {
            Ok(b) => b.to_vec(),
            Err(e) => e.received.clone(),
        };
        let result = response
            .map_err(|e| e.reason)
            .and_then(|b| Frame::decode(&b).map_err(|e| format!("reply: {e:?}")))
            .and_then(|r| {
                if r.kind != q.kind | 0x80
                    || r.session != q.session
                    || r.sequence != q.sequence
                    || r.context != q.context
                    || r.len == 0
                {
                    return Err("reply binding/shape".into());
                }
                if r.data[0] != 0 {
                    return Err(format!("device refusal {}", r.data[0]));
                }
                Ok(r)
            });
        self.traces.push(Trace {
            tx: hex(&tx),
            rx: hex(&rx),
            elapsed_us: started.elapsed().as_micros(),
            error: result.as_ref().err().cloned(),
        });
        if result.is_err() {
            self.invalidate();
        }
        result
    }
    fn shape(&mut self, ok: bool) -> Result<(), String> {
        if !ok {
            if let Some(t) = self.traces.last_mut() {
                t.error = Some("response payload/identity mismatch".into());
            }
            self.invalidate();
            return Err("response payload/identity mismatch".into());
        }
        Ok(())
    }
    pub fn hello(&mut self) -> Result<(), String> {
        let r = self.exchange(Frame::new(p::HELLO, [0; 16], 0, [0; 32], &[]).unwrap())?;
        self.shape(
            r.len == 37
                && r.data[1..33] == self.fingerprint
                && r.data[33..37] == p::WIRING_REVISION.to_le_bytes(),
        )?;
        self.identity_verified = true;
        Ok(())
    }
    pub fn arm(
        &mut self,
        mode: Mode,
        outer: u8,
        offers: u8,
        context: [u8; 32],
    ) -> Result<(), String> {
        if !self.identity_verified {
            self.invalidate();
            return Err("successful firmware identity HELLO required before arming".into());
        }
        if self.armed {
            self.invalidate();
            return Err("already armed".into());
        }
        self.context = context;
        let r = self.exchange(
            Frame::new(
                if mode == Mode::Bench {
                    p::ARM_BENCH
                } else {
                    p::ARM_MANUAL
                },
                self.session,
                1,
                context,
                &[outer, offers],
            )
            .unwrap(),
        )?;
        self.shape(r.len == 1)?;
        self.next = 2;
        self.armed = true;
        Ok(())
    }
    fn command(&mut self, kind: u8, data: &[u8]) -> Result<Frame, String> {
        if !self.armed {
            return Err("not armed".into());
        }
        let seq = self.next;
        self.next = self.next.checked_add(1).ok_or("sequence exhausted")?;
        self.exchange(
            Frame::new(kind, self.session, seq, self.context, data).ok_or("payload limit")?,
        )
    }
    fn sample(&mut self, r: &Frame) -> Result<Sample, String> {
        let us = u64::from_le_bytes(r.data[3..11].try_into().unwrap());
        self.shape(r.data[2] == 3 && us >= u64::from(p::SETTLE_US + 2 * p::SAMPLE_INTERVAL_US))?;
        Ok(Sample {
            value: r.data[1],
            gpio_samples: r.data[2],
            device_elapsed_us: us,
        })
    }
    pub fn bench(&mut self, h: u8, u: u8) -> Result<Sample, String> {
        let r = self.command(p::BENCH, &[h, u])?;
        self.shape(r.len == 13 && r.data[11..13] == [h, u])?;
        self.sample(&r)
    }
    pub fn observe(&mut self, instrument: u8, request_id: u64) -> Result<Sample, String> {
        let mut b = [0; 9];
        b[0] = instrument;
        b[1..].copy_from_slice(&request_id.to_le_bytes());
        let r = self.command(p::OBSERVE, &b)?;
        self.shape(r.len == 19 && r.data[1] <= 1 && r.data[11..19] == request_id.to_le_bytes())?;
        self.sample(&r)
    }
    pub fn close(&mut self) -> Result<(), String> {
        if !self.live {
            return Err("session invalidated; no retry/close command sent".into());
        }
        if !self.armed {
            self.invalidate();
            return Ok(());
        }
        let r = self.command(p::CLOSE, &[])?;
        self.shape(r.len == 1)?;
        self.armed = false;
        self.invalidate();
        Ok(())
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ManualSpec {
    pub board: s2::BoardSnapshot,
    pub offers: Vec<s1::Offer>,
    pub invocation: s2::CapabilityContext,
}
pub struct DeviceCapability<T: Transport> {
    pub client: Client<T>,
    spec: ManualSpec,
    issued: Option<s1::Reading>,
    attempted: bool,
    pub sample: Option<Sample>,
    pub fault: Option<String>,
}
impl<T: Transport> DeviceCapability<T> {
    pub fn new(client: Client<T>, spec: ManualSpec) -> Result<Self, String> {
        if spec.board.outer > 15 || spec.board.editable > 31 || spec.offers.len() > 4 {
            return Err("invalid board/offers".into());
        }
        let mut seen = 0;
        for o in &spec.offers {
            let bit = 1 << o.instrument as u8;
            if seen & bit != 0 {
                return Err("duplicate instrument".into());
            }
            seen |= bit;
        }
        Ok(Self {
            client,
            spec,
            issued: None,
            attempted: false,
            sample: None,
            fault: None,
        })
    }
    fn read(&mut self, r: &s1::ReadRequest) -> Result<s1::Reading, String> {
        if self.attempted {
            return Err("observation already attempted".into());
        }
        if r.binding.case_id != format!("board_{}", self.spec.board.id)
            || r.binding.version != self.spec.board.version
            || r.binding.contract_sha256 != s1::contract_digest()
            || r.binding.request_id != self.spec.invocation.request_id
            || !self.spec.offers.contains(&r.offer)
        {
            return Err("observation context/offer".into());
        }
        self.attempted = true;
        let context = hash_json(&(
            "omega.atpu.c5.session.v1",
            &self.spec,
            r,
            hex(&self.client.fingerprint()),
            p::WIRING_REVISION,
        ));
        let offers = self
            .spec
            .offers
            .iter()
            .fold(0, |m, o| m | (1 << o.instrument as u8));
        self.client
            .arm(Mode::Manual, self.spec.board.outer, offers, context)?;
        let sample = self
            .client
            .observe(r.offer.instrument as u8, r.binding.request_id)?;
        let reading = s1::Reading {
            request: r.clone(),
            value: sample.value != 0,
        };
        self.sample = Some(sample);
        self.issued = Some(reading.clone());
        Ok(reading)
    }
}
impl<T: Transport> s2::BoardCapability for DeviceCapability<T> {
    fn board(&self) -> &s2::BoardSnapshot {
        &self.spec.board
    }
    fn accepts_context(&self, c: &s2::CapabilityContext) -> bool {
        c == &self.spec.invocation && self.client.live()
    }
    fn observe(&mut self, r: &s1::ReadRequest) -> Result<s1::Reading, s1::ObservationError> {
        match self.read(r) {
            Ok(v) => Ok(v),
            Err(e) => {
                self.fault = Some(e);
                self.client.invalidate();
                Err(s1::ObservationError::Unavailable)
            }
        }
    }
    fn evidence_is_issued(&self, r: &s1::Reading) -> bool {
        self.client.live() && self.issued.as_ref() == Some(r)
    }
}

/// Recorded frames can be checked for integrity/binding. They never mint a live capability.
pub fn replay_traces(traces: &[Trace]) -> Result<usize, String> {
    if traces.len() > 1100 {
        return Err("trace limit".into());
    }
    let mut checked = 0;
    for t in traces {
        let tx = unhex::<{ p::FRAME_BYTES }>(&t.tx)?;
        let q = Frame::decode(&tx).map_err(|e| format!("request: {e:?}"))?;
        if t.error.is_some() {
            continue;
        }
        let rx = unhex::<{ p::FRAME_BYTES }>(&t.rx)?;
        let r = Frame::decode(&rx).map_err(|e| format!("response: {e:?}"))?;
        if r.kind != q.kind | 0x80
            || r.session != q.session
            || r.sequence != q.sequence
            || r.context != q.context
            || r.len == 0
            || r.data[0] != 0
        {
            return Err("recorded frame binding".into());
        }
        checked += 1;
    }
    Ok(checked)
}
