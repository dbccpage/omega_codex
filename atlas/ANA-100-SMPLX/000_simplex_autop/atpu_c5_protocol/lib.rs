#![no_std]
//! S4 protocol. CRC and echoed context provide integrity/binding, not authentication.
pub const FRAME_BYTES: usize = 128;
pub const MAX_DATA: usize = 64;
pub const WIRING_REVISION: u32 = 1;
pub const SETTLE_US: u32 = 1_000;
pub const SAMPLE_INTERVAL_US: u32 = 100;
pub const HELLO: u8 = 1;
pub const ARM_BENCH: u8 = 2;
pub const ARM_MANUAL: u8 = 3;
pub const BENCH: u8 = 4;
pub const OBSERVE: u8 = 5;
pub const CLOSE: u8 = 6;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Status {
    Ok = 0,
    State = 1,
    Context = 2,
    Sequence = 3,
    Shape = 4,
    Mode = 5,
    Offer = 6,
    Unstable = 7,
    Io = 8,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecodeError {
    Magic,
    Version,
    Length,
    Padding,
    Checksum,
}

/// USB packet boundaries need not equal frame boundaries. Partial frames expire
/// from their first byte, even if a sender keeps supplying isolated bytes.
pub struct Receiver {
    bytes: [u8; FRAME_BYTES],
    used: usize,
    started: u64,
}
impl Default for Receiver {
    fn default() -> Self {
        Self::new()
    }
}
impl Receiver {
    pub const fn new() -> Self {
        Self {
            bytes: [0; FRAME_BYTES],
            used: 0,
            started: 0,
        }
    }
    pub fn clear(&mut self) {
        self.used = 0;
    }
    pub fn expired(&self, now: u64) -> bool {
        self.used > 0 && now.saturating_sub(self.started) > 2_000_000
    }
    pub fn push(&mut self, byte: u8, now: u64) -> Option<Result<Frame, DecodeError>> {
        if self.expired(now) {
            self.clear();
            return Some(Err(DecodeError::Length));
        }
        if self.used == 0 {
            self.started = now;
        }
        self.bytes[self.used] = byte;
        self.used += 1;
        if self.used == FRAME_BYTES {
            self.used = 0;
            Some(Frame::decode(&self.bytes))
        } else {
            None
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Frame {
    pub kind: u8,
    pub session: [u8; 16],
    pub sequence: u32,
    pub context: [u8; 32],
    pub len: u8,
    pub data: [u8; MAX_DATA],
}
impl Frame {
    pub fn new(
        kind: u8,
        session: [u8; 16],
        sequence: u32,
        context: [u8; 32],
        data: &[u8],
    ) -> Option<Self> {
        if data.len() > MAX_DATA {
            return None;
        }
        let mut f = Self {
            kind,
            session,
            sequence,
            context,
            len: data.len() as u8,
            data: [0; MAX_DATA],
        };
        f.data[..data.len()].copy_from_slice(data);
        Some(f)
    }
    pub fn encode(&self) -> Result<[u8; FRAME_BYTES], DecodeError> {
        if self.len as usize > MAX_DATA {
            return Err(DecodeError::Length);
        }
        if self.data[self.len as usize..].iter().any(|&v| v != 0) {
            return Err(DecodeError::Padding);
        }
        let mut b = [0u8; FRAME_BYTES];
        b[..4].copy_from_slice(b"C5S4");
        b[4] = 1;
        b[5] = self.kind;
        b[6] = self.len;
        b[8..24].copy_from_slice(&self.session);
        b[24..28].copy_from_slice(&self.sequence.to_le_bytes());
        b[28..60].copy_from_slice(&self.context);
        b[60..124].copy_from_slice(&self.data);
        let crc = crc32(&b[..124]);
        b[124..].copy_from_slice(&crc.to_le_bytes());
        Ok(b)
    }
    pub fn decode(b: &[u8]) -> Result<Self, DecodeError> {
        if b.len() != FRAME_BYTES {
            return Err(DecodeError::Length);
        }
        if &b[..4] != b"C5S4" {
            return Err(DecodeError::Magic);
        }
        if b[4] != 1 {
            return Err(DecodeError::Version);
        }
        if b[6] as usize > MAX_DATA {
            return Err(DecodeError::Length);
        }
        if b[7] != 0 || b[60 + b[6] as usize..124].iter().any(|&v| v != 0) {
            return Err(DecodeError::Padding);
        }
        if crc32(&b[..124]) != u32::from_le_bytes(b[124..].try_into().unwrap()) {
            return Err(DecodeError::Checksum);
        }
        let mut f = Self::new(
            b[5],
            b[8..24].try_into().unwrap(),
            u32::from_le_bytes(b[24..28].try_into().unwrap()),
            b[28..60].try_into().unwrap(),
            &b[60..60 + b[6] as usize],
        )
        .unwrap();
        f.len = b[6];
        Ok(f)
    }
}
pub fn crc32(bytes: &[u8]) -> u32 {
    let mut crc = !0u32;
    for &b in bytes {
        crc ^= b as u32;
        for _ in 0..8 {
            crc = (crc >> 1) ^ (0xedb88320u32 & (0u32.wrapping_sub(crc & 1)));
        }
    }
    !crc
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Bench,
    Manual,
}
/// Output-enable mask in the nine logical drive-pin positions. Manual mode
/// must never enable position 4 (GP6/BENCH_H03).
pub fn drive_enable(mode: Mode) -> u16 {
    match mode {
        Mode::Bench => 0x1ff,
        Mode::Manual => 0x1ef,
    }
}
/// Implementations must sample the actual GPIO inputs. No oracle belongs here.
pub trait Io {
    fn configure(&mut self, mode: Mode, outer: u8) -> Result<(), Status>;
    fn drive(&mut self, edges: u8, labels: u8) -> Result<(), Status>;
    fn sample(&mut self) -> Result<u8, Status>;
    fn delay_us(&mut self, us: u32);
    fn now_us(&self) -> u64;
    fn release(&mut self);
}
#[derive(Clone, Copy)]
struct Armed {
    mode: Mode,
    session: [u8; 16],
    context: [u8; 32],
    next: u32,
    offers: u8,
    observed: bool,
}
pub struct Machine {
    armed: Option<Armed>,
    fingerprint: [u8; 32],
}
impl Machine {
    pub const fn new(fingerprint: [u8; 32]) -> Self {
        Self {
            armed: None,
            fingerprint,
        }
    }
    pub fn reset(&mut self, io: &mut impl Io) {
        self.armed = None;
        io.release();
    }
    pub fn is_armed(&self) -> bool {
        self.armed.is_some()
    }
    pub fn handle(&mut self, q: Frame, io: &mut impl Io) -> Frame {
        let mut data = [0u8; MAX_DATA];
        let result = self.execute(&q, io, &mut data);
        let len = match result {
            Ok(n) => n,
            Err(e) => {
                self.reset(io);
                data = [0; MAX_DATA];
                data[0] = e as u8;
                1
            }
        };
        Frame::new(
            q.kind | 0x80,
            q.session,
            q.sequence,
            q.context,
            &data[..len],
        )
        .unwrap()
    }
    fn execute(
        &mut self,
        q: &Frame,
        io: &mut impl Io,
        data: &mut [u8; MAX_DATA],
    ) -> Result<usize, Status> {
        if q.len as usize > MAX_DATA || q.data[q.len as usize..].iter().any(|&v| v != 0) {
            return Err(Status::Shape);
        }
        if q.kind == HELLO {
            if self.armed.is_some()
                || q.len != 0
                || q.sequence != 0
                || q.session != [0; 16]
                || q.context != [0; 32]
            {
                return Err(Status::State);
            }
            data[1..33].copy_from_slice(&self.fingerprint);
            data[33..37].copy_from_slice(&WIRING_REVISION.to_le_bytes());
            return Ok(37);
        }
        if q.kind == ARM_BENCH || q.kind == ARM_MANUAL {
            if self.armed.is_some() {
                return Err(Status::State);
            }
            if q.sequence != 1 || q.session == [0; 16] || q.context == [0; 32] {
                return Err(Status::Context);
            }
            if q.len != 2 || q.data[0] > 15 || q.data[1] > 15 {
                return Err(Status::Shape);
            }
            let mode = if q.kind == ARM_BENCH {
                Mode::Bench
            } else {
                Mode::Manual
            };
            io.configure(mode, q.data[0])?;
            self.armed = Some(Armed {
                mode,
                session: q.session,
                context: q.context,
                next: 2,
                offers: q.data[1],
                observed: false,
            });
            return Ok(1);
        }
        let a = self.armed.as_mut().ok_or(Status::State)?;
        if a.session != q.session || a.context != q.context {
            return Err(Status::Context);
        }
        if a.next != q.sequence {
            return Err(Status::Sequence);
        }
        a.next = a.next.checked_add(1).ok_or(Status::Sequence)?;
        if q.kind == CLOSE {
            if q.len != 0 {
                return Err(Status::Shape);
            }
            self.reset(io);
            return Ok(1);
        }
        let mask = match q.kind {
            BENCH => {
                if a.mode != Mode::Bench {
                    return Err(Status::Mode);
                }
                if q.len != 2 || q.data[0] > 31 || q.data[1] > 15 {
                    return Err(Status::Shape);
                }
                io.drive(q.data[0], q.data[1])?;
                0xff
            }
            OBSERVE => {
                if a.mode != Mode::Manual || a.observed {
                    return Err(Status::Mode);
                }
                if q.len != 9 || q.data[0] > 3 {
                    return Err(Status::Shape);
                }
                if a.offers & (1 << q.data[0]) == 0 {
                    return Err(Status::Offer);
                }
                // Consume before sampling: an ambiguous read is never retried.
                a.observed = true;
                1 << (4 + q.data[0])
            }
            _ => return Err(Status::Shape),
        };
        let start = io.now_us();
        io.delay_us(SETTLE_US);
        let first = io.sample()? & mask;
        for _ in 0..2 {
            io.delay_us(SAMPLE_INTERVAL_US);
            if io.sample()? & mask != first {
                return Err(Status::Unstable);
            }
        }
        let elapsed = io.now_us().checked_sub(start).ok_or(Status::Io)?;
        data[1] = if q.kind == OBSERVE {
            u8::from(first != 0)
        } else {
            first
        };
        data[2] = 3;
        data[3..11].copy_from_slice(&elapsed.to_le_bytes());
        if q.kind == BENCH {
            data[11..13].copy_from_slice(&q.data[..2]);
            Ok(13)
        } else {
            data[11..19].copy_from_slice(&q.data[1..9]);
            Ok(19)
        }
    }
}
