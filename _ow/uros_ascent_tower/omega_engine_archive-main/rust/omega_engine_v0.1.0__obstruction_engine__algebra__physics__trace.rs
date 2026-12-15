//! Trace pairing / trace-class structure.

pub trait Trace {
    type Output;

    fn trace(&self) -> Self::Output;
}

pub trait TracePairing<Rhs = Self> {
    type Output;

    fn trace_pairing(&self, rhs: &Rhs) -> Self::Output;
}
