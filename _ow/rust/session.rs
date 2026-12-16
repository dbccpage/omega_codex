// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__session.rs bytes=14192 sha256=e1efc44028e5ca01bdbf478e221c3d0746de53565250723fb0c72b3bb2867e3a
//! --- yaml
//! title: session
//! file_name: session.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/session.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! lambda: L161
//! tower_address: ascent/lambdas/l161/session.rs
//! content_hash: 60b6aeea4a9112a3789b98e91ff997c4d3ac0ac9cd22fba4766cc48ddd7ced2c
//! version: 1
//! ---
//! Session Types for Typed Concurrency (C: The Protocol Enforcer)
//!
//! Unstructured message passing causes deadlocks and "protocol violations"
//! that manifest as confusing physics errors in fermion computations.
//!
//! Session types enforce the protocol at the *type level*:
//!   - The type of a channel encodes what operation comes next
//!   - Sending when you should receive is a compile-time error
//!   - Closing a channel that still has pending messages is impossible
//!
//! Protocol grammar:
//!   S ::= Send<T, S>     (send value of type T, then continue with S)
//!       | Recv<T, S>     (receive value of type T, then continue with S)
//!       | Choose<S1, S2> (offer two continuations to peer)
//!       | Offer<S1, S2>  (accept peer's choice of continuation)
//!       | Close          (session is done, channel can be dropped)
//!
//! Duality: every protocol has a dual (peer's view):
//!   Dual(Send<T, S>) = Recv<T, Dual(S)>
//!   Dual(Recv<T, S>) = Send<T, Dual(S)>
//!   Dual(Close)      = Close
//!
//! Example fermion computation protocol:
//!   type FermionProtocol = Send<Hamiltonian, Recv<QubitMap, Send<MagicGap, Close>>>;
//!   //  Client sends Hamiltonian -> receives QubitMap -> sends MagicGap -> done.
//!
//! Affine types: Rust's ownership system makes channels affine by default.
//! A `Chan<S>` is consumed by each send/recv, returning a `Chan<S'>` for
//! the continuation — preventing reuse.

use std::marker::PhantomData;
use std::sync::mpsc;

// NOTE: Our protocol types `Send`/`Recv` shadow `std::marker::Send`.
// Inside this module, use `std::marker::Send` for the trait bound explicitly.

// ============================================================================
// Protocol type-level grammar
// ============================================================================

/// Send a value of type `T`, then continue with protocol `S`.
pub struct Send<T, S>(PhantomData<(T, S)>);

/// Receive a value of type `T`, then continue with protocol `S`.
pub struct Recv<T, S>(PhantomData<(T, S)>);

/// Offer a choice between two protocol branches to the peer.
pub struct Choose<S1, S2>(PhantomData<(S1, S2)>);

/// Accept the peer's choice between two protocol branches.
pub struct Offer<S1, S2>(PhantomData<(S1, S2)>);

/// Session is complete. Channel can be safely dropped.
pub struct Close;

// ============================================================================
// Duality: every protocol has a dual (what the other side sees)
// ============================================================================

/// Compute the dual of a protocol.
///
/// This is implemented via a trait so the compiler can derive
/// the peer's protocol type automatically.
pub trait HasDual {
    type Dual;
}

impl<T, S: HasDual> HasDual for Send<T, S> {
    type Dual = Recv<T, S::Dual>;
}

impl<T, S: HasDual> HasDual for Recv<T, S> {
    type Dual = Send<T, S::Dual>;
}

impl<S1: HasDual, S2: HasDual> HasDual for Choose<S1, S2> {
    type Dual = Offer<S1::Dual, S2::Dual>;
}

impl<S1: HasDual, S2: HasDual> HasDual for Offer<S1, S2> {
    type Dual = Choose<S1::Dual, S2::Dual>;
}

impl HasDual for Close {
    type Dual = Close;
}

// ============================================================================
// Chan<S>: the session-typed channel
// ============================================================================

/// A session-typed channel in protocol state `S`.
///
/// Affine: consumed by each operation, returning a new `Chan<S'>`.
/// The underlying transport is `mpsc`, but the type system ensures
/// protocol compliance.
pub struct Chan<S> {
    tx: mpsc::Sender<Box<dyn std::any::Any + std::marker::Send>>,
    rx: mpsc::Receiver<Box<dyn std::any::Any + std::marker::Send>>,
    _protocol: PhantomData<S>,
}

impl<S> Chan<S> {
    /// Unsafe reinterpretation of protocol state (internal only).
    fn cast<S2>(self) -> Chan<S2> {
        Chan {
            tx: self.tx,
            rx: self.rx,
            _protocol: PhantomData,
        }
    }
}

/// Create a new session-typed channel pair.
///
/// Returns `(client, server)` where:
///   - `client` follows protocol `S`
///   - `server` follows protocol `Dual(S)`
pub fn session_channel<S: HasDual>() -> (Chan<S>, Chan<S::Dual>) {
    let (tx1, rx1) = mpsc::channel();
    let (tx2, rx2) = mpsc::channel();
    let client = Chan {
        tx: tx1,
        rx: rx2,
        _protocol: PhantomData,
    };
    let server = Chan {
        tx: tx2,
        rx: rx1,
        _protocol: PhantomData,
    };
    (client, server)
}

// ============================================================================
// Operations (each consumes Chan<S> and returns Chan<S'>)
// ============================================================================

/// Send a value on a `Chan<Send<T, S>>`, returning `Chan<S>`.
pub fn send<T: std::marker::Send + 'static, S>(
    chan: Chan<Send<T, S>>,
    value: T,
) -> Result<Chan<S>, SessionError> {
    chan.tx
        .send(Box::new(value))
        .map_err(|_| SessionError::Disconnected)?;
    Ok(chan.cast())
}

/// Receive a value from a `Chan<Recv<T, S>>`, returning `(T, Chan<S>)`.
pub fn recv<T: std::marker::Send + 'static, S>(
    chan: Chan<Recv<T, S>>,
) -> Result<(T, Chan<S>), SessionError> {
    let boxed = chan.rx.recv().map_err(|_| SessionError::Disconnected)?;
    let value = *boxed
        .downcast::<T>()
        .map_err(|_| SessionError::TypeMismatch)?;
    Ok((value, chan.cast()))
}

/// Close a `Chan<Close>`, completing the session.
pub fn close(chan: Chan<Close>) -> Result<(), SessionError> {
    drop(chan);
    Ok(())
}

/// Offer a choice: select the left branch.
pub fn choose_left<S1, S2>(chan: Chan<Choose<S1, S2>>) -> Result<Chan<S1>, SessionError> {
    chan.tx
        .send(Box::new(true))
        .map_err(|_| SessionError::Disconnected)?;
    Ok(chan.cast())
}

/// Offer a choice: select the right branch.
pub fn choose_right<S1, S2>(chan: Chan<Choose<S1, S2>>) -> Result<Chan<S2>, SessionError> {
    chan.tx
        .send(Box::new(false))
        .map_err(|_| SessionError::Disconnected)?;
    Ok(chan.cast())
}

/// Accept the peer's choice between two branches.
pub enum Branch<S1, S2> {
    Left(Chan<S1>),
    Right(Chan<S2>),
}

/// Accept a choice on an `Offer<S1, S2>` channel.
pub fn offer<S1, S2>(chan: Chan<Offer<S1, S2>>) -> Result<Branch<S1, S2>, SessionError> {
    let boxed = chan.rx.recv().map_err(|_| SessionError::Disconnected)?;
    let is_left = *boxed
        .downcast::<bool>()
        .map_err(|_| SessionError::TypeMismatch)?;
    if is_left {
        Ok(Branch::Left(chan.cast()))
    } else {
        Ok(Branch::Right(chan.cast()))
    }
}

// ============================================================================
// Error types
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SessionError {
    /// The other end of the channel was dropped.
    Disconnected,
    /// Received a value of unexpected type (should be impossible with correct usage).
    TypeMismatch,
}

impl std::fmt::Display for SessionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SessionError::Disconnected => write!(f, "session peer disconnected"),
            SessionError::TypeMismatch => write!(f, "session type mismatch (internal error)"),
        }
    }
}

impl std::error::Error for SessionError {}

// ============================================================================
// Type aliases for fermion computation protocols
// ============================================================================

/// Protocol for Majorana mapping: send Hamiltonian terms, receive QubitMap.
///
/// Client: Send<Vec<(usize, usize, f64)>, Recv<Vec<(usize, usize, f64, f64)>, Close>>
pub type MajoranaProtocol = Send<
    Vec<(usize, usize, f64)>, // Hamiltonian h_matrix
    Recv<
        Vec<(usize, usize, f64, f64)>, // Qubit Hamiltonian entries
        Close,
    >,
>;

/// Protocol for Wick checking: send correlator data, receive magic result.
pub type WickProtocol = Send<
    (f64, Vec<(i32, i32, f64)>), // (four_point_value, two_point_triples)
    Recv<(bool, f64), Close>,    // (is_gaussian, magic_gap)
>;

/// Protocol with branching: choose JW or BK transform.
pub type TransformChoice = Choose<
    MajoranaProtocol, // Left = Jordan-Wigner
    MajoranaProtocol, // Right = Bravyi-Kitaev
>;

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::thread;

    #[test]
    fn test_send_recv_close() {
        // Protocol: Send<i32, Recv<String, Close>>
        type P = Send<i32, Recv<String, Close>>;

        let (client, server) = session_channel::<P>();

        let server_handle = thread::spawn(move || {
            // Server sees: Recv<i32, Send<String, Close>>
            let (val, server) = recv::<i32, _>(server).unwrap();
            assert_eq!(val, 42);
            let server = send(server, format!("got {}", val)).unwrap();
            close(server).unwrap();
        });

        let client = send(client, 42).unwrap();
        let (reply, client) = recv::<String, _>(client).unwrap();
        assert_eq!(reply, "got 42");
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_multiple_rounds() {
        // Protocol: Send<f64, Send<f64, Recv<f64, Close>>>
        type P = Send<f64, Send<f64, Recv<f64, Close>>>;

        let (client, server) = session_channel::<P>();

        let server_handle = thread::spawn(move || {
            let (a, server) = recv::<f64, _>(server).unwrap();
            let (b, server) = recv::<f64, _>(server).unwrap();
            let server = send(server, a + b).unwrap();
            close(server).unwrap();
        });

        let client = send(client, 3.0).unwrap();
        let client = send(client, 4.0).unwrap();
        let (sum, client) = recv::<f64, _>(client).unwrap();
        assert!((sum - 7.0).abs() < 1e-10);
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_choose_left_branch() {
        // Protocol: Choose<Send<i32, Close>, Send<String, Close>>
        type P = Choose<Send<i32, Close>, Send<String, Close>>;

        let (client, server) = session_channel::<P>();

        let server_handle = thread::spawn(move || {
            // Server sees: Offer<Recv<i32, Close>, Recv<String, Close>>
            match offer(server).unwrap() {
                Branch::Left(s) => {
                    let (val, s) = recv::<i32, _>(s).unwrap();
                    assert_eq!(val, 99);
                    close(s).unwrap();
                }
                Branch::Right(_) => panic!("expected left branch"),
            }
        });

        let client = choose_left::<Send<i32, Close>, Send<String, Close>>(client).unwrap();
        let client = send(client, 99).unwrap();
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_choose_right_branch() {
        type P = Choose<Send<i32, Close>, Send<String, Close>>;

        let (client, server) = session_channel::<P>();

        let server_handle = thread::spawn(move || match offer(server).unwrap() {
            Branch::Left(_) => panic!("expected right branch"),
            Branch::Right(s) => {
                let (val, s) = recv::<String, _>(s).unwrap();
                assert_eq!(val, "hello");
                close(s).unwrap();
            }
        });

        let client = choose_right::<Send<i32, Close>, Send<String, Close>>(client).unwrap();
        let client = send(client, "hello".to_string()).unwrap();
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_fermion_protocol_simulation() {
        // Simulate the MajoranaProtocol: send Hamiltonian, receive QubitMap
        let (client, server) = session_channel::<MajoranaProtocol>();

        let server_handle = thread::spawn(move || {
            let (h_matrix, server) = recv::<Vec<(usize, usize, f64)>, _>(server).unwrap();
            // "Transform" the Hamiltonian (mock)
            let qubit_entries: Vec<(usize, usize, f64, f64)> =
                h_matrix.iter().map(|&(i, j, v)| (i, j, v, 0.0)).collect();
            let server = send(server, qubit_entries).unwrap();
            close(server).unwrap();
        });

        let h = vec![(0, 1, 1.0), (1, 0, 1.0)];
        let client = send(client, h).unwrap();
        let (qubit_h, client) = recv::<Vec<(usize, usize, f64, f64)>, _>(client).unwrap();
        assert_eq!(qubit_h.len(), 2);
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_duality_is_symmetric() {
        // Compile-time check: Dual(Dual(P)) = P for a concrete protocol
        fn assert_same_type<T>(_a: &T, _b: &T) {}

        // For Close: Dual(Close) = Close
        let _: PhantomData<<Close as HasDual>::Dual> = PhantomData::<Close>;

        // For Send<i32, Close>: Dual = Recv<i32, Close>
        let _: PhantomData<<<Send<i32, Close> as HasDual>::Dual as HasDual>::Dual> =
            PhantomData::<Send<i32, Close>>;
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__session.rs
// --- begin source: omega_engine_v0/session.rs bytes=13992 sha256=e9e0037336e8082453fc97a5223da6df7f0d19e4fcd315f25a2b90e38e7a54ad
//! --- yaml
//! title: session
//! file_name: session.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/session.rs
//! status: Useful
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! Session Types for Typed Concurrency (C: The Protocol Enforcer)
//!
//! Unstructured message passing causes deadlocks and "protocol violations"
//! that manifest as confusing physics errors in fermion computations.
//!
//! Session types enforce the protocol at the *type level*:
//!   - The type of a channel encodes what operation comes next
//!   - Sending when you should receive is a compile-time error
//!   - Closing a channel that still has pending messages is impossible
//!
//! Protocol grammar:
//!   S ::= Send<T, S>     (send value of type T, then continue with S)
//!       | Recv<T, S>     (receive value of type T, then continue with S)
//!       | Choose<S1, S2> (offer two continuations to peer)
//!       | Offer<S1, S2>  (accept peer's choice of continuation)
//!       | Close          (session is done, channel can be dropped)
//!
//! Duality: every protocol has a dual (peer's view):
//!   Dual(Send<T, S>) = Recv<T, Dual(S)>
//!   Dual(Recv<T, S>) = Send<T, Dual(S)>
//!   Dual(Close)      = Close
//!
//! Example fermion computation protocol:
//!   type FermionProtocol = Send<Hamiltonian, Recv<QubitMap, Send<MagicGap, Close>>>;
//!   //  Client sends Hamiltonian → receives QubitMap → sends MagicGap → done.
//!
//! Affine types: Rust's ownership system makes channels affine by default.
//! A `Chan<S>` is consumed by each send/recv, returning a `Chan<S'>` for
//! the continuation — preventing reuse.

use std::marker::PhantomData;
use std::sync::mpsc;

// NOTE: Our protocol types `Send`/`Recv` shadow `std::marker::Send`.
// Inside this module, use `std::marker::Send` for the trait bound explicitly.

// ============================================================================
// Protocol type-level grammar
// ============================================================================

/// Send a value of type `T`, then continue with protocol `S`.
pub struct Send<T, S>(PhantomData<(T, S)>);

/// Receive a value of type `T`, then continue with protocol `S`.
pub struct Recv<T, S>(PhantomData<(T, S)>);

/// Offer a choice between two protocol branches to the peer.
pub struct Choose<S1, S2>(PhantomData<(S1, S2)>);

/// Accept the peer's choice between two protocol branches.
pub struct Offer<S1, S2>(PhantomData<(S1, S2)>);

/// Session is complete. Channel can be safely dropped.
pub struct Close;

// ============================================================================
// Duality: every protocol has a dual (what the other side sees)
// ============================================================================

/// Compute the dual of a protocol.
///
/// This is implemented via a trait so the compiler can derive
/// the peer's protocol type automatically.
pub trait HasDual {
    type Dual;
}

impl<T, S: HasDual> HasDual for Send<T, S> {
    type Dual = Recv<T, S::Dual>;
}

impl<T, S: HasDual> HasDual for Recv<T, S> {
    type Dual = Send<T, S::Dual>;
}

impl<S1: HasDual, S2: HasDual> HasDual for Choose<S1, S2> {
    type Dual = Offer<S1::Dual, S2::Dual>;
}

impl<S1: HasDual, S2: HasDual> HasDual for Offer<S1, S2> {
    type Dual = Choose<S1::Dual, S2::Dual>;
}

impl HasDual for Close {
    type Dual = Close;
}

// ============================================================================
// Chan<S>: the session-typed channel
// ============================================================================

/// A session-typed channel in protocol state `S`.
///
/// Affine: consumed by each operation, returning a new `Chan<S'>`.
/// The underlying transport is `mpsc`, but the type system ensures
/// protocol compliance.
pub struct Chan<S> {
    tx: mpsc::Sender<Box<dyn std::any::Any + std::marker::Send>>,
    rx: mpsc::Receiver<Box<dyn std::any::Any + std::marker::Send>>,
    _protocol: PhantomData<S>,
}

impl<S> Chan<S> {
    /// Unsafe reinterpretation of protocol state (internal only).
    fn cast<S2>(self) -> Chan<S2> {
        Chan {
            tx: self.tx,
            rx: self.rx,
            _protocol: PhantomData,
        }
    }
}

/// Create a new session-typed channel pair.
///
/// Returns `(client, server)` where:
///   - `client` follows protocol `S`
///   - `server` follows protocol `Dual(S)`
pub fn session_channel<S: HasDual>() -> (Chan<S>, Chan<S::Dual>) {
    let (tx1, rx1) = mpsc::channel();
    let (tx2, rx2) = mpsc::channel();
    let client = Chan { tx: tx1, rx: rx2, _protocol: PhantomData };
    let server = Chan { tx: tx2, rx: rx1, _protocol: PhantomData };
    (client, server)
}

// ============================================================================
// Operations (each consumes Chan<S> and returns Chan<S'>)
// ============================================================================

/// Send a value on a `Chan<Send<T, S>>`, returning `Chan<S>`.
pub fn send<T: std::marker::Send + 'static, S>(chan: Chan<Send<T, S>>, value: T) -> Result<Chan<S>, SessionError> {
    chan.tx.send(Box::new(value))
        .map_err(|_| SessionError::Disconnected)?;
    Ok(chan.cast())
}

/// Receive a value from a `Chan<Recv<T, S>>`, returning `(T, Chan<S>)`.
pub fn recv<T: std::marker::Send + 'static, S>(chan: Chan<Recv<T, S>>) -> Result<(T, Chan<S>), SessionError> {
    let boxed = chan.rx.recv()
        .map_err(|_| SessionError::Disconnected)?;
    let value = *boxed.downcast::<T>()
        .map_err(|_| SessionError::TypeMismatch)?;
    Ok((value, chan.cast()))
}

/// Close a `Chan<Close>`, completing the session.
pub fn close(chan: Chan<Close>) -> Result<(), SessionError> {
    drop(chan);
    Ok(())
}

/// Offer a choice: select the left branch.
pub fn choose_left<S1, S2>(chan: Chan<Choose<S1, S2>>) -> Result<Chan<S1>, SessionError> {
    chan.tx.send(Box::new(true))
        .map_err(|_| SessionError::Disconnected)?;
    Ok(chan.cast())
}

/// Offer a choice: select the right branch.
pub fn choose_right<S1, S2>(chan: Chan<Choose<S1, S2>>) -> Result<Chan<S2>, SessionError> {
    chan.tx.send(Box::new(false))
        .map_err(|_| SessionError::Disconnected)?;
    Ok(chan.cast())
}

/// Accept the peer's choice between two branches.
pub enum Branch<S1, S2> {
    Left(Chan<S1>),
    Right(Chan<S2>),
}

/// Accept a choice on an `Offer<S1, S2>` channel.
pub fn offer<S1, S2>(chan: Chan<Offer<S1, S2>>) -> Result<Branch<S1, S2>, SessionError> {
    let boxed = chan.rx.recv()
        .map_err(|_| SessionError::Disconnected)?;
    let is_left = *boxed.downcast::<bool>()
        .map_err(|_| SessionError::TypeMismatch)?;
    if is_left {
        Ok(Branch::Left(chan.cast()))
    } else {
        Ok(Branch::Right(chan.cast()))
    }
}

// ============================================================================
// Error types
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SessionError {
    /// The other end of the channel was dropped.
    Disconnected,
    /// Received a value of unexpected type (should be impossible with correct usage).
    TypeMismatch,
}

impl std::fmt::Display for SessionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SessionError::Disconnected => write!(f, "session peer disconnected"),
            SessionError::TypeMismatch => write!(f, "session type mismatch (internal error)"),
        }
    }
}

impl std::error::Error for SessionError {}

// ============================================================================
// Type aliases for fermion computation protocols
// ============================================================================

/// Protocol for Majorana mapping: send Hamiltonian terms, receive QubitMap.
///
/// Client: Send<Vec<(usize, usize, f64)>, Recv<Vec<(usize, usize, f64, f64)>, Close>>
pub type MajoranaProtocol = Send<
    Vec<(usize, usize, f64)>,          // Hamiltonian h_matrix
    Recv<
        Vec<(usize, usize, f64, f64)>, // Qubit Hamiltonian entries
        Close,
    >,
>;

/// Protocol for Wick checking: send correlator data, receive magic result.
pub type WickProtocol = Send<
    (f64, Vec<(i32, i32, f64)>),  // (four_point_value, two_point_triples)
    Recv<(bool, f64), Close>,     // (is_gaussian, magic_gap)
>;

/// Protocol with branching: choose JW or BK transform.
pub type TransformChoice = Choose<
    MajoranaProtocol,  // Left = Jordan-Wigner
    MajoranaProtocol,  // Right = Bravyi-Kitaev
>;

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::thread;

    #[test]
    fn test_send_recv_close() {
        // Protocol: Send<i32, Recv<String, Close>>
        type P = Send<i32, Recv<String, Close>>;

        let (client, server) = session_channel::<P>();

        let server_handle = thread::spawn(move || {
            // Server sees: Recv<i32, Send<String, Close>>
            let (val, server) = recv::<i32, _>(server).unwrap();
            assert_eq!(val, 42);
            let server = send(server, format!("got {}", val)).unwrap();
            close(server).unwrap();
        });

        let client = send(client, 42).unwrap();
        let (reply, client) = recv::<String, _>(client).unwrap();
        assert_eq!(reply, "got 42");
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_multiple_rounds() {
        // Protocol: Send<f64, Send<f64, Recv<f64, Close>>>
        type P = Send<f64, Send<f64, Recv<f64, Close>>>;

        let (client, server) = session_channel::<P>();

        let server_handle = thread::spawn(move || {
            let (a, server) = recv::<f64, _>(server).unwrap();
            let (b, server) = recv::<f64, _>(server).unwrap();
            let server = send(server, a + b).unwrap();
            close(server).unwrap();
        });

        let client = send(client, 3.0).unwrap();
        let client = send(client, 4.0).unwrap();
        let (sum, client) = recv::<f64, _>(client).unwrap();
        assert!((sum - 7.0).abs() < 1e-10);
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_choose_left_branch() {
        // Protocol: Choose<Send<i32, Close>, Send<String, Close>>
        type P = Choose<Send<i32, Close>, Send<String, Close>>;

        let (client, server) = session_channel::<P>();

        let server_handle = thread::spawn(move || {
            // Server sees: Offer<Recv<i32, Close>, Recv<String, Close>>
            match offer(server).unwrap() {
                Branch::Left(s) => {
                    let (val, s) = recv::<i32, _>(s).unwrap();
                    assert_eq!(val, 99);
                    close(s).unwrap();
                }
                Branch::Right(_) => panic!("expected left branch"),
            }
        });

        let client = choose_left::<Send<i32, Close>, Send<String, Close>>(client).unwrap();
        let client = send(client, 99).unwrap();
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_choose_right_branch() {
        type P = Choose<Send<i32, Close>, Send<String, Close>>;

        let (client, server) = session_channel::<P>();

        let server_handle = thread::spawn(move || {
            match offer(server).unwrap() {
                Branch::Left(_) => panic!("expected right branch"),
                Branch::Right(s) => {
                    let (val, s) = recv::<String, _>(s).unwrap();
                    assert_eq!(val, "hello");
                    close(s).unwrap();
                }
            }
        });

        let client = choose_right::<Send<i32, Close>, Send<String, Close>>(client).unwrap();
        let client = send(client, "hello".to_string()).unwrap();
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_fermion_protocol_simulation() {
        // Simulate the MajoranaProtocol: send Hamiltonian, receive QubitMap
        let (client, server) = session_channel::<MajoranaProtocol>();

        let server_handle = thread::spawn(move || {
            let (h_matrix, server) = recv::<Vec<(usize, usize, f64)>, _>(server).unwrap();
            // "Transform" the Hamiltonian (mock)
            let qubit_entries: Vec<(usize, usize, f64, f64)> = h_matrix.iter()
                .map(|&(i, j, v)| (i, j, v, 0.0))
                .collect();
            let server = send(server, qubit_entries).unwrap();
            close(server).unwrap();
        });

        let h = vec![(0, 1, 1.0), (1, 0, 1.0)];
        let client = send(client, h).unwrap();
        let (qubit_h, client) = recv::<Vec<(usize, usize, f64, f64)>, _>(client).unwrap();
        assert_eq!(qubit_h.len(), 2);
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_duality_is_symmetric() {
        // Compile-time check: Dual(Dual(P)) = P for a concrete protocol
        fn assert_same_type<T>(_a: &T, _b: &T) {}

        // For Close: Dual(Close) = Close
        let _: PhantomData<<Close as HasDual>::Dual> = PhantomData::<Close>;

        // For Send<i32, Close>: Dual = Recv<i32, Close>
        let _: PhantomData<<<Send<i32, Close> as HasDual>::Dual as HasDual>::Dual> =
            PhantomData::<Send<i32, Close>>;
    }
}
// --- end source: omega_engine_v0/session.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__session.rs bytes=8340 sha256=005c48abf41f36b3d89168604802c956ef0b3f0648d11e1571cca6d182cc3e56

use std::marker::PhantomData;
use std::sync::mpsc;

pub struct Send<T, S>(PhantomData<(T, S)>);

pub struct Recv<T, S>(PhantomData<(T, S)>);

pub struct Choose<S1, S2>(PhantomData<(S1, S2)>);

pub struct Offer<S1, S2>(PhantomData<(S1, S2)>);

pub struct Close;

pub trait HasDual {
    type Dual;
}

impl<T, S: HasDual> HasDual for Send<T, S> {
    type Dual = Recv<T, S::Dual>;
}

impl<T, S: HasDual> HasDual for Recv<T, S> {
    type Dual = Send<T, S::Dual>;
}

impl<S1: HasDual, S2: HasDual> HasDual for Choose<S1, S2> {
    type Dual = Offer<S1::Dual, S2::Dual>;
}

impl<S1: HasDual, S2: HasDual> HasDual for Offer<S1, S2> {
    type Dual = Choose<S1::Dual, S2::Dual>;
}

impl HasDual for Close {
    type Dual = Close;
}

pub struct Chan<S> {
    tx: mpsc::Sender<Box<dyn std::any::Any + std::marker::Send>>,
    rx: mpsc::Receiver<Box<dyn std::any::Any + std::marker::Send>>,
    _protocol: PhantomData<S>,
}

impl<S> Chan<S> {
    fn cast<S2>(self) -> Chan<S2> {
        Chan {
            tx: self.tx,
            rx: self.rx,
            _protocol: PhantomData,
        }
    }
}

pub fn session_channel<S: HasDual>() -> (Chan<S>, Chan<S::Dual>) {
    let (tx1, rx1) = mpsc::channel();
    let (tx2, rx2) = mpsc::channel();
    let client = Chan {
        tx: tx1,
        rx: rx2,
        _protocol: PhantomData,
    };
    let server = Chan {
        tx: tx2,
        rx: rx1,
        _protocol: PhantomData,
    };
    (client, server)
}

pub fn send<T: std::marker::Send + 'static, S>(
    chan: Chan<Send<T, S>>,
    value: T,
) -> Result<Chan<S>, SessionError> {
    chan.tx
        .send(Box::new(value))
        .map_err(|_| SessionError::Disconnected)?;
    Ok(chan.cast())
}

pub fn recv<T: std::marker::Send + 'static, S>(
    chan: Chan<Recv<T, S>>,
) -> Result<(T, Chan<S>), SessionError> {
    let boxed = chan.rx.recv().map_err(|_| SessionError::Disconnected)?;
    let value = *boxed
        .downcast::<T>()
        .map_err(|_| SessionError::TypeMismatch)?;
    Ok((value, chan.cast()))
}

pub fn close(chan: Chan<Close>) -> Result<(), SessionError> {
    drop(chan);
    Ok(())
}

pub fn choose_left<S1, S2>(chan: Chan<Choose<S1, S2>>) -> Result<Chan<S1>, SessionError> {
    chan.tx
        .send(Box::new(true))
        .map_err(|_| SessionError::Disconnected)?;
    Ok(chan.cast())
}

pub fn choose_right<S1, S2>(chan: Chan<Choose<S1, S2>>) -> Result<Chan<S2>, SessionError> {
    chan.tx
        .send(Box::new(false))
        .map_err(|_| SessionError::Disconnected)?;
    Ok(chan.cast())
}

pub enum Branch<S1, S2> {
    Left(Chan<S1>),
    Right(Chan<S2>),
}

pub fn offer<S1, S2>(chan: Chan<Offer<S1, S2>>) -> Result<Branch<S1, S2>, SessionError> {
    let boxed = chan.rx.recv().map_err(|_| SessionError::Disconnected)?;
    let is_left = *boxed
        .downcast::<bool>()
        .map_err(|_| SessionError::TypeMismatch)?;
    if is_left {
        Ok(Branch::Left(chan.cast()))
    } else {
        Ok(Branch::Right(chan.cast()))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SessionError {
    Disconnected,
    TypeMismatch,
}

impl std::fmt::Display for SessionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SessionError::Disconnected => write!(f, "session peer disconnected"),
            SessionError::TypeMismatch => write!(f, "session type mismatch (internal error)"),
        }
    }
}

impl std::error::Error for SessionError {}

pub type MajoranaProtocol = Send<
    Vec<(usize, usize, f64)>, // Hamiltonian h_matrix
    Recv<
        Vec<(usize, usize, f64, f64)>, // Qubit Hamiltonian entries
        Close,
    >,
>;

pub type WickProtocol = Send<
    (f64, Vec<(i32, i32, f64)>), // (four_point_value, two_point_triples)
    Recv<(bool, f64), Close>,    // (is_gaussian, magic_gap)
>;

pub type TransformChoice = Choose<
    MajoranaProtocol, // Left = Jordan-Wigner
    MajoranaProtocol, // Right = Bravyi-Kitaev
>;

#[cfg(test)]
mod tests {
    use super::*;
    use std::thread;

    #[test]
    fn test_send_recv_close() {
        type P = Send<i32, Recv<String, Close>>;

        let (client, server) = session_channel::<P>();

        let server_handle = thread::spawn(move || {
            let (val, server) = recv::<i32, _>(server).unwrap();
            assert_eq!(val, 42);
            let server = send(server, format!("got {}", val)).unwrap();
            close(server).unwrap();
        });

        let client = send(client, 42).unwrap();
        let (reply, client) = recv::<String, _>(client).unwrap();
        assert_eq!(reply, "got 42");
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_multiple_rounds() {
        type P = Send<f64, Send<f64, Recv<f64, Close>>>;

        let (client, server) = session_channel::<P>();

        let server_handle = thread::spawn(move || {
            let (a, server) = recv::<f64, _>(server).unwrap();
            let (b, server) = recv::<f64, _>(server).unwrap();
            let server = send(server, a + b).unwrap();
            close(server).unwrap();
        });

        let client = send(client, 3.0).unwrap();
        let client = send(client, 4.0).unwrap();
        let (sum, client) = recv::<f64, _>(client).unwrap();
        assert!((sum - 7.0).abs() < 1e-10);
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_choose_left_branch() {
        type P = Choose<Send<i32, Close>, Send<String, Close>>;

        let (client, server) = session_channel::<P>();

        let server_handle = thread::spawn(move || {
            match offer(server).unwrap() {
                Branch::Left(s) => {
                    let (val, s) = recv::<i32, _>(s).unwrap();
                    assert_eq!(val, 99);
                    close(s).unwrap();
                }
                Branch::Right(_) => panic!("expected left branch"),
            }
        });

        let client = choose_left::<Send<i32, Close>, Send<String, Close>>(client).unwrap();
        let client = send(client, 99).unwrap();
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_choose_right_branch() {
        type P = Choose<Send<i32, Close>, Send<String, Close>>;

        let (client, server) = session_channel::<P>();

        let server_handle = thread::spawn(move || match offer(server).unwrap() {
            Branch::Left(_) => panic!("expected right branch"),
            Branch::Right(s) => {
                let (val, s) = recv::<String, _>(s).unwrap();
                assert_eq!(val, "hello");
                close(s).unwrap();
            }
        });

        let client = choose_right::<Send<i32, Close>, Send<String, Close>>(client).unwrap();
        let client = send(client, "hello".to_string()).unwrap();
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_fermion_protocol_simulation() {
        let (client, server) = session_channel::<MajoranaProtocol>();

        let server_handle = thread::spawn(move || {
            let (h_matrix, server) = recv::<Vec<(usize, usize, f64)>, _>(server).unwrap();
            let qubit_entries: Vec<(usize, usize, f64, f64)> =
                h_matrix.iter().map(|&(i, j, v)| (i, j, v, 0.0)).collect();
            let server = send(server, qubit_entries).unwrap();
            close(server).unwrap();
        });

        let h = vec![(0, 1, 1.0), (1, 0, 1.0)];
        let client = send(client, h).unwrap();
        let (qubit_h, client) = recv::<Vec<(usize, usize, f64, f64)>, _>(client).unwrap();
        assert_eq!(qubit_h.len(), 2);
        close(client).unwrap();

        server_handle.join().unwrap();
    }

    #[test]
    fn test_duality_is_symmetric() {
        fn assert_same_type<T>(_a: &T, _b: &T) {}

        let _: PhantomData<<Close as HasDual>::Dual> = PhantomData::<Close>;

        let _: PhantomData<<<Send<i32, Close> as HasDual>::Dual as HasDual>::Dual> =
            PhantomData::<Send<i32, Close>>;
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__session.rs
