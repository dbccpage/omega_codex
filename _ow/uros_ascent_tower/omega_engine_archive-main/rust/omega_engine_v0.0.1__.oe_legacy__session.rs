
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
