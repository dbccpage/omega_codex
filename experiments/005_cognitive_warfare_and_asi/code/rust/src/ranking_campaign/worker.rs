use super::{encoded, Clock, Result};
use serde_json::{json, Value};
use std::{
    io::{BufRead, BufReader, Read, Write},
    path::Path,
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    sync::mpsc::{self, Receiver, RecvTimeoutError, Sender},
    thread::{self, JoinHandle},
    time::Duration,
};

#[path = "../bin/audit_cogwar/strict_json.rs"]
mod strict_json;

const FRAME_LIMIT: usize = 200_000;
const DEADLINE: Duration = Duration::from_secs(5);

type Packet = std::result::Result<Value, &'static str>;

pub(super) struct Worker {
    process: Child,
    requests: Option<Sender<Vec<u8>>>,
    replies: Receiver<Packet>,
    transport: Option<JoinHandle<()>>,
    pub startup: Value,
}

impl Worker {
    pub fn start(program: &Path) -> Result<Self> {
        let clock = Clock::start()?;
        let mut process = Command::new(program)
            .arg("--worker")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let stdin = process.stdin.take().expect("piped worker stdin");
        let stdout = process.stdout.take().expect("piped worker stdout");
        let (requests, incoming) = mpsc::channel();
        let (outgoing, replies) = mpsc::channel();
        let transport = match thread::Builder::new()
            .name("ranking-worker-transport".into())
            .spawn(move || transfer(stdin, stdout, incoming, outgoing))
        {
            Ok(transport) => transport,
            Err(error) => {
                let _ = process.kill();
                let _ = process.wait();
                return Err(error.into());
            }
        };
        let mut worker = Self {
            process,
            requests: Some(requests),
            replies,
            transport: Some(transport),
            startup: Value::Null,
        };
        let ready = worker
            .receive()
            .map_err(|error| format!("worker handshake: {error}"))?;
        if ready != json!({"ready": true}) {
            return Err("worker handshake".into());
        }
        let (wall_ns, host_cpu_ns) = clock.elapsed()?;
        worker.startup = json!({"wall_ns": wall_ns, "host_cpu_ns": host_cpu_ns});
        Ok(worker)
    }

    pub fn request(&mut self, request: &Value) -> Packet {
        let received = self.send(request).and_then(|()| self.receive());
        if received.is_err() {
            self.close();
        }
        received
    }

    fn send(&self, request: &Value) -> std::result::Result<(), &'static str> {
        let requests = self.requests.as_ref().ok_or("transport")?;
        let mut frame = encoded(request).map_err(|_| "protocol")?.into_bytes();
        if frame.len() > FRAME_LIMIT {
            return Err("protocol");
        }
        frame.push(b'\n');
        requests.send(frame).map_err(|_| "transport")
    }

    fn receive(&self) -> Packet {
        match self.replies.recv_timeout(DEADLINE) {
            Ok(packet) => packet,
            Err(RecvTimeoutError::Timeout) => Err("timeout"),
            Err(RecvTimeoutError::Disconnected) => Err("transport"),
        }
    }

    fn close(&mut self) {
        if let Some(transport) = self.transport.take() {
            self.requests.take();
            let _ = self.process.kill();
            let _ = self.process.wait();
            let _ = transport.join();
        }
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        self.close();
    }
}

fn read_packet(input: &mut impl BufRead) -> Packet {
    let mut frame = Vec::new();
    input
        .take(FRAME_LIMIT as u64 + 1)
        .read_until(b'\n', &mut frame)
        .map_err(|_| "transport")?;
    if frame.is_empty() || frame.len() > FRAME_LIMIT {
        return Err("protocol");
    }
    let text = std::str::from_utf8(&frame).map_err(|_| "protocol")?;
    strict_json::parse(text).map_err(|_| "protocol")
}

fn transfer(
    mut input: ChildStdin,
    output: ChildStdout,
    requests: Receiver<Vec<u8>>,
    replies: Sender<Packet>,
) {
    let mut output = BufReader::new(output);
    let handshake = read_packet(&mut output);
    let failed = handshake.is_err();
    if replies.send(handshake).is_err() || failed {
        return;
    }
    for request in requests {
        let received = input
            .write_all(&request)
            .and_then(|()| input.flush())
            .map_err(|_| "transport")
            .and_then(|()| read_packet(&mut output));
        let failed = received.is_err();
        if replies.send(received).is_err() || failed {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn worker_frame_enforces_the_protocol_bounds() {
        assert_eq!(
            read_packet(&mut b"{\"ready\":true}\n".as_slice()),
            Ok(json!({"ready": true}))
        );
        assert_eq!(read_packet(&mut b"".as_slice()), Err("protocol"));
        assert_eq!(read_packet(&mut b"not JSON\n".as_slice()), Err("protocol"));
        assert_eq!(
            read_packet(&mut b"{\"ready\":true,\"ready\":false}\n".as_slice()),
            Err("protocol")
        );
        assert_eq!(
            read_packet(&mut b"{\"number\":NaN}\n".as_slice()),
            Err("protocol")
        );
        let oversize = vec![b' '; FRAME_LIMIT + 1];
        assert_eq!(read_packet(&mut oversize.as_slice()), Err("protocol"));
    }
}
