// --- begin source: omega_engine_v0.1.0__omega_core__src__tcp_omega__frame.rs bytes=14901 sha256=cb8ad8fa848b42425ab600d61c8a4de1d87ebf5f0c8f6af4a993afb50d1e0bb4
//! TCP-Omega frame serializer/deserializer.
//!
//! Wire format (big-endian, network byte order):
//!
//! ```text
//! Offset  Size    Field
//! 0       1       Version (4 bits) + Flags (4 bits)
//! 1       2       Message Type (12 bits) + Reserved (4 bits)
//! 3       1       Simplicial Dimension
//! 4       4       Payload Length (big-endian u32)
//! 8       N       Payload (binary morphism content)
//! 8+N     32      Coboundary Signature (placeholder: 32 zero bytes for v0)
//! 8+N+32  32      HMAC-BLAKE3
//! ```
//!
//! Total overhead: 8 (header) + 64 (trailer) = 72 bytes per frame.
//! Maximum payload: 16 MiB (16,777,216 bytes).

/// Protocol version 0.0.0.0
const PROTOCOL_VERSION: u8 = 0;

/// Maximum payload size: 16 MiB
const MAX_PAYLOAD_SIZE: u32 = 16 * 1024 * 1024;

/// Header size in bytes
const HEADER_SIZE: usize = 8;

/// Trailer size in bytes (32 coboundary signature + 32 HMAC)
const TRAILER_SIZE: usize = 64;

/// HMAC key for v0 (placeholder -- in production this comes from key exchange)
const V0_HMAC_KEY: &[u8] = b"tcp-omega-v0-placeholder-hmac-key";

/// Message type codes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u16)]
pub enum MessageType {
    HandshakeInit = 0x001,
    HandshakeAck = 0x002,
    Heartbeat = 0x003,
    MorphismData = 0x010,
    MorphismCompose = 0x011,
    Query = 0x020,
    QueryResponse = 0x021,
    TeardownInit = 0x0F0,
    TeardownAck = 0x0F1,
    Error = 0x0FF,
}

impl MessageType {
    fn from_u16(v: u16) -> Result<Self, FrameError> {
        match v {
            0x001 => Ok(Self::HandshakeInit),
            0x002 => Ok(Self::HandshakeAck),
            0x003 => Ok(Self::Heartbeat),
            0x010 => Ok(Self::MorphismData),
            0x011 => Ok(Self::MorphismCompose),
            0x020 => Ok(Self::Query),
            0x021 => Ok(Self::QueryResponse),
            0x0F0 => Ok(Self::TeardownInit),
            0x0F1 => Ok(Self::TeardownAck),
            0x0FF => Ok(Self::Error),
            _ => Err(FrameError::UnknownMessageType(v)),
        }
    }
}

/// A TCP-Omega frame.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TcpOmegaFrame {
    /// Protocol version (4 bits, must be 0 for v0.0.0.0)
    pub version: u8,
    /// Flags (4 bits, reserved for future use)
    pub flags: u8,
    /// Message type
    pub message_type: MessageType,
    /// Simplicial dimension of the message content
    pub simplicial_dim: u8,
    /// Binary morphism payload (no JSON)
    pub payload: Vec<u8>,
    /// Coboundary signature (32 bytes, placeholder for v0)
    pub coboundary_signature: [u8; 32],
}

/// Frame serialization/deserialization errors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FrameError {
    /// Frame data is too short to contain a valid header + trailer
    TooShort { expected_min: usize, actual: usize },
    /// Payload exceeds maximum frame size
    PayloadTooLarge { size: u32, max: u32 },
    /// Unknown message type code
    UnknownMessageType(u16),
    /// Version mismatch
    VersionMismatch { expected: u8, actual: u8 },
    /// HMAC verification failed
    HmacMismatch,
    /// Payload length in header doesn't match actual data
    LengthMismatch { header_len: u32, actual_len: usize },
}

impl std::fmt::Display for FrameError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::TooShort { expected_min, actual } => {
                write!(f, "frame too short: need {} bytes, got {}", expected_min, actual)
            }
            Self::PayloadTooLarge { size, max } => {
                write!(f, "payload {} bytes exceeds max {} bytes", size, max)
            }
            Self::UnknownMessageType(t) => write!(f, "unknown message type: 0x{:03X}", t),
            Self::VersionMismatch { expected, actual } => {
                write!(f, "version mismatch: expected {}, got {}", expected, actual)
            }
            Self::HmacMismatch => write!(f, "HMAC verification failed"),
            Self::LengthMismatch { header_len, actual_len } => {
                write!(f, "length mismatch: header says {}, body has {}", header_len, actual_len)
            }
        }
    }
}

impl std::error::Error for FrameError {}

/// Serialize a `TcpOmegaFrame` into a byte vector.
///
/// Wire format: 8-byte header + N-byte payload + 32-byte coboundary + 32-byte HMAC.
pub fn serialize(frame: &TcpOmegaFrame) -> Result<Vec<u8>, FrameError> {
    let payload_len = frame.payload.len() as u32;
    if payload_len > MAX_PAYLOAD_SIZE {
        return Err(FrameError::PayloadTooLarge {
            size: payload_len,
            max: MAX_PAYLOAD_SIZE,
        });
    }

    let total_size = HEADER_SIZE + frame.payload.len() + TRAILER_SIZE;
    let mut buf = Vec::with_capacity(total_size);

    // Byte 0: version (4 high bits) + flags (4 low bits)
    buf.push((frame.version << 4) | (frame.flags & 0x0F));

    // Bytes 1-2: message_type (12 high bits) + reserved (4 low bits)
    let msg_type = frame.message_type as u16;
    buf.push((msg_type >> 4) as u8);
    buf.push(((msg_type & 0x0F) << 4) as u8);

    // Byte 3: simplicial dimension
    buf.push(frame.simplicial_dim);

    // Bytes 4-7: payload length (big-endian u32)
    buf.extend_from_slice(&payload_len.to_be_bytes());

    // Bytes 8..8+N: payload
    buf.extend_from_slice(&frame.payload);

    // Bytes 8+N..8+N+32: coboundary signature
    buf.extend_from_slice(&frame.coboundary_signature);

    // Bytes 8+N+32..8+N+64: HMAC-BLAKE3 over everything before it
    let hmac = compute_hmac(&buf);
    buf.extend_from_slice(&hmac);

    Ok(buf)
}

/// Deserialize bytes into a `TcpOmegaFrame`.
pub fn deserialize(data: &[u8]) -> Result<TcpOmegaFrame, FrameError> {
    let min_size = HEADER_SIZE + TRAILER_SIZE;
    if data.len() < min_size {
        return Err(FrameError::TooShort {
            expected_min: min_size,
            actual: data.len(),
        });
    }

    // Parse header
    let version = data[0] >> 4;
    let flags = data[0] & 0x0F;

    if version != PROTOCOL_VERSION {
        return Err(FrameError::VersionMismatch {
            expected: PROTOCOL_VERSION,
            actual: version,
        });
    }

    let msg_type_raw = ((data[1] as u16) << 4) | ((data[2] as u16) >> 4);
    let message_type = MessageType::from_u16(msg_type_raw)?;

    let simplicial_dim = data[3];

    let payload_len = u32::from_be_bytes([data[4], data[5], data[6], data[7]]);
    if payload_len > MAX_PAYLOAD_SIZE {
        return Err(FrameError::PayloadTooLarge {
            size: payload_len,
            max: MAX_PAYLOAD_SIZE,
        });
    }

    let expected_total = HEADER_SIZE + payload_len as usize + TRAILER_SIZE;
    if data.len() < expected_total {
        return Err(FrameError::TooShort {
            expected_min: expected_total,
            actual: data.len(),
        });
    }

    // Verify actual payload matches header
    let actual_payload_len = data.len() - HEADER_SIZE - TRAILER_SIZE;
    if actual_payload_len != payload_len as usize {
        return Err(FrameError::LengthMismatch {
            header_len: payload_len,
            actual_len: actual_payload_len,
        });
    }

    // Extract payload
    let payload_start = HEADER_SIZE;
    let payload_end = payload_start + payload_len as usize;
    let payload = data[payload_start..payload_end].to_vec();

    // Extract coboundary signature (32 bytes after payload)
    let sig_start = payload_end;
    let sig_end = sig_start + 32;
    let mut coboundary_signature = [0u8; 32];
    coboundary_signature.copy_from_slice(&data[sig_start..sig_end]);

    // Verify HMAC (last 32 bytes)
    let hmac_start = sig_end;
    let expected_hmac = compute_hmac(&data[..hmac_start]);
    if data[hmac_start..hmac_start + 32] != expected_hmac {
        return Err(FrameError::HmacMismatch);
    }

    Ok(TcpOmegaFrame {
        version,
        flags,
        message_type,
        simplicial_dim,
        payload,
        coboundary_signature,
    })
}

/// Compute HMAC-BLAKE3 over the given data.
fn compute_hmac(data: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new_keyed(&derive_hmac_key());
    hasher.update(data);
    *hasher.finalize().as_bytes()
}

/// Derive a 32-byte HMAC key from the placeholder key.
fn derive_hmac_key() -> [u8; 32] {
    *blake3::hash(V0_HMAC_KEY).as_bytes()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_frame(msg_type: MessageType, payload: Vec<u8>) -> TcpOmegaFrame {
        TcpOmegaFrame {
            version: PROTOCOL_VERSION,
            flags: 0,
            message_type: msg_type,
            simplicial_dim: 2,
            payload,
            coboundary_signature: [0u8; 32],
        }
    }

    #[test]
    fn test_roundtrip_empty_payload() {
        let frame = make_frame(MessageType::Heartbeat, vec![]);
        let bytes = serialize(&frame).unwrap();
        let decoded = deserialize(&bytes).unwrap();
        assert_eq!(frame, decoded);
    }

    #[test]
    fn test_roundtrip_small_payload() {
        let payload = b"Hello, TCP-Omega!".to_vec();
        let frame = make_frame(MessageType::MorphismData, payload);
        let bytes = serialize(&frame).unwrap();
        let decoded = deserialize(&bytes).unwrap();
        assert_eq!(frame, decoded);
    }

    #[test]
    fn test_roundtrip_boundary_payload() {
        // Test with a payload at 1 MiB (well under max but non-trivial)
        let payload = vec![0xAB; 1024 * 1024];
        let frame = make_frame(MessageType::MorphismData, payload);
        let bytes = serialize(&frame).unwrap();
        let decoded = deserialize(&bytes).unwrap();
        assert_eq!(frame, decoded);
    }

    #[test]
    fn test_version_field() {
        let frame = make_frame(MessageType::Heartbeat, vec![]);
        let bytes = serialize(&frame).unwrap();
        let decoded = deserialize(&bytes).unwrap();
        assert_eq!(decoded.version, PROTOCOL_VERSION);
    }

    #[test]
    fn test_reject_oversized_payload() {
        let payload = vec![0; (MAX_PAYLOAD_SIZE + 1) as usize];
        let frame = make_frame(MessageType::MorphismData, payload);
        let result = serialize(&frame);
        assert!(result.is_err());
        match result {
            Err(FrameError::PayloadTooLarge { size, max }) => {
                assert_eq!(max, MAX_PAYLOAD_SIZE);
                assert_eq!(size, MAX_PAYLOAD_SIZE + 1);
            }
            _ => panic!("Expected PayloadTooLarge error"),
        }
    }

    #[test]
    fn test_malformed_too_short() {
        let result = deserialize(&[0, 1, 2]);
        assert!(result.is_err());
        match result {
            Err(FrameError::TooShort { .. }) => {}
            _ => panic!("Expected TooShort error"),
        }
    }

    #[test]
    fn test_malformed_bad_version() {
        let frame = make_frame(MessageType::Heartbeat, vec![]);
        let mut bytes = serialize(&frame).unwrap();
        // Corrupt version to 0xF0 (version = 15)
        bytes[0] = 0xF0;
        let result = deserialize(&bytes);
        assert!(result.is_err());
        match result {
            Err(FrameError::VersionMismatch { expected: 0, actual: 15 }) => {}
            other => panic!("Expected VersionMismatch, got {:?}", other),
        }
    }

    #[test]
    fn test_malformed_bad_hmac() {
        let frame = make_frame(MessageType::Heartbeat, vec![]);
        let mut bytes = serialize(&frame).unwrap();
        // Corrupt last byte (HMAC)
        let last = bytes.len() - 1;
        bytes[last] ^= 0xFF;
        let result = deserialize(&bytes);
        assert!(result.is_err());
        match result {
            Err(FrameError::HmacMismatch) => {}
            other => panic!("Expected HmacMismatch, got {:?}", other),
        }
    }

    #[test]
    fn test_all_message_types_roundtrip() {
        let types = [
            MessageType::HandshakeInit,
            MessageType::HandshakeAck,
            MessageType::Heartbeat,
            MessageType::MorphismData,
            MessageType::MorphismCompose,
            MessageType::Query,
            MessageType::QueryResponse,
            MessageType::TeardownInit,
            MessageType::TeardownAck,
            MessageType::Error,
        ];
        for mt in &types {
            let frame = make_frame(*mt, vec![42]);
            let bytes = serialize(&frame).unwrap();
            let decoded = deserialize(&bytes).unwrap();
            assert_eq!(decoded.message_type, *mt, "Roundtrip failed for {:?}", mt);
        }
    }

    #[test]
    fn test_no_json_in_wire_format() {
        let frame = make_frame(MessageType::MorphismData, vec![0xDE, 0xAD, 0xBE, 0xEF]);
        let bytes = serialize(&frame).unwrap();
        // Verify no JSON-like characters in the wire format
        // (the payload is binary, not JSON)
        let wire_str = String::from_utf8_lossy(&bytes);
        assert!(!wire_str.contains('{'), "Wire format must not contain JSON");
        assert!(!wire_str.contains('}'), "Wire format must not contain JSON");
    }

    #[test]
    fn test_big_endian_payload_length() {
        let payload = vec![0; 256]; // 0x00000100 in big-endian
        let frame = make_frame(MessageType::MorphismData, payload);
        let bytes = serialize(&frame).unwrap();
        // Payload length is at bytes 4-7 (big-endian)
        assert_eq!(bytes[4], 0x00);
        assert_eq!(bytes[5], 0x00);
        assert_eq!(bytes[6], 0x01);
        assert_eq!(bytes[7], 0x00);
    }

    #[test]
    fn test_simplicial_dimension_preserved() {
        let mut frame = make_frame(MessageType::MorphismData, vec![1, 2, 3]);
        frame.simplicial_dim = 7;
        let bytes = serialize(&frame).unwrap();
        let decoded = deserialize(&bytes).unwrap();
        assert_eq!(decoded.simplicial_dim, 7);
    }

    #[test]
    fn test_coboundary_signature_preserved() {
        let mut frame = make_frame(MessageType::MorphismData, vec![1]);
        frame.coboundary_signature = [0xAA; 32];
        let bytes = serialize(&frame).unwrap();
        let decoded = deserialize(&bytes).unwrap();
        assert_eq!(decoded.coboundary_signature, [0xAA; 32]);
    }

    #[test]
    fn test_frame_overhead() {
        let frame = make_frame(MessageType::Heartbeat, vec![]);
        let bytes = serialize(&frame).unwrap();
        // Empty payload: 8 header + 0 payload + 64 trailer = 72 bytes
        assert_eq!(bytes.len(), HEADER_SIZE + TRAILER_SIZE);
        assert_eq!(bytes.len(), 72);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__tcp_omega__frame.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__processing_unit__frame.rs bytes=12111 sha256=21b7aa7f41e5e63711413af3291731fe7b812371f0be9f45ed04fa4b8040357f

const PROTOCOL_VERSION: u8 = 0;

const MAX_PAYLOAD_SIZE: u32 = 16 * 1024 * 1024;

const HEADER_SIZE: usize = 8;

const TRAILER_SIZE: usize = 64;

const V0_HMAC_KEY: &[u8] = b"tcp-omega-v0-placeholder-hmac-key";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u16)]
pub enum MessageType {
    HandshakeInit = 0x001,
    HandshakeAck = 0x002,
    Heartbeat = 0x003,
    MorphismData = 0x010,
    MorphismCompose = 0x011,
    Query = 0x020,
    QueryResponse = 0x021,
    TeardownInit = 0x0F0,
    TeardownAck = 0x0F1,
    Error = 0x0FF,
}

impl MessageType {
    fn from_u16(v: u16) -> Result<Self, FrameError> {
        match v {
            0x001 => Ok(Self::HandshakeInit),
            0x002 => Ok(Self::HandshakeAck),
            0x003 => Ok(Self::Heartbeat),
            0x010 => Ok(Self::MorphismData),
            0x011 => Ok(Self::MorphismCompose),
            0x020 => Ok(Self::Query),
            0x021 => Ok(Self::QueryResponse),
            0x0F0 => Ok(Self::TeardownInit),
            0x0F1 => Ok(Self::TeardownAck),
            0x0FF => Ok(Self::Error),
            _ => Err(FrameError::UnknownMessageType(v)),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TcpOmegaFrame {
    pub version: u8,
    pub flags: u8,
    pub message_type: MessageType,
    pub simplicial_dim: u8,
    pub payload: Vec<u8>,
    pub coboundary_signature: [u8; 32],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FrameError {
    TooShort { expected_min: usize, actual: usize },
    PayloadTooLarge { size: u32, max: u32 },
    UnknownMessageType(u16),
    VersionMismatch { expected: u8, actual: u8 },
    HmacMismatch,
    LengthMismatch { header_len: u32, actual_len: usize },
}

impl std::fmt::Display for FrameError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::TooShort { expected_min, actual } => {
                write!(f, "frame too short: need {} bytes, got {}", expected_min, actual)
            }
            Self::PayloadTooLarge { size, max } => {
                write!(f, "payload {} bytes exceeds max {} bytes", size, max)
            }
            Self::UnknownMessageType(t) => write!(f, "unknown message type: 0x{:03X}", t),
            Self::VersionMismatch { expected, actual } => {
                write!(f, "version mismatch: expected {}, got {}", expected, actual)
            }
            Self::HmacMismatch => write!(f, "HMAC verification failed"),
            Self::LengthMismatch { header_len, actual_len } => {
                write!(f, "length mismatch: header says {}, body has {}", header_len, actual_len)
            }
        }
    }
}

impl std::error::Error for FrameError {}

pub fn serialize(frame: &TcpOmegaFrame) -> Result<Vec<u8>, FrameError> {
    let payload_len = frame.payload.len() as u32;
    if payload_len > MAX_PAYLOAD_SIZE {
        return Err(FrameError::PayloadTooLarge {
            size: payload_len,
            max: MAX_PAYLOAD_SIZE,
        });
    }

    let total_size = HEADER_SIZE + frame.payload.len() + TRAILER_SIZE;
    let mut buf = Vec::with_capacity(total_size);

    buf.push((frame.version << 4) | (frame.flags & 0x0F));

    let msg_type = frame.message_type as u16;
    buf.push((msg_type >> 4) as u8);
    buf.push(((msg_type & 0x0F) << 4) as u8);

    buf.push(frame.simplicial_dim);

    buf.extend_from_slice(&payload_len.to_be_bytes());

    buf.extend_from_slice(&frame.payload);

    buf.extend_from_slice(&frame.coboundary_signature);

    let hmac = compute_hmac(&buf);
    buf.extend_from_slice(&hmac);

    Ok(buf)
}

pub fn deserialize(data: &[u8]) -> Result<TcpOmegaFrame, FrameError> {
    let min_size = HEADER_SIZE + TRAILER_SIZE;
    if data.len() < min_size {
        return Err(FrameError::TooShort {
            expected_min: min_size,
            actual: data.len(),
        });
    }

    let version = data[0] >> 4;
    let flags = data[0] & 0x0F;

    if version != PROTOCOL_VERSION {
        return Err(FrameError::VersionMismatch {
            expected: PROTOCOL_VERSION,
            actual: version,
        });
    }

    let msg_type_raw = ((data[1] as u16) << 4) | ((data[2] as u16) >> 4);
    let message_type = MessageType::from_u16(msg_type_raw)?;

    let simplicial_dim = data[3];

    let payload_len = u32::from_be_bytes([data[4], data[5], data[6], data[7]]);
    if payload_len > MAX_PAYLOAD_SIZE {
        return Err(FrameError::PayloadTooLarge {
            size: payload_len,
            max: MAX_PAYLOAD_SIZE,
        });
    }

    let expected_total = HEADER_SIZE + payload_len as usize + TRAILER_SIZE;
    if data.len() < expected_total {
        return Err(FrameError::TooShort {
            expected_min: expected_total,
            actual: data.len(),
        });
    }

    let actual_payload_len = data.len() - HEADER_SIZE - TRAILER_SIZE;
    if actual_payload_len != payload_len as usize {
        return Err(FrameError::LengthMismatch {
            header_len: payload_len,
            actual_len: actual_payload_len,
        });
    }

    let payload_start = HEADER_SIZE;
    let payload_end = payload_start + payload_len as usize;
    let payload = data[payload_start..payload_end].to_vec();

    let sig_start = payload_end;
    let sig_end = sig_start + 32;
    let mut coboundary_signature = [0u8; 32];
    coboundary_signature.copy_from_slice(&data[sig_start..sig_end]);

    let hmac_start = sig_end;
    let expected_hmac = compute_hmac(&data[..hmac_start]);
    if data[hmac_start..hmac_start + 32] != expected_hmac {
        return Err(FrameError::HmacMismatch);
    }

    Ok(TcpOmegaFrame {
        version,
        flags,
        message_type,
        simplicial_dim,
        payload,
        coboundary_signature,
    })
}

fn compute_hmac(data: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new_keyed(&derive_hmac_key());
    hasher.update(data);
    *hasher.finalize().as_bytes()
}

fn derive_hmac_key() -> [u8; 32] {
    *blake3::hash(V0_HMAC_KEY).as_bytes()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_frame(msg_type: MessageType, payload: Vec<u8>) -> TcpOmegaFrame {
        TcpOmegaFrame {
            version: PROTOCOL_VERSION,
            flags: 0,
            message_type: msg_type,
            simplicial_dim: 2,
            payload,
            coboundary_signature: [0u8; 32],
        }
    }

    #[test]
    fn test_roundtrip_empty_payload() {
        let frame = make_frame(MessageType::Heartbeat, vec![]);
        let bytes = serialize(&frame).unwrap();
        let decoded = deserialize(&bytes).unwrap();
        assert_eq!(frame, decoded);
    }

    #[test]
    fn test_roundtrip_small_payload() {
        let payload = b"Hello, TCP-Omega!".to_vec();
        let frame = make_frame(MessageType::MorphismData, payload);
        let bytes = serialize(&frame).unwrap();
        let decoded = deserialize(&bytes).unwrap();
        assert_eq!(frame, decoded);
    }

    #[test]
    fn test_roundtrip_boundary_payload() {
        let payload = vec![0xAB; 1024 * 1024];
        let frame = make_frame(MessageType::MorphismData, payload);
        let bytes = serialize(&frame).unwrap();
        let decoded = deserialize(&bytes).unwrap();
        assert_eq!(frame, decoded);
    }

    #[test]
    fn test_version_field() {
        let frame = make_frame(MessageType::Heartbeat, vec![]);
        let bytes = serialize(&frame).unwrap();
        let decoded = deserialize(&bytes).unwrap();
        assert_eq!(decoded.version, PROTOCOL_VERSION);
    }

    #[test]
    fn test_reject_oversized_payload() {
        let payload = vec![0; (MAX_PAYLOAD_SIZE + 1) as usize];
        let frame = make_frame(MessageType::MorphismData, payload);
        let result = serialize(&frame);
        assert!(result.is_err());
        match result {
            Err(FrameError::PayloadTooLarge { size, max }) => {
                assert_eq!(max, MAX_PAYLOAD_SIZE);
                assert_eq!(size, MAX_PAYLOAD_SIZE + 1);
            }
            _ => panic!("Expected PayloadTooLarge error"),
        }
    }

    #[test]
    fn test_malformed_too_short() {
        let result = deserialize(&[0, 1, 2]);
        assert!(result.is_err());
        match result {
            Err(FrameError::TooShort { .. }) => {}
            _ => panic!("Expected TooShort error"),
        }
    }

    #[test]
    fn test_malformed_bad_version() {
        let frame = make_frame(MessageType::Heartbeat, vec![]);
        let mut bytes = serialize(&frame).unwrap();
        bytes[0] = 0xF0;
        let result = deserialize(&bytes);
        assert!(result.is_err());
        match result {
            Err(FrameError::VersionMismatch { expected: 0, actual: 15 }) => {}
            other => panic!("Expected VersionMismatch, got {:?}", other),
        }
    }

    #[test]
    fn test_malformed_bad_hmac() {
        let frame = make_frame(MessageType::Heartbeat, vec![]);
        let mut bytes = serialize(&frame).unwrap();
        let last = bytes.len() - 1;
        bytes[last] ^= 0xFF;
        let result = deserialize(&bytes);
        assert!(result.is_err());
        match result {
            Err(FrameError::HmacMismatch) => {}
            other => panic!("Expected HmacMismatch, got {:?}", other),
        }
    }

    #[test]
    fn test_all_message_types_roundtrip() {
        let types = [
            MessageType::HandshakeInit,
            MessageType::HandshakeAck,
            MessageType::Heartbeat,
            MessageType::MorphismData,
            MessageType::MorphismCompose,
            MessageType::Query,
            MessageType::QueryResponse,
            MessageType::TeardownInit,
            MessageType::TeardownAck,
            MessageType::Error,
        ];
        for mt in &types {
            let frame = make_frame(*mt, vec![42]);
            let bytes = serialize(&frame).unwrap();
            let decoded = deserialize(&bytes).unwrap();
            assert_eq!(decoded.message_type, *mt, "Roundtrip failed for {:?}", mt);
        }
    }

    #[test]
    fn test_no_json_in_wire_format() {
        let frame = make_frame(MessageType::MorphismData, vec![0xDE, 0xAD, 0xBE, 0xEF]);
        let bytes = serialize(&frame).unwrap();
        let wire_str = String::from_utf8_lossy(&bytes);
        assert!(!wire_str.contains('{'), "Wire format must not contain JSON");
        assert!(!wire_str.contains('}'), "Wire format must not contain JSON");
    }

    #[test]
    fn test_big_endian_payload_length() {
        let payload = vec![0; 256]; // 0x00000100 in big-endian
        let frame = make_frame(MessageType::MorphismData, payload);
        let bytes = serialize(&frame).unwrap();
        assert_eq!(bytes[4], 0x00);
        assert_eq!(bytes[5], 0x00);
        assert_eq!(bytes[6], 0x01);
        assert_eq!(bytes[7], 0x00);
    }

    #[test]
    fn test_simplicial_dimension_preserved() {
        let mut frame = make_frame(MessageType::MorphismData, vec![1, 2, 3]);
        frame.simplicial_dim = 7;
        let bytes = serialize(&frame).unwrap();
        let decoded = deserialize(&bytes).unwrap();
        assert_eq!(decoded.simplicial_dim, 7);
    }

    #[test]
    fn test_coboundary_signature_preserved() {
        let mut frame = make_frame(MessageType::MorphismData, vec![1]);
        frame.coboundary_signature = [0xAA; 32];
        let bytes = serialize(&frame).unwrap();
        let decoded = deserialize(&bytes).unwrap();
        assert_eq!(decoded.coboundary_signature, [0xAA; 32]);
    }

    #[test]
    fn test_frame_overhead() {
        let frame = make_frame(MessageType::Heartbeat, vec![]);
        let bytes = serialize(&frame).unwrap();
        assert_eq!(bytes.len(), HEADER_SIZE + TRAILER_SIZE);
        assert_eq!(bytes.len(), 72);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__processing_unit__frame.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__frame.rs bytes=3001 sha256=c08cd7c3b45a910a89bf5dca50a09c452b0d7180cf019fc5f072e436fb1381e2
// Frame — Layer 4 of the algebra tower.
//
// A frame is a complete Heyting algebra: a lattice with arbitrary joins
// where binary meet distributes over arbitrary joins.
// Frames are the algebra of open sets in a locale.

use super::heyting::{HeytingAlgebra, Lattice};

// ============================================================================
// Frame
// ============================================================================

/// A frame (= complete Heyting algebra).
///
/// Laws:
///   1. arbitrary_join of empty set = bot
///   2. arbitrary_join of singleton {a} = a
///   3. meet distributes over arbitrary joins:
///      a ∧ ⋁S = ⋁{ a ∧ s | s ∈ S }
pub trait Frame: HeytingAlgebra {
    /// Join of an arbitrary finite collection of elements.
    fn arbitrary_join(elements: &[Self]) -> Self;

    /// Law witness: meet distributes over arbitrary joins.
    fn check_meet_distributes_over_join(&self, elements: &[Self]) -> bool
    where
        Self: PartialEq,
    {
        let join_s = Self::arbitrary_join(elements);
        let lhs = self.meet(&join_s);
        let meets: Vec<Self> = elements.iter().map(|s| self.meet(s)).collect();
        let rhs = Self::arbitrary_join(&meets);
        lhs == rhs
    }
}

// ============================================================================
// Concrete: Heyting as Frame
// ============================================================================

use super::heyting::Heyting;

impl Frame for Heyting {
    fn arbitrary_join(elements: &[Self]) -> Self {
        elements
            .iter()
            .copied()
            .fold(Heyting::Bot, |acc, x| acc.join(&x))
    }
}

#[cfg(test)]
mod tests {
    use super::super::heyting::Lattice;
    use super::*;

    #[test]
    fn arbitrary_join_of_empty_is_bot() {
        assert_eq!(Heyting::arbitrary_join(&[]), Heyting::Bot);
    }

    #[test]
    fn arbitrary_join_of_singleton_is_element() {
        assert_eq!(Heyting::arbitrary_join(&[Heyting::Coal]), Heyting::Coal);
    }

    #[test]
    fn arbitrary_join_of_all_is_top() {
        let all = vec![
            Heyting::Bot,
            Heyting::Goo,
            Heyting::Coal,
            Heyting::Solid,
            Heyting::Diamond,
        ];
        assert_eq!(Heyting::arbitrary_join(&all), Heyting::Diamond);
    }

    #[test]
    fn meet_distributes_over_arbitrary_join() {
        let a = Heyting::Coal;
        let elements = vec![Heyting::Goo, Heyting::Solid, Heyting::Diamond];
        assert!(a.check_meet_distributes_over_join(&elements));
    }

    #[test]
    fn meet_distributes_exhaustive() {
        let all = [
            Heyting::Bot,
            Heyting::Goo,
            Heyting::Coal,
            Heyting::Solid,
            Heyting::Diamond,
        ];
        all.iter().for_each(|a| {
            assert!(a.check_meet_distributes_over_join(&all));
        });
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__frame.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__frame.rs bytes=24 sha256=aa52fd701a02fcfb07e0aac3b651e33747772518eed5cd57c9b327c36dbca1cf
// Stub file: frame.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__frame.rs
