//! EIS Ed25519 as the DSSE signer and verifier for `omega-authorization/v1`
//! (ticket ENV-03, plan `https://github.com/dbccpage/anomalon/blob/df5dacccb5290cf636686ef58484dcc72fbd69d1/omega_engine_ppo/plans/human_authority_attestation.md`, C39).
//!
//! A key is not a human: a valid signature shows that a key in the operator
//! trust policy signed these bytes, and never that a person acted. Accepted
//! decision D7 holds Jeremy's GitHub merge as the trust root and no signing
//! key yet, so this module admits only `test-only/` key ids and every result
//! carries the [`AuthorityCeiling::TestOnly`] ceiling. Who would hold a
//! production key is open decision DX1. AuthorityEffect: None.

use crate::authenticated::{public_key, Purpose, TrustPolicy, TrustedKey};
use crate::Refusal;
use ed25519_dalek::{Signature, Signer, SigningKey, Verifier};
use engine_kernel::receipt_envelope::{
    self, DsseSigner, DsseVerifier, Envelope, EnvelopeRefusal, Statement, VerifiedReceipt,
};

/// The Omega-owned predicate type this module signs and verifies.
pub const AUTHORIZATION_PREDICATE: &str = "omega-authorization/v1";
/// Under D7 every admitted key id starts with this prefix.
pub const TEST_ONLY_KEY_PREFIX: &str = "test-only/";
/// Stated with every verified authorization, verbatim.
pub const CAVEAT: &str = "A valid signature shows a key signed; it never shows that a human acted.";

/// The highest standing a verified authorization can carry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AuthorityCeiling {
    /// D7: no production key exists, so nothing verified here exceeds a test.
    TestOnly,
}

impl AuthorityCeiling {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::TestOnly => "TEST_ONLY",
        }
    }
}

/// An `omega-authorization/v1` envelope that verified under the trust policy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedAuthorization {
    pub receipt: VerifiedReceipt,
    pub ceiling: AuthorityCeiling,
    pub caveat: &'static str,
}

/// A signer for tests only. It refuses a key id without the test prefix, so
/// it cannot be pointed at a production identity by renaming.
pub struct TestKeySigner {
    key_id: String,
    key: SigningKey,
}

impl TestKeySigner {
    pub fn new(key_id: impl Into<String>, seed: [u8; 32]) -> Result<Self, Refusal> {
        let key_id = key_id.into();
        if !key_id.starts_with(TEST_ONLY_KEY_PREFIX) {
            return Err(Refusal::new(
                "EIS_AUTHZ_PRODUCTION_KEY",
                "the test signer takes only test-only/ key ids (D7)",
            ));
        }
        Ok(Self {
            key_id,
            key: SigningKey::from_bytes(&seed),
        })
    }

    /// Public key hex, for a test trust policy.
    pub fn public_key_hex(&self) -> String {
        hex::encode(self.key.verifying_key().to_bytes())
    }
}

impl DsseSigner for TestKeySigner {
    fn keyid(&self) -> &str {
        &self.key_id
    }
    fn sign(&self, pae: &[u8]) -> Vec<u8> {
        self.key.sign(pae).to_bytes().to_vec()
    }
}

struct PolicyVerifier<'a> {
    policy: &'a TrustPolicy,
    now: u64,
}

fn inner(code: &'static str, detail: &str) -> EnvelopeRefusal {
    EnvelopeRefusal {
        code,
        detail: detail.into(),
    }
}

impl PolicyVerifier<'_> {
    fn key(&self, keyid: &str) -> Result<&TrustedKey, EnvelopeRefusal> {
        let mut matches = self.policy.keys.iter().filter(|k| k.key_id == keyid);
        let key = matches
            .next()
            .ok_or_else(|| inner("EIS_AUTHZ_UNKNOWN_KEY", "key id is not in the trust policy"))?;
        if matches.next().is_some() {
            return Err(inner(
                "EIS_AUTHZ_AMBIGUOUS_KEY",
                "key id names more than one policy key",
            ));
        }
        if !key.key_id.starts_with(TEST_ONLY_KEY_PREFIX) {
            return Err(inner(
                "EIS_AUTHZ_PRODUCTION_KEY",
                "D7 admits no production key",
            ));
        }
        if key.revoked {
            return Err(inner("EIS_AUTHZ_KEY_REVOKED", "key is revoked"));
        }
        if self.now < key.not_before || self.now >= key.not_after {
            return Err(inner(
                "EIS_AUTHZ_KEY_EXPIRED",
                "key is outside its validity window",
            ));
        }
        if !key.purposes.contains(&Purpose::Admission)
            || !key.scopes.iter().any(|s| s == AUTHORIZATION_PREDICATE)
        {
            return Err(inner(
                "EIS_AUTHZ_SCOPE",
                "key is not admitted for omega-authorization/v1",
            ));
        }
        Ok(key)
    }
}

impl DsseVerifier for PolicyVerifier<'_> {
    fn verify(&self, keyid: &str, pae: &[u8], signature: &[u8]) -> Result<(), EnvelopeRefusal> {
        let key = self.key(keyid)?;
        let public = public_key(key).map_err(|r| inner("EIS_AUTH_BAD_KEY", &r.message))?;
        let signature = Signature::from_slice(signature)
            .map_err(|_| inner("EIS_AUTHZ_BAD_SIGNATURE", "signature is not 64 bytes"))?;
        public
            .verify(pae, &signature)
            .map_err(|_| inner("EIS_AUTHZ_BAD_SIGNATURE", "signature does not verify"))
    }
}

fn refusal(r: EnvelopeRefusal) -> Refusal {
    Refusal::new(r.code, r.detail)
}

/// Seal an `omega-authorization/v1` Statement with a test key.
pub fn sign_authorization(
    statement: &Statement,
    signer: &TestKeySigner,
) -> Result<Envelope, Refusal> {
    if statement.predicate_type() != AUTHORIZATION_PREDICATE {
        return Err(Refusal::new(
            "EIS_AUTHZ_PREDICATE",
            "not an omega-authorization/v1 statement",
        ));
    }
    receipt_envelope::seal(statement, signer).map_err(refusal)
}

/// Verify envelope bytes under `policy` at host time `now` (seconds). The
/// kernel envelope order holds: signature, payloadType, strict payload,
/// canonical re-encoding, fields; then the predicate type is checked.
pub fn verify_authorization(
    envelope_bytes: &[u8],
    policy: &TrustPolicy,
    now: u64,
) -> Result<VerifiedAuthorization, Refusal> {
    policy.validate()?;
    let receipt = receipt_envelope::verify(envelope_bytes, &PolicyVerifier { policy, now })
        .map_err(refusal)?;
    if receipt.statement.predicate_type() != AUTHORIZATION_PREDICATE {
        return Err(Refusal::new(
            "EIS_AUTHZ_PREDICATE",
            "not an omega-authorization/v1 statement",
        ));
    }
    Ok(VerifiedAuthorization {
        receipt,
        ceiling: AuthorityCeiling::TestOnly,
        caveat: CAVEAT,
    })
}
