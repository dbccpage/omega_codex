---
documentation_contract: symbol-game-documentation/v1
title: "Lesson 01: CAS Blob Storage and Digest-Bound Bundles"
kind: pedagogical-lesson
track: 045_operating_system_oeos
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Lesson 01: CAS Blob Storage and Digest-Bound Bundles

**AuthorityEffect:** None.  
**Track:** 045_operating_system_oeos  
**Implementation Path:** [`omega_engine_operating_system/infrastructure/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_operating_system/infrastructure)  

---

## 1. Pedagogical Objective

In this lesson, you will master the architecture of **Content-Addressed Storage (CAS)** in OEOS, including 2-character SHA-256 prefix sharding, atomic writes, and a design sketch (a model, not implemented code) for binding artifact bundles by a sorted digest list.

---

## 2. Theoretical Architecture: Content-Addressed Storage

In mutable storage systems, overwriting a file can silently break past execution receipts. OEOS solves this using Content-Addressed Storage (CAS):
- Every artifact is addressed by a domain-separated SHA-256 digest. The implementation prepends a fixed domain tag to the payload before hashing (`CAS_DOMAIN` in [`adapters/oewas/cas.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_operating_system/adapters/oeop/cas.py)):
  $$\text{CAS Address} = \texttt{sha256:} \Vert \operatorname{hex}\bigl(\operatorname{SHA-256}(\texttt{omega.oewas.cas.blob.v1} \Vert \texttt{0x00} \Vert \text{Payload Bytes})\bigr)$$
- The address is **not** the bare SHA-256 of the payload. For the payload `b"hello"`:

  | Quantity | Value |
  |---|---|
  | Bare `SHA-256(b"hello")` | `2cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824` |
  | `content_digest(b"hello")` (the CAS address) | `sha256:394e93dcfef891dfd7744a2145c2321e8e37280a9aaf1ad5930e5f87727a2d6f` |

  Both values are recomputed from source by `omega_engine_education/education_app/tests/test_a96_cas_lesson.py`, which calls `content_digest`. A learner can reproduce them with `hashlib.sha256(b"hello").hexdigest()` and `content_digest(b"hello")`.
- If the content changes by even one bit, its address changes, ensuring absolute immutability.

### Sharding by 2-Character Prefixes
To prevent filesystem directory performance degradation when storing thousands of artifacts, `FileSystemCas` places each blob at `<root>/<first 2 hex characters>/<remaining 62 hex characters>.blob`. For the `b"hello"` address above (hex digits only, after the `sha256:` prefix):
```text
<cas-root>/
  39/
    4e93dcfef891dfd7744a2145c2321e8e37280a9aaf1ad5930e5f87727a2d6f.blob
```
Each blob is written to a temporary file in the target directory, flushed and `fsync`ed, and atomically moved (`os.replace`) to its final path, preventing corrupt partial reads. On `get`, the stored bytes are re-digested and compared with the requested address.

---

## 3. Digest-Bound Bundles (Model, not a Merkle Tree)

> **[Model]** The file name of this lesson keeps the historical word "merkle". No Merkle tree is implemented in `omega_engine_operating_system`: `FileSystemCas` stores single blobs and has no parent-node or inclusion-proof code. This section describes a design sketch only.

When multiple files constitute a composite run artifact (e.g. an evidence envelope, novella, and DDA trace), the sketch is:
1. Each leaf artifact is hashed and stored in CAS, giving one address per leaf.
2. The addresses are sorted ordinally (`key=lambda s: s.encode('utf-8')`).
3. A parent envelope would list the sorted addresses. A flat sorted list binds the set of children, but it is not a tree: it has no internal nodes, so it gives no logarithmic inclusion proof.

Which component, if any, will compute a bundle digest over that list is not located in the OEOS source and is **not claimed** here.

---

## 4. Check for Understanding

1. **Why does CAS shard directory paths using the first 2 characters of the hash?**  
   *Answer:* Most filesystems degrade in lookup performance when a single directory contains tens of thousands of entries; sharding creates 256 balanced subdirectories.
2. **How does CAS guarantee that a read never accesses a partially written blob?**  
   *Answer:* The blob is written completely to a temporary file on the same filesystem and moved into place using an atomic POSIX/Windows rename operation.

---

## 5. Claim Hygiene Summary

1. **What it supports:** Supports immutable, content-addressed storage for historical receipts and evidence blobs.
2. **What it does not support:** Does not claim encryption against local root/administrator compromises.
3. **Narrowest defensible claim:** Domain-separated SHA-256 CAS storage provides immutable, tamper-evident blob custody for local OEOS executions.
4. **Next test needed:** Durable event streams in Lesson 02.
