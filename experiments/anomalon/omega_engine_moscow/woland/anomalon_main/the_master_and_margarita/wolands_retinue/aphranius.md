# Aphranius -- Deterministic Execution Verification Adapter

**Canonical Operator:** `E_execution_verify` (Deterministic Process Verification Adapter)  
**Presentation Persona:** Aphranius (Head of the Secret Guard of Judea)  
**AuthorityEffect:** `None`

---

## 1. Technical Operator Profile (`E_execution_verify`)

`E_execution_verify` is a host-facing deterministic verification adapter, not an LLM agent. It verifies whether background subprocesses, external compilers, or batch jobs actually completed without relying on optimistic promises.

### Ingestion Contract
- `job_id`: Unique identifier of asynchronous background task.
- `expected_command_digest`: SHA-256 of command-line executed.
- `process_receipt`: Host PID, start time, termination time, exit code.
- `stdout_stderr_digest`: Content hash of captured execution streams.
- `artifact_digests`: Hashes of files written to disk.

### Executable Duties (Deterministic / No Natural Language)
1. **Exit Code Verification:** Asserts that exit code equals 0.
2. **Output Stream Inspection:** Scans logs for unhandled tracebacks or masked failures.
3. **False-Green Prevention:** Blocks optimistic reporting when workers abort or return un-recomputed mocks.
4. **Receipt Validation:** Emits verified `ExecutionReceiptV1` binding the job execution evidence.

---

## 2. Mathematical & Residual Mapping

- **Residual Sort:** `covert_verification_residual`
- **Execution Invariant:** Asserts completion only when external background processes actually exit.
- **AuthorityEffect:** `None` (Deterministic verification adapter).

---

## 3. Persona Presentation Overlay (Optional)

In dramatic novella renderings, Aphranius is the hooded, soft-spoken head of Pontius Pilate's secret guard who reports the cold factual death of Judas without poetic embellishment.
