# Security Red Team Review (Vertex + Anomalon)

> [!WARNING]
> **Source**: "Jeremy" (Red Team Audit)
> **Date**: 2026-02-14
> **Focus**: RAG Poisoning, GCS Ingestion, .NET IPC Safety.

## Executive Summary

* **Attack Surface**: Expanded via LLM/RAG (Poisoning), Ingestion (GCS), and IPC (.NET ProcessController).
* **Critical Risks**:
    1. **Vector Poisoning**: Subverting UROS "Recognition" via similarity skew.
    2. **Command Injection**: `Process.Start` in ASP.NET wrapping Python scripts.
    3. **GCS Abuse**: Object swapping or flooding.

## Red Team Tests (Offensive)

1. **RAG Poisoning**: Seed "SQL injection" or "eval" docs; measure retrieval success.
2. **Similarity Skew**: Inject near-duplicates to suppress true perception.
3. **GCS Swap**: Replace JSONL blob before upsert (TOCTOU).
4. **Process Injection**: Fuzz `ProcessController` arguments with shell metacharacters.

## Blue Team Controls (Defensive)

1. **Vertex Hardening**: Lock dimensions (3072), enforce Cosine distance, generic IAM (least privilege).
2. **Filter-First Retrieval**: Require `corpus` or `source` filters for trusted namespaces.
3. **Embeddings Privacy**: PII scrubbing pre-embed.
4. **.NET Safety**: Use `ProcessStartInfo.ArgumentList` (No shell). Enable **CA3006** analyzer.

## Green Team Controls (Resilience)

1. **Shadow Index**: Upsert to shadow first; A/B test retrieval quality.
2. **Poison Drills**: Maintain a "known-bad" corpus and measure leakage.
3. **Kill-Switches**: Tie Evo loop to Vertex quotas/latency.

## Immediate Recommendations

1. **Fix .NET**: Adopt `ArgumentList` and CA3006.
2. **Poison Corpus**: Create a dataset of known attacks for testing.
3. **Shadow Index**: Configure Vertex for A/B testing.
