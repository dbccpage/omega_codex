
# Codex → JSON Crystallization (Sprint 141 · Woland)

This folder contains **machine-readable** registries that replace free-form Markdown:
- `reasoning_kernel_encyclopedia.json` (ENC-1..10)
- `reasoning_kernel_codex.json` (CODEX-1..10)
- `structural_lambda_codex.json` (λ171..λ175 + range summaries)
- `diamond_patterns.json` (DP-* patterns bound to ENC, Lambdas, Meta)

## Why JSON (not Markdown)?
- Deterministic bytes → **SHA-3 sealing in Bedrock** (no styling drift).
- JSON Schema → CI validation and compatibility with code generation.
- Direct bindings to **Lambdas**, **Meta-Lambdas**, **Latches/Monitors/Witness**.

## SHA-3 Index (for bedrock sealing)
{
  "reasoning_kernel_encyclopedia.json": "c459049d2c303c03065f3234e85b3b7050b3fb69e71f7e723f4015ff76cb5949",
  "reasoning_kernel_codex.json": "7f1292221a9fca6d9934cb20f5e4d7023e92a60b356f4a716306b629f979cfc7",
  "structural_lambda_codex.json": "d7b06b5f76df02113acf13e2d64cc2461a8713ac7521b9a8f48d148131000268",
  "diamond_patterns.json": "cab2925a31a20a662cd993c2d73ceb1ae8e5c1df3ed7052eeae79a7cec172cfb"
}

*Generated: 2026-02-11T06:10:17.100669Z*
