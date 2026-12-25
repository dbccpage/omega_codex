# Cubical identity for observer presentations

> **Reconstruction note (2026-12-25).** This document is kept as the record of the Cubical Agda track. The Agda modules it describes were retired the same day and their content reconstructed in Lean; `fm/agda` is deleted. The per-declaration mapping, the Lean owners, and the priced gap that remains are recorded in [the reconstruction ledger](../owe_350_r7_presentation_paths/agda_lean_reconstruction_ledger.md). The two links below that originally pointed into `fm/agda` now point at that ledger; everything else in this document is the track record as written.

At OWE-350 the host comparison is complete for set-valued carriers and readouts, including finite presentations. [ObserverIdentity.agda](../owe_350_r7_presentation_paths/agda_lean_reconstruction_ledger.md) was checked with Agda 2.8.0.1-001a4ed and Cubical v0.9 at `b150186d2544e7efeddd31e5d14a8b9ecbb100f7`. Its verified source SHA-256 is `72ab1977f5518e4a6281a97c07aee438247ae96adf27ddd0d0e68889d13cc87d`.

The record carries a binary difference map, a proposition-valued zero predicate, and reflexivity, symmetry and transitivity of the induced zero relation. The two set conditions make preservation laws propositional and explicit inverses equivalent to equivalence data. `presentationIdentity` identifies paths of the entire record with pairs of equivalences that preserve difference and zero. `explicitIdentity` gives the corresponding formulation with explicit isomorphisms. Varying carrier and readout uses univalence. Extensionality and proof irrelevance for proposition-valued fields give the preservation and groupoid laws. The identity and carrier-negating XOR isomorphisms yield different paths, witnessed by their images of false.

The track's check procedure (the two Agda checks against the pinned library) was recorded in the retired `fm/agda/README.md` and is preserved in git history; the reconstruction ledger above is its successor. OWE-350 still asks whether the internal R7 syntax and checker supply this identity. The checked theorem lives in the Cubical host.

## Original comparison target

### Why

Rung 6 of the Codex spine asks for a univalence statement for finite presentations.
`fm/lean/Math/WitnessedDifference/PresentationIdentity.lean` (DER-701) states it in truncated form:
isomorphic presentations are equal in the quotient by isomorphism, and every reading that
respects isomorphism factors through that quotient. It also shows where Lean stops: a Lean
equality has at most one proof, so only at a presentation whose sole automorphism is the
identity can every automorphism come from an equality. The observer `xor` on `Bool` has two
automorphisms, so there the untruncated form cannot be stated with Lean's equality.

That is a limit of the host, not a finding about the Codex. The untruncated form is owed as
OWE-350. Cubical Agda is a host where univalence is a theorem, so the statement can be made
there without changing what the Codex says.

### Planned comparisons (now checked in Agda)

1. `DiffObs`, `Bij` and `PresIso` restated in Cubical Agda, with the same fields as the Lean
   module, so the two can be compared line by line.
2. The record laws of DER-700 (associativity, units, inverses as equalities of records).
3. The structure identity principle for presentations: for `P Q`, the path type `P ≡ Q` (in
   the type of bundled presentations) is equivalent to `PresIso P Q`.
4. The worked case: the two automorphisms of `xor` on `Bool` as two distinct paths.
5. A note on which parts use univalence and which use only function extensionality.

## Separate question

Whether the Codex's own notion of identification (rung 7, its own syntax and checker) yields
the untruncated form without borrowing a univalent host. This is open and is not assumed by
the track.

## Original verification constraints

- Native Windows only; no Docker and no WSL.
- Build only the track's own files.
- Record the Agda version and the cubical library revision used, as the Lean modules record
  the Lean toolchain.
