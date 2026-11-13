# Cubical Agda track (planned, not started)

Status: a plan only. Nothing is installed, built or checked for this track. Agda, GHC and
Cabal take several gigabytes and the install has not been agreed.

## Why

Rung 6 of the Codex spine asks for a univalence statement for finite presentations.
`lean4/WitnessedDifference/PresentationIdentity.lean` (DER-701) states it in truncated form:
isomorphic presentations are equal in the quotient by isomorphism, and every reading that
respects isomorphism factors through that quotient. It also shows where Lean stops: a Lean
equality has at most one proof, so only at a presentation whose sole automorphism is the
identity can every automorphism come from an equality. The observer `xor` on `Bool` has two
automorphisms, so there the untruncated form cannot be stated with Lean's equality.

That is a limit of the host, not a finding about the Codex. The untruncated form is owed as
OWE-350. Cubical Agda is a host where univalence is a theorem, so the statement can be made
there without changing what the Codex says.

## What the track would carry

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

## Constraints when it starts

- Native Windows only; no Docker and no WSL.
- Build only the track's own files.
- Record the Agda version and the cubical library revision used, as the Lean modules record
  the Lean toolchain.
