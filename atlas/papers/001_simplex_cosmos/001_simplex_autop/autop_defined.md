# AutoP - the grammar of governed claims about reality

## What it is

AutoP is the contract language that every MSS layer must pass through when it wants to assert, certify, observe, or act.

## AutoP Breakdown

AutoP-0:
  the current MSS-6 grammar:
  invariant / detect / contract / obligation / evaluator / observe / certify

AutoP-Core:
  the small trusted kernel:
  what counts as a valid contract, obligation, witness, failure, oracle, and certification

AutoP-Bridge:
  translation layer from MSS artifacts into AutoP objects

AutoP-Lean:
  Lean 4 formalization of selected AutoP semantics

AutoP-Runtime:
  Rust evaluator / registry / witness checker

AutoP-Gate:
  GödelGate-aware rule:
  AutoP cannot certify AutoP's own total consistency

AutoP-OraclePack:
  external package emitted for stronger systems to inspect

## LEAN4's Role

* parse roundtrip correctness
* normalization preserves edge semantics
* quote/decode roundtrip
* license parser soundness
* proof predicate well-formedness
* GödelGate forbids self-certification
* certain AutoP contracts are well typed

### LEAN4 Promise

* Lean proves local kernels and local invariants.
* MSS-10 forbids global self-blessing.
* MSS-11 enables relative external certification.

## What LEAN4 Cannot Provide

AutoP is the grammar of reality
AutoP is globally consistent in its own terms
AutoP guarantees everything it says
