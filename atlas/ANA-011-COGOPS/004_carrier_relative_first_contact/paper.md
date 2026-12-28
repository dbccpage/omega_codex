# First Contact Is Not Formula Transmission

Jeremy H. Carroll

Version 0.1.0

> "This equation is how to talk to aliens."
> Not quite.

A formula is not first contact. It is a compression of a shared carrier:
symbols, syntax, units, phase orientation, a measure, operations, and a
way to verify.

Strip that carrier away and the Short-Time Fourier Transform (STFT)
equation is not wrong. It is just not self-grounding.

## 1. The problem

The Short-Time Fourier Transform is a real and useful equation. But
sending it as a first message assumes the receiver already shares:

- a symbol system and syntax;
- a time continuum and frequency dual;
- a measure and integral notation;
- a phase convention, such as $e^{-i\omega t}$ rather than $e^{+i\omega t}$;
- a unit system connecting $\omega$ and $t$;
- a signal class and window function;
- a finite way to verify the result.

These are not carried by the glyphs. They are the carrier: the structure
that lets an inscription become meaningful.

## 2. The claim

Raw inscription does not determine shared meaning.

This is not only a philosophical slogan. The repository includes a
Lean 4 toy-model theorem:

```lean
theorem no_carrier_independent_interpretation :
    not exists f : Inscription -> Meaning,
        forall K : Carrier, forall e : Inscription, f e = K.interp e
```

Two admissible carriers can interpret the same mark differently.
Therefore no function from inscriptions to meanings can agree with all
carriers.

The formal result is narrow, but important:

$$\text{inscription alone} \neq \text{shared meaning}$$

## 3. The protocol

First contact is ordered:

1. **Carrier discovery** — detect that the other side has a carrier.
2. **Gauge alignment** — identify convention differences: units, sign,
   phase, $2\pi$-style choices.
3. **Transport proposal** — exhibit a structure-preserving map between
   carriers.
4. **Finite replay** — verify the transport with finite, mutually agreed
   tests.
5. **Terminalization** — classify the result: Contact, Noise, Ambiguous,
   GaugeMismatch, TransportFailed, ReplayFailed, OracleNeeded, or
   Refused.
6. **Formula compression** — only now does the equation inherit
   authority.

Send dimensionless anchors and finite replays first.

The equation comes last.

## 4. What this does not claim

- Mathematics is not universal. It may be.
- The STFT is wrong. It is not.
- Alien contact is impossible. It may be possible.
- Meaning is globally underdetermined for sufficiently intelligent
  agents. Not claimed.

The narrow claim is:

> the inscription alone does not supply the carrier.

## 5. Citation and source files

Machine-readable citation metadata is provided in `CITATION.cff`.

The full paper is in `paper/carrier_relative_first_contact_v0.1.0.md`.

The Lean proofs are in `lean/OmegaCore/WTFATA.lean`.
