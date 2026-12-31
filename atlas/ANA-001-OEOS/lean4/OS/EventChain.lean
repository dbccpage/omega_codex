import OS

namespace OEOS

/- SHA-256 event-chain binding for OEOS task events.

    Status: the binding *logic* lives in this kernel; SHA-256 itself does
    not. Lean core has no SHA-256, and `OS.lean` records cryptographic
    hashing as an external capability that fails closed
    (`ExternalKind.cryptoHash`). This module therefore defines, in the
    kernel:

    * the canonical byte encoding of `Event` and of one chain entry
      (`encodeEvent`, `encodeEntry`) — this encoding is the contract the
      host checker implements byte-for-byte;
    * the chain relation (`Linked`) over an *abstract* digest function,
      with the two determination theorems the binding needs, proved from
      an explicit collision-freeness hypothesis on that function. No
      theorem here asserts that SHA-256 is collision-free; that is an
      external, unproved assumption and is named as a hypothesis wherever
      it is used;
    * an executable head check (`checkChain`) over the abstract function.

    The running checker that computes real SHA-256 digests is the host
    program `event_chain_check.py` beside this file. A chain accepted by
    that checker is bound to its event sequence *relative to* SHA-256
    collision resistance and to the checker actually having run; a hash
    value or a well-shaped record alone establishes nothing, and nothing
    here promotes a chain to a verified execution record. Encrypted CAS,
    process isolation, PostgreSQL, and the daemon/API remain external and
    fail closed, exactly as in `OS.lean`. -/

/-- A digest: 32 bytes when well-formed. The wrapper keeps digests from
    being interchanged with arbitrary byte strings by accident. -/
structure Digest where
  raw : List UInt8
  deriving DecidableEq, Repr

/-- A digest is well-formed iff it is exactly 32 bytes. -/
def Digest.WellFormed (d : Digest) : Prop :=
  d.raw.length = 32

/-- The genesis digest: 32 zero bytes. Fixed by this specification, not
    chosen by the caller. -/
def genesis : Digest :=
  ⟨List.replicate 32 0⟩

theorem genesis_wellFormed : genesis.WellFormed := by
  simp [genesis, Digest.WellFormed]

/-- Canonical encoding of a natural as 8 bytes, big-endian. Exact
    arithmetic only; defined for every `Nat` (values ≥ 2^64 wrap modulo
    2^64 in the encoding — callers must keep encoded quantities below
    2^64, as all OEOS quantities here are declared charges and ids). -/
def encNat (n : Nat) : List UInt8 :=
  [7, 6, 5, 4, 3, 2, 1, 0].map fun i => (n / 256 ^ i % 256).toUInt8

theorem encNat_length (n : Nat) : (encNat n).length = 8 := rfl

/-- Tag byte for an execution disposition. -/
def encExecDisposition : ExecutionDisposition → UInt8
  | .succeeded => 0
  | .needsInput => 1
  | .refused => 2
  | .failed => 3
  | .statusUnknown => 4
  | .obstructed => 5

/-- Tag byte for a verification disposition. -/
def encVerifDisposition : VerificationDisposition → UInt8
  | .accepted => 0
  | .refused => 1
  | .failed => 2

/-- Canonical encoding of a budget: three `encNat` fields in structure
    order (`steps`, `wallSeconds`, `costMicro`). -/
def encBudget (b : Budget) : List UInt8 :=
  encNat b.steps ++ encNat b.wallSeconds ++ encNat b.costMicro

/-- Canonical encoding of one task event: one tag byte, then the fields
    in constructor order, ids as `encNat` of their raw value. This is
    the byte contract the host checker implements. -/
def encodeEvent : Event → List UInt8
  | .enqueue => [0]
  | .preflight => [1]
  | .start executor cost =>
      [2] ++ encNat executor.raw ++ encBudget cost
  | .finishExecution disposition cost =>
      [3] ++ [encExecDisposition disposition] ++ encBudget cost
  | .verify verifier attempt disposition =>
      [4] ++ encNat verifier.raw ++ encNat attempt.raw ++
        [encVerifDisposition disposition]
  | .requestCancel => [5]
  | .cancel => [6]
  | .provideInput => [7]
  | .markUnknown => [8]
  | .requeue => [9]
  | .resumeVerification => [10]
  | .refuse => [11]
  | .fail => [12]

/-- Canonical encoding of one chain entry: the previous digest's raw
    bytes, then the 8-byte big-endian length of the event encoding, then
    the event encoding. The length prefix keeps the boundary between the
    length field and the payload unambiguous. -/
def encodeEntry (prev : Digest) (e : Event) : List UInt8 :=
  prev.raw ++ encNat (encodeEvent e).length ++ encodeEvent e

/-- One step of the chain fold under an abstract digest function. -/
def chainStep (hash : List UInt8 → Digest) (prev : Digest) (e : Event) :
    Digest :=
  hash (encodeEntry prev e)

/-- The head digest of an event sequence under an abstract digest
    function, folded from a starting digest. -/
def chainHead (hash : List UInt8 → Digest) (start : Digest)
    (events : List Event) : Digest :=
  events.foldl (chainStep hash) start

/-- Executable head check: recompute the chain from genesis and compare
    against the claimed head. Equality of digests is all this decides;
    see the module header for what that does and does not establish. -/
def checkChain (hash : List UInt8 → Digest) (claimedHead : Digest)
    (events : List Event) : Bool :=
  chainHead hash genesis events == claimedHead

theorem checkChain_sound {hash : List UInt8 → Digest}
    {claimedHead : Digest} {events : List Event}
    (h : checkChain hash claimedHead events = true) :
    chainHead hash genesis events = claimedHead := by
  unfold checkChain at h
  exact beq_iff_eq.mp h

/-- A recorded chain: events paired with the digest claimed after each
    event, linked from a starting digest. `Linked hash start l` holds
    iff every claimed digest is the chain step from the previous digest
    over that entry's event. -/
inductive Linked (hash : List UInt8 → Digest) :
    Digest → List (Event × Digest) → Prop
  | nil (start : Digest) : Linked hash start []
  | cons {start : Digest} {e : Event} {d : Digest}
      {rest : List (Event × Digest)}
      (step : d = chainStep hash start e)
      (tail : Linked hash d rest) :
      Linked hash start ((e, d) :: rest)

/-- The digest a linked chain ends at, read off the record itself:
    the last entry's claimed digest, recursing from the start. -/
def digestAfter (hash : List UInt8 → Digest) (start : Digest) :
    List (Event × Digest) → Digest
  | [] => start
  | (_, d) :: rest => digestAfter hash d rest

/-- The fold agrees with the linked record: `chainHead` over a linked
    chain's events is the digest the record ends at. -/
theorem linked_chainHead {hash : List UInt8 → Digest} {start : Digest}
    {l : List (Event × Digest)} (h : Linked hash start l) :
    chainHead hash start (l.map Prod.fst) = digestAfter hash start l := by
  induction h with
  | nil => rfl
  | cons hstep _ ih =>
      simp only [List.map_cons, chainHead, List.foldl_cons, ← hstep,
        digestAfter]
      exact ih

/-- For a nonempty linked chain, the digest it ends at is its last
    entry's claimed digest. -/
theorem linked_digestAfter_last {hash : List UInt8 → Digest}
    {start : Digest} {l : List (Event × Digest)}
    (h : Linked hash start l) (hne : l ≠ []) :
    digestAfter hash start l = (l.getLast?.map Prod.snd).getD start := by
  induction h with
  | nil => exact absurd rfl hne
  | cons _ _ ih =>
      next start e d rest _hstep _htail =>
      cases rest with
      | nil => simp [digestAfter]
      | cons x xs =>
          have hne' : (x :: xs) ≠ [] := by simp
          have ih' := ih hne'
          simp only [digestAfter] at ih' ⊢
          rw [ih', List.getLast?_cons_cons]
          cases hgl : (x :: xs).getLast? with
          | none =>
              rw [List.getLast?_eq_none_iff] at hgl
              simp at hgl
          | some y => rfl

/-- Determination: two chains linked from the same start, with the same
    claimed digest sequence, have the same event sequence — provided the
    digest function is collision-free on the encodings that occur
    (`hhash`) and entry encodings determine their previous digest and
    event (`henc`). Both hypotheses are explicit: this theorem does not
    prove SHA-256 collision-free, and does not prove `henc` for the
    encoding above (the tag/length discipline is designed for it, but
    the injectivity proof is not part of this slice). -/
theorem linked_events_determined {hash : List UInt8 → Digest}
    (hhash : ∀ a b : List UInt8, hash a = hash b → a = b)
    (henc : ∀ (p₁ : Digest) (e₁ : Event) (p₂ : Digest) (e₂ : Event),
      encodeEntry p₁ e₁ = encodeEntry p₂ e₂ → p₁ = p₂ ∧ e₁ = e₂)
    {start : Digest} {l₁ l₂ : List (Event × Digest)}
    (h₁ : Linked hash start l₁) (h₂ : Linked hash start l₂)
    (hd : l₁.map Prod.snd = l₂.map Prod.snd) :
    l₁.map Prod.fst = l₂.map Prod.fst := by
  induction h₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons x xs => simp at hd
  | cons hstep htail ih =>
      rename_i start e d rest
      cases l₂ with
      | nil => simp at hd
      | cons x xs =>
          obtain ⟨e₂, d₂⟩ := x
          simp only [List.map_cons] at hd ⊢
          obtain ⟨hdig, htaildig⟩ := List.cons.inj hd
          cases h₂ with
          | cons hstep₂ htail₂ =>
              have hhash_eq : hash (encodeEntry start e) =
                  hash (encodeEntry start e₂) := by
                have h1 : d = hash (encodeEntry start e) := hstep
                have h2 : d₂ = hash (encodeEntry start e₂) := hstep₂
                rw [← h1, ← h2, hdig]
              have henc_eq : encodeEntry start e = encodeEntry start e₂ :=
                hhash _ _ hhash_eq
              have he : e = e₂ := (henc start e start e₂ henc_eq).2
              subst hdig
              rw [he, ih htail₂ htaildig]

/-- Corollary (tamper/reorder refusal at the model level): if a chain
    linked from genesis has a *different* event sequence from the
    recorded one — one payload changed, or two events swapped — then,
    under the same two hypotheses, its claimed digest sequence cannot
    equal the recorded one. A checker that recomputes the sequence and
    compares therefore refuses it. -/
theorem linked_events_ne_of_digests_eq {hash : List UInt8 → Digest}
    (hhash : ∀ a b : List UInt8, hash a = hash b → a = b)
    (henc : ∀ (p₁ : Digest) (e₁ : Event) (p₂ : Digest) (e₂ : Event),
      encodeEntry p₁ e₁ = encodeEntry p₂ e₂ → p₁ = p₂ ∧ e₁ = e₂)
    {l₁ l₂ : List (Event × Digest)}
    (h₁ : Linked hash genesis l₁) (h₂ : Linked hash genesis l₂)
    (hd : l₁.map Prod.snd = l₂.map Prod.snd)
    (he : l₁.map Prod.fst ≠ l₂.map Prod.fst) : False :=
  he (linked_events_determined hhash henc h₁ h₂ hd)

end OEOS

-- Axiom audit (printed at compile time; see EVENT_CHAIN_RECEIPT.md).
#print axioms OEOS.genesis_wellFormed
#print axioms OEOS.encNat_length
#print axioms OEOS.checkChain_sound
#print axioms OEOS.linked_chainHead
#print axioms OEOS.linked_digestAfter_last
#print axioms OEOS.linked_events_determined
#print axioms OEOS.linked_events_ne_of_digests_eq
