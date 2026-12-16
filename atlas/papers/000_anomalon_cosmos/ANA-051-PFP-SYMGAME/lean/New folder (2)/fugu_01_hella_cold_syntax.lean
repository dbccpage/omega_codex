structure Fraction where
  num : Int
  den : Int
deriving Repr, DecidableEq

inductive Scalar where
  | int : Int -> Scalar
  | frac : Fraction -> Scalar
deriving Repr, DecidableEq

structure Carrier where
  vertices : List Int
  edges : List (Prod Int Int)
deriving Repr, DecidableEq

structure Packet where
  packet_id : String
  utterance : String
  is_admitted : Bool
  carrier : Carrier
  omega : List Scalar
  d0 : Option (List (List Int))
  d1 : Option (List (List Int))
deriving Repr, DecidableEq

inductive RefusalCode where
  | UNADMITTED_PACKET
  | MAP_UNDEFINED
  | CARRIER_REGRESS
  | POLICY_VIOLATION
deriving Repr, DecidableEq

constant containsFiller : String -> Bool

def gate_id : String := "PFP-01-HELLA"
def gate_name : String := "Hella Cold Syntax Pre-Filter (Prime 000 Admission)"
def gate_character : String := "Hella"
def gate_role : String := "Cold Syntax Pre-Filter & Prime 000 Admission"
def authority_effect : String := "None"
def version : String := "0.2.0"

def carrierSupportDefined (p : Packet) : Bool :=
  match p.carrier.vertices with
  | [] => false
  | _ :: _ => true

def boundaryMapsDefined (p : Packet) : Bool :=
  p.d0.isSome && p.d1.isSome

def prefilter (p : Packet) : Except RefusalCode Unit :=
  if p.is_admitted then
    if containsFiller p.utterance then
      Except.error RefusalCode.POLICY_VIOLATION
    else if boundaryMapsDefined p then
      if carrierSupportDefined p then
        Except.ok ()
      else
        Except.error RefusalCode.CARRIER_REGRESS
    else
      Except.error RefusalCode.MAP_UNDEFINED
  else
    Except.error RefusalCode.UNADMITTED_PACKET

inductive Measurement (p : Packet) : Type where
  | mk : p.is_admitted = true -> Measurement p

def AdmissionPrecedesMeasurement (p : Packet) : Prop :=
  Measurement p -> p.is_admitted = true

def Phi1 (p : Packet) (_ : p.is_admitted = true) : Nat := 0
def Gamma2 (p : Packet) (_ : p.is_admitted = true) : Nat := 0

theorem prime_000 (p : Packet) : AdmissionPrecedesMeasurement p := by
  intro m
  cases m with
  | mk h => exact h

theorem candidate_admission_precedes_measurement (p : Packet) (m : Measurement p) :
    p.is_admitted = true :=
  prime_000 p m

theorem no_admission_proof_when_unadmitted (p : Packet) (h : p.is_admitted = false) :
    Not (p.is_admitted = true) := by
  intro hAdm
  rw [h] at hAdm
  cases hAdm

theorem unadmitted_cannot_be_measured (p : Packet) (h : p.is_admitted = false) :
    Measurement p -> False := by
  intro m
  cases m with
  | mk hadm =>
      rw [h] at hadm
      cases hadm

theorem prefilter_rejects_unadmitted (p : Packet) (h : p.is_admitted = false) :
    prefilter p = Except.error RefusalCode.UNADMITTED_PACKET := by
  simp [prefilter, h]

theorem prefilter_rejects_filler (p : Packet)
    (hadm : p.is_admitted = true)
    (hfiller : containsFiller p.utterance = true) :
    prefilter p = Except.error RefusalCode.POLICY_VIOLATION := by
  simp [prefilter, hadm, hfiller]

theorem prefilter_rejects_missing_boundary (p : Packet)
    (hadm : p.is_admitted = true)
    (hnofiller : containsFiller p.utterance = false)
    (hmaps : boundaryMapsDefined p = false) :
    prefilter p = Except.error RefusalCode.MAP_UNDEFINED := by
  simp [prefilter, hadm, hnofiller, hmaps]

theorem prefilter_rejects_undefined_carrier (p : Packet)
    (hadm : p.is_admitted = true)
    (hnofiller : containsFiller p.utterance = false)
    (hmaps : boundaryMapsDefined p = true)
    (hcarrier : carrierSupportDefined p = false) :
    prefilter p = Except.error RefusalCode.CARRIER_REGRESS := by
  simp [prefilter, hadm, hnofiller, hmaps, hcarrier]

theorem prefilter_passes (p : Packet)
    (hadm : p.is_admitted = true)
    (hnofiller : containsFiller p.utterance = false)
    (hmaps : boundaryMapsDefined p = true)
    (hcarrier : carrierSupportDefined p = true) :
    prefilter p = Except.ok () := by
  simp [prefilter, hadm, hnofiller, hmaps, hcarrier]

def zeroAllocationReject (p : Packet) : Prop :=
  Exists (fun c : RefusalCode => prefilter p = Except.error c)

theorem filler_zero_allocation_reject (p : Packet)
    (hadm : p.is_admitted = true)
    (hfiller : containsFiller p.utterance = true) :
    zeroAllocationReject p := by
  exact Exists.intro RefusalCode.POLICY_VIOLATION (prefilter_rejects_filler p hadm hfiller)

theorem narrowest_defensible_claim (p : Packet) (h : p.is_admitted = false) :
    prefilter p = Except.error RefusalCode.UNADMITTED_PACKET :=
  prefilter_rejects_unadmitted p h

theorem next_test_needed (p : Packet)
    (hadm : p.is_admitted = true)
    (hfiller : containsFiller p.utterance = true) :
    zeroAllocationReject p :=
  filler_zero_allocation_reject p hadm hfiller
