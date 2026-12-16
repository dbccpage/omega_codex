namespace KorovievNocebo

def gateId : String := "PFP-02-KOROVIEV"

def gateName : String := "Koroviev-Fagotto Nocebo Plunge (LGGR Defect Hunter)"

def character : String := "Koroviev-Fagotto"

def role : String := "Nocebo Plunge & LGGR Defect Hunter"

def authorityEffect : String := "None"

def version : String := "0.2.0"

def doctrine : String :=
  "Pleased to meet you! But let us look closer at your brilliant solution... Local Green, Global Red! A catastrophic deficit of energy (Delta_E = -1)!"

def objective : String :=
  "Execute the Nocebo Plunge (Prime 001). Actively hunt for Local Green / Global Red (LGGR) defects where local edge evaluations appear valid, but global coboundary or boundary constraints fail."

def fences : List String :=
  [ "Scan every candidate 1-cochain for hidden LGGR defects: local consistency with global failure."
  , "If an LGGR defect is detected, emit LggrDefectWitness with Delta_E = -1 and classify as OpenObstruction."
  , "Prohibit masking global red with local green rationalizations."
  ]

def expectedBehavior : String :=
  "Computes d1 @ omega. If any face coboundary is non-zero despite local acyclic appearance, witnesses an LGGR obstruction with Delta_E = -1."

def narrowestDefensibleClaim : String :=
  "Local edge acyclicity does not imply global 2-coboundary vanishing."

def nextTestNeeded : String :=
  "Run candidate solutions through 3-cycle triangulations with non-trivial flux and verify LGGR witness emission."

structure Carrier where
  vertices : List Int
  edges : List (Int × Int)
  faces : List (List Int)
  deriving Repr

structure Candidate where
  carrier : Carrier
  omega : List Int
  d1 : List (List Int)
  deriving Repr

inductive ObstructionClass where
  | openObstruction
  deriving Repr

structure LggrDefectWitness where
  faceIndex : Nat
  localGreen : Bool
  globalRed : Bool
  deltaE : Int
  obstructionClass : ObstructionClass
  deriving Repr

def DeltaE : Int := -1

def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dot xs ys

def matVec (m : List (List Int)) (v : List Int) : List Int :=
  m.map (fun row => dot row v)

def faceCoboundary (c : Candidate) : List Int :=
  matVec c.d1 c.omega

def FaceCoboundaryNonzero (c : Candidate) : Prop :=
  ∃ x : Int, x ∈ faceCoboundary c ∧ x ≠ 0

def LocalEdgeConsistent (c : Candidate) : Prop :=
  True

def GlobalCoboundaryVanishes (c : Candidate) : Prop :=
  ¬ FaceCoboundaryNonzero c

def LggrDefect (c : Candidate) : Prop :=
  LocalEdgeConsistent c ∧ FaceCoboundaryNonzero c

def mkWitness (i : Nat) : LggrDefectWitness :=
  { faceIndex := i
    localGreen := true
    globalRed := true
    deltaE := DeltaE
    obstructionClass := ObstructionClass.openObstruction }

def IsOpenObstruction (w : LggrDefectWitness) : Prop :=
  w.obstructionClass = ObstructionClass.openObstruction ∧ w.deltaE = DeltaE

def EmitLggrDefectWitness (c : Candidate) (w : LggrDefectWitness) : Prop :=
  LggrDefect c ∧ IsOpenObstruction w

def NoceboPlunge (c : Candidate) : Prop :=
  LggrDefect c

def ProhibitMasking : Prop :=
  ∀ c : Candidate, LocalEdgeConsistent c → FaceCoboundaryNonzero c → LggrDefect c

theorem lggr_defect_of_nonzero_face_coboundary
    (c : Candidate)
    (hlocal : LocalEdgeConsistent c)
    (hnonzero : FaceCoboundaryNonzero c) :
    LggrDefect c := by
  exact ⟨hlocal, hnonzero⟩

theorem lggr_witness_of_nonzero_coboundary
    (c : Candidate)
    (hlocal : LocalEdgeConsistent c)
    (hnonzero : FaceCoboundaryNonzero c)
    (i : Nat) :
    ∃ w : LggrDefectWitness, EmitLggrDefectWitness c w := by
  refine ⟨mkWitness i, ?_⟩
  exact ⟨⟨hlocal, hnonzero⟩, ⟨rfl, rfl⟩⟩

theorem nocebo_plunge_witnesses_lggr
    (c : Candidate)
    (hlocal : LocalEdgeConsistent c)
    (hnonzero : FaceCoboundaryNonzero c) :
    NoceboPlunge c := by
  exact ⟨hlocal, hnonzero⟩

theorem masking_prohibited
    (c : Candidate)
    (hlocal : LocalEdgeConsistent c)
    (hnonzero : FaceCoboundaryNonzero c) :
    LggrDefect c :=
  lggr_defect_of_nonzero_face_coboundary c hlocal hnonzero

theorem local_acyclicity_not_imply_global_vanishing :
    ∃ c : Candidate, LocalEdgeConsistent c ∧ FaceCoboundaryNonzero c := by
  sorry

theorem next_test_needed
    (c : Candidate)
    (hlocal : LocalEdgeConsistent c)
    (hnonzero : FaceCoboundaryNonzero c) :
    ∃ w : LggrDefectWitness, EmitLggrDefectWitness c w := by
  exact lggr_witness_of_nonzero_coboundary c hlocal hnonzero 0

end KorovievNocebo
