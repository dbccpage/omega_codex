inductive Vertex
  | v0 | v1 | v2 | v3
deriving DecidableEq, Repr

inductive EdgeId
  | e0 | e1 | e2 | e3 | e4
deriving DecidableEq, Repr

inductive FaceId
  | f0
deriving DecidableEq, Repr

inductive SignedEdge
  | pos (e : EdgeId)
  | neg (e : EdgeId)
deriving DecidableEq, Repr

structure Edge where
  id : EdgeId
  source : Vertex
  target : Vertex
deriving DecidableEq, Repr

structure Face where
  id : FaceId
  boundaryEdges : List SignedEdge
deriving DecidableEq, Repr

structure StaticCellBounds where
  maxVertices : Nat
  maxEdges : Nat
  maxFaces : Nat
deriving DecidableEq, Repr

structure Carrier where
  name : String
  vertices : List Vertex
  edges : List Edge
  faces : List Face
  staticCellBounds : StaticCellBounds
deriving DecidableEq, Repr

def k0ChordSquare : Carrier :=
  { name := "K0_CHORD_SQUARE"
    vertices := [Vertex.v0, Vertex.v1, Vertex.v2, Vertex.v3]
    edges :=
      [ { id := EdgeId.e0, source := Vertex.v0, target := Vertex.v1 }
      , { id := EdgeId.e1, source := Vertex.v1, target := Vertex.v2 }
      , { id := EdgeId.e2, source := Vertex.v2, target := Vertex.v3 }
      , { id := EdgeId.e3, source := Vertex.v3, target := Vertex.v0 }
      , { id := EdgeId.e4, source := Vertex.v0, target := Vertex.v2 }
      ]
    faces :=
      [ { id := FaceId.f0
          boundaryEdges :=
            [ SignedEdge.pos EdgeId.e0
            , SignedEdge.pos EdgeId.e1
            , SignedEdge.neg EdgeId.e4
            ]
        }
      ]
    staticCellBounds :=
      { maxVertices := 64
        maxEdges := 128
        maxFaces := 64
      }
  }

def d1 : Vertex → EdgeId → Int
  | Vertex.v0, EdgeId.e0 => -1
  | Vertex.v0, EdgeId.e1 => 0
  | Vertex.v0, EdgeId.e2 => 0
  | Vertex.v0, EdgeId.e3 => 1
  | Vertex.v0, EdgeId.e4 => -1
  | Vertex.v1, EdgeId.e0 => 1
  | Vertex.v1, EdgeId.e1 => -1
  | Vertex.v1, EdgeId.e2 => 0
  | Vertex.v1, EdgeId.e3 => 0
  | Vertex.v1, EdgeId.e4 => 0
  | Vertex.v2, EdgeId.e0 => 0
  | Vertex.v2, EdgeId.e1 => 1
  | Vertex.v2, EdgeId.e2 => -1
  | Vertex.v2, EdgeId.e3 => 0
  | Vertex.v2, EdgeId.e4 => 1
  | Vertex.v3, EdgeId.e0 => 0
  | Vertex.v3, EdgeId.e1 => 0
  | Vertex.v3, EdgeId.e2 => 1
  | Vertex.v3, EdgeId.e3 => -1
  | Vertex.v3, EdgeId.e4 => 0

def d2 : EdgeId → FaceId → Int
  | EdgeId.e0, FaceId.f0 => 1
  | EdgeId.e1, FaceId.f0 => 1
  | EdgeId.e2, FaceId.f0 => 0
  | EdgeId.e3, FaceId.f0 => 0
  | EdgeId.e4, FaceId.f0 => -1

structure BoundaryMatrices where
  d1 : Vertex → EdgeId → Int
  d2 : EdgeId → FaceId → Int

def boundaryMatrices : BoundaryMatrices :=
  { d1 := d1
    d2 := d2
  }

inductive HomologyStatus
  | unverified
  | verified
deriving DecidableEq, Repr

inductive ArithmeticDomain
  | exactInteger
deriving DecidableEq, Repr

inductive AuthorityEffect
  | noEffect
deriving DecidableEq, Repr

def allEdges : List EdgeId :=
  [EdgeId.e0, EdgeId.e1, EdgeId.e2, EdgeId.e3, EdgeId.e4]

def sumInts : List Int → Int
  | [] => 0
  | x :: xs => x + sumInts xs

def cycleZ : EdgeId → Int
  | EdgeId.e0 => 0
  | EdgeId.e1 => 0
  | EdgeId.e2 => 1
  | EdgeId.e3 => 1
  | EdgeId.e4 => 1

def cycleEdges : List EdgeId :=
  [EdgeId.e2, EdgeId.e3, EdgeId.e4]

def matVecD1 (z : EdgeId → Int) : Vertex → Int :=
  fun v => sumInts (allEdges.map (fun e => d1 v e * z e))

def d1CycleZ : Vertex → Int :=
  matVecD1 cycleZ

def d1D2 (v : Vertex) (f : FaceId) : Int :=
  sumInts (allEdges.map (fun e => d1 v e * d2 e f))

def supportEdges (z : EdgeId → Int) : List EdgeId :=
  allEdges.filter (fun e => decide (z e ≠ 0))

structure ActiveObstruction where
  cycleZ : EdgeId → Int
  cycleEdges : List EdgeId
  d1Z : Vertex → Int
  homologyStatus : HomologyStatus

def activeObstruction : ActiveObstruction :=
  { cycleZ := cycleZ
    cycleEdges := cycleEdges
    d1Z := d1CycleZ
    homologyStatus := HomologyStatus.unverified
  }

structure CycleBalanceProblem where
  schemaVersion : String
  problemId : String
  caseId : String
  authorityEffect : AuthorityEffect
  arithmeticDomain : ArithmeticDomain
  carrier : Carrier
  boundaryMatrices : BoundaryMatrices
  activeObstruction : ActiveObstruction

def genesisCycleBalanceProblem : CycleBalanceProblem :=
  { schemaVersion := "omega.symbol_game.cycle_balance.problem.v1"
    problemId := "SG-PROB-GENESIS-CYCLE-003"
    caseId := "case_day3_cycle_balance_repair"
    authorityEffect := AuthorityEffect.noEffect
    arithmeticDomain := ArithmeticDomain.exactInteger
    carrier := k0ChordSquare
    boundaryMatrices := boundaryMatrices
    activeObstruction := activeObstruction
  }

theorem d1_cycle_z_zero : ∀ v : Vertex, d1CycleZ v = 0 := by
  intro v
  cases v <;> native_decide

theorem d1_d2_zero : ∀ (v : Vertex) (f : FaceId), d1D2 v f = 0 := by
  intro v f
  cases v <;> cases f <;> native_decide

theorem cycle_edges_are_support : supportEdges cycleZ = cycleEdges := by
  native_decide

theorem active_obstruction_homology_unverified :
    activeObstruction.homologyStatus = HomologyStatus.unverified := rfl

theorem genesis_problem_authority_effect_none :
    genesisCycleBalanceProblem.authorityEffect = AuthorityEffect.noEffect := rfl

theorem genesis_problem_arithmetic_exact_integer :
    genesisCycleBalanceProblem.arithmeticDomain = ArithmeticDomain.exactInteger := rfl
