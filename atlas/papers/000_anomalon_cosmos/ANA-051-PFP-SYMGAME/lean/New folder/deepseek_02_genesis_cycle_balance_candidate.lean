inductive AuthorityEffect where
  | none
  deriving Repr, DecidableEq

inductive ClaimedMove where
  | attach2Cell
  deriving Repr, DecidableEq

inductive H1Status where
  | exact
  | notExact
  deriving Repr, DecidableEq

structure DirectedEdge where
  label : String
  source : Nat
  target : Nat
  deriving Repr, DecidableEq

structure CycleBalanceCandidate where
  schemaVersion : String
  candidateId : String
  problemDigest : String
  authorityEffect : AuthorityEffect
  claimedMove : ClaimedMove
  repairFaceName : String
  constituentEdges : List DirectedEdge
  repairBoundaryColumn : List Nat
  preservesChainLaw : Bool
  claimedIntegerPreimageC : List Int
  claimedH1Status : H1Status
  deriving Repr, DecidableEq

def cycleBalanceCandidate : CycleBalanceCandidate :=
  {
    schemaVersion := "omega.symbol_game.cycle_balance.candidate.v1",
    candidateId := "SG-CAND-CYCLE-REPAIR-001",
    problemDigest := "520958a25d0dc0d2eceb0440a5af0b8fee584391edb4a9d4919914e2ebe7dc57",
    authorityEffect := .none,
    claimedMove := .attach2Cell,
    repairFaceName := "f1",
    constituentEdges := [
      { label := "e2", source := 2, target := 3 },
      { label := "e3", source := 3, target := 0 },
      { label := "e4", source := 0, target := 2 }
    ],
    repairBoundaryColumn := [0, 0, 1, 1, 1],
    preservesChainLaw := true,
    claimedIntegerPreimageC := [0, 1],
    claimedH1Status := .exact
  }

theorem candidate_authority_effect_none :
    cycleBalanceCandidate.authorityEffect = .none := rfl

theorem candidate_claimed_move_attach_2cell :
    cycleBalanceCandidate.claimedMove = .attach2Cell := rfl

theorem candidate_repair_face_name :
    cycleBalanceCandidate.repairFaceName = "f1" := rfl

theorem candidate_constituent_edges :
    cycleBalanceCandidate.constituentEdges =
      [
        { label := "e2", source := 2, target := 3 },
        { label := "e3", source := 3, target := 0 },
        { label := "e4", source := 0, target := 2 }
      ] := rfl

theorem candidate_repair_boundary_column :
    cycleBalanceCandidate.repairBoundaryColumn = [0, 0, 1, 1, 1] := rfl

theorem candidate_repair_boundary_column_length :
    cycleBalanceCandidate.repairBoundaryColumn.length = 5 := rfl

theorem candidate_preserves_chain_law :
    cycleBalanceCandidate.preservesChainLaw = true := rfl

theorem candidate_claimed_integer_preimage_c :
    cycleBalanceCandidate.claimedIntegerPreimageC = [0, 1] := rfl

theorem candidate_claimed_h1_status_exact :
    cycleBalanceCandidate.claimedH1Status = .exact := rfl
