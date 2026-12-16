abbrev Vec (n : Nat) := Fin n -> Int
abbrev Mat (m n : Nat) := Fin m -> Fin n -> Int

def sumFin : (n : Nat) -> (Fin n -> Int) -> Int
  | 0, _ => 0
  | n + 1, f =>
      f ⟨n, Nat.lt_succ_self n⟩ +
        sumFin n (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)

def matVec {m n : Nat} (A : Mat m n) (v : Vec n) : Vec m :=
  fun i => sumFin n (fun j => A i j * v j)

inductive CarrierKind
  | K0_CHORD_SQUARE

structure Carrier where
  kind : CarrierKind
  V : Nat
  E : Nat
  B : Nat

def genesisCarrier : Carrier :=
  { kind := CarrierKind.K0_CHORD_SQUARE, V := 4, E := 5, B := 1 }

def d1Rows : List (List Int) :=
  [ [-1, 0, 0, 1, -1],
    [1, -1, 0, 0, 0],
    [0, 1, -1, 0, 1],
    [0, 0, 1, -1, 0] ]

def d1Matrix : Mat 4 5 :=
  fun i j => (d1Rows.getD i.val []).getD j.val 0

def d2Vector : Vec 5 :=
  fun j => [1, 1, 0, 0, -1].getD j.val 0

def zVector : Vec 5 :=
  fun j => [0, 0, 1, 1, 1].getD j.val 0

def boundaryVector : Vec 5 :=
  fun j => [0, 0, 1, 1, 1].getD j.val 0

def cVector : Vec 2 :=
  fun j => [0, 1].getD j.val 0

def d2ExtMatrix : Mat 5 2 :=
  fun i j => if j.val = 0 then 0 else zVector i

structure Attach where
  f1 : Nat
  edges : List Nat
  boundary : Vec 5

def genesisAttach : Attach :=
  { f1 := 1, edges := [2, 3, 4], boundary := boundaryVector }

inductive Terminal
  | qed_exact

def genesisTerminal : Terminal := Terminal.qed_exact

theorem nilpotent_d1_d2 :
    ∀ i : Fin 4, matVec d1Matrix d2Vector i = 0 := by
  sorry

theorem preimage_d2Ext_c :
    matVec d2ExtMatrix cVector = zVector := by
  sorry

structure CycleRepair where
  carrier : Carrier
  d1 : Mat 4 5
  d2 : Vec 5
  obstruct : Vec 5
  attach : Attach
  nilpotent : ∀ i : Fin 4, matVec d1 d2 i = 0
  c : Vec 2
  d2Ext : Mat 5 2
  preimage : matVec d2Ext c = obstruct
  terminal : Terminal

def genesisCycleRepair : CycleRepair :=
  { carrier := genesisCarrier
    d1 := d1Matrix
    d2 := d2Vector
    obstruct := zVector
    attach := genesisAttach
    nilpotent := nilpotent_d1_d2
    c := cVector
    d2Ext := d2ExtMatrix
    preimage := preimage_d2Ext_c
    terminal := genesisTerminal }
