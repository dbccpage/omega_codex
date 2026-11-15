import ProposalRecovery
namespace LggrProposalOracle
open PaperAE004 LggrProposalRecovery
open WitnessedDifference.PathSum

def digit (code k : Nat) : Int := Int.ofNat ((code / 3^k)%3)
def ev (code k : Nat) (b : Bool) : Int := if b then 1-digit code k else digit code k-1
def prop (code k : Nat) (b : Bool) : Int := digit code k + (if b then 1 else 0)
def action (code k : Nat) (b : Bool) : Int := digit code k - (if b then 2 else 1)

def full : BoundaryRow Nat Bool Bool := ⟨0,[false,true],[false,true]⟩
def ragged : BoundaryRow Nat Bool Bool := ⟨1,[true],[true,false]⟩
def rows : Nat → List (BoundaryRow Nat Bool Bool)
  | 0 => []
  | 1 => [⟨0,[],[false]⟩,⟨1,[true],[]⟩]
  | 2 => [full]
  | 3 => [full,ragged]
  | 4 => [full,full,ragged]
  | _ => [⟨2,[true,false,true],[false,true]⟩,ragged]

def rawRun : IO Unit := do
  for variant in List.range 6 do
    for code in List.range 729 do
      let rs := rows variant
      let el := ev code 0
      let er := ev code 1
      let ql := prop code 2
      let qr := prop code 3
      let al := action code 4
      let ar := action code 5
      let ge := fun p : SegmentPair Nat Bool Bool => er p.right * el p.left
      let gq := fun p : SegmentPair Nat Bool Bool => qr p.right * ql p.left
      let ga := fun p : SegmentPair Nat Bool Bool => ar p.right * al p.left
      let source := flatKernel (rs.map BoundaryRow.pairs) (proposalWeightedContribution ge gq ga)
      let matrix := matrixKernel rs (fun l => el l*(ql l*al l)) (fun r => er r*(qr r*ar r))
      let canonical := sum intAmps rs (fun row =>
        (sum intAmps row.rights (fun r => er r*(qr r*ar r))) *
        (sum intAmps row.lefts (fun l => el l*(ql l*al l))))
      let withoutProposal := flatKernel (rs.map BoundaryRow.pairs) (fun p => ge p*ga p)
      let withoutAction := flatKernel (rs.map BoundaryRow.pairs) (fun p => ge p*gq p)
      let withoutEval := flatKernel (rs.map BoundaryRow.pairs) (fun p => gq p*ga p)
      IO.println s!"R {variant} {code} {source} {matrix} {canonical} {withoutProposal} {withoutAction} {withoutEval}"

open WitnessedDifference.LggrIKernelComposition
namespace E
open WitnessedDifference.LggrIKernelComposition.Example

def bit (code k : Nat) : Bool := (code/2^k)%2==1

def qleft (code : Nat) : (b : Bool) → Path .start (toState b) → Int
  | false => prop code 2
  | true => fun _ => digit code 2+2
def aleft (code : Nat) : (b : Bool) → Path .start (toState b) → Int
  | false => action code 4
  | true => fun _ => digit code 4-2
def eleft (mask : Nat) : (b : Bool) → Path .start (toState b) → Bool
  | false => fun b => bit mask (if b then 1 else 0)
  | true => fun _ => bit mask 0

def qright (code : Nat) : (b : Bool) → Path (toState b) .finish → Int
  | false => prop code 3
  | true => fun b => prop code 3 b + 1
def aright (code : Nat) : (b : Bool) → Path (toState b) .finish → Int
  | false => action code 5
  | true => fun b => action code 5 b - 1
def eright (mask : Nat) : (b : Bool) → Path (toState b) .finish → Bool
  | false => fun b => bit mask (if b then 3 else 2)
  | true => fun b => bit mask (if b then 3 else 2)

def independentRun : IO Unit := do
  for mask in List.range 16 do
    for weights in List.range 81 do
      let code := weights*9
      let value := fun p : Path .start .finish =>
        let d := g1.split p
        evaluated intAmps (eright mask d.1 d.2.1 && eleft mask d.1 d.2.2)
          ((qright code d.1 d.2.1*qleft code d.1 d.2.2)*(aright code d.1 d.2.1*aleft code d.1 d.2.2))
      let z := sum intAmps global.items value
      let boundary := sum intAmps bools.items (fun b =>
        (sum intAmps (rights b).items (fun r => evaluated intAmps (eright mask b r) (qright code b r*aright code b r))) *
        (sum intAmps (lefts b).items (fun l => evaluated intAmps (eleft mask b l) (qleft code b l*aleft code b l))))
      IO.println s!"C {mask} {weights} {z} {boundary}"
end E
#eval rawRun
#eval E.independentRun
end LggrProposalOracle
