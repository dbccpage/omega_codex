import WitnessedDifference.EditableChordSquare

/- S4: Boolean semantics of the named XOR netlist. Voltage/sampling/firmware
   fidelity are engineering assumptions, not axioms added to this library. -/
namespace AtpuC5Circuit
open WitnessedDifference.EditableChordSquare

structure Labels where
  u0 : Bool
  u1 : Bool
  u2 : Bool
  u3 : Bool
  deriving DecidableEq

structure Outputs where
  residual : EdgeBits
  left : Bool
  right : Bool
  outer : Bool
  deriving DecidableEq

def network (h : EdgeBits) (u : Labels) : Outputs :=
  let g01 := u.u0 ^^ u.u1
  let g13 := u.u1 ^^ u.u3
  let g32 := u.u3 ^^ u.u2
  let g20 := u.u2 ^^ u.u0
  let g03 := u.u0 ^^ u.u3
  let r01 := h.e01 ^^ g01
  let r13 := h.e13 ^^ g13
  let r32 := h.e32 ^^ g32
  let r20 := h.e20 ^^ g20
  let r03 := h.e03 ^^ g03
  let tL := r01 ^^ r13
  let tR := r32 ^^ r20
  let sL := tL ^^ r03
  let sR := tR ^^ r03
  ⟨⟨r01,r13,r32,r20,r03⟩,sL,sR,sL ^^ sR⟩

def residualSpec (h : EdgeBits) (u : Labels) : EdgeBits :=
  ⟨h.e01 ^^ (u.u0 ^^ u.u1), h.e13 ^^ (u.u1 ^^ u.u3),
   h.e32 ^^ (u.u3 ^^ u.u2), h.e20 ^^ (u.u2 ^^ u.u0),
   h.e03 ^^ (u.u0 ^^ u.u3)⟩

theorem residuals_eq (h : EdgeBits) (u : Labels) :
    (network h u).residual = residualSpec h u := rfl

theorem faces_eq (h : EdgeBits) (u : Labels) :
    ((network h u).left, (network h u).right) = faceDefect h := by
  cases h with | mk a b c d x =>
    cases u with | mk p q r s =>
      cases a <;> cases b <;> cases c <;> cases d <;> cases x <;>
        cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem faces_independent (h : EdgeBits) (u v : Labels) :
    ((network h u).left, (network h u).right) =
    ((network h v).left, (network h v).right) := by rw [faces_eq, faces_eq]

theorem outer_eq (h : EdgeBits) (u : Labels) :
    (network h u).outer = ((faceDefect h).1 ^^ (faceDefect h).2) := by
  change ((network h u).left ^^ (network h u).right) = _
  exact congrArg (fun p : Bool × Bool => p.1 ^^ p.2) (faces_eq h u)

def Fits (h : EdgeBits) (u : Labels) : Prop :=
  h.e01 = (u.u0 ^^ u.u1) ∧ h.e13 = (u.u1 ^^ u.u3) ∧
  h.e32 = (u.u3 ^^ u.u2) ∧ h.e20 = (u.u2 ^^ u.u0) ∧ h.e03 = (u.u0 ^^ u.u3)

def zero : EdgeBits := ⟨false,false,false,false,false⟩

theorem supplied_labels_iff (h : EdgeBits) (u : Labels) :
    (network h u).residual = zero ↔ Fits h u := by
  unfold Fits
  cases h with | mk a b c d x =>
    cases u with | mk p q r s =>
      cases a <;> cases b <;> cases c <;> cases d <;> cases x <;>
        cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem flat_iff_assembles (h : EdgeBits) (u : Labels) :
    ((network h u).left, (network h u).right) = (false,false) ↔ Assembles h := by
  rw [faces_eq]
  exact (assembles_iff h).symm

theorem flat_iff_some_labels (h : EdgeBits) (u : Labels) :
    ((network h u).left, (network h u).right) = (false,false) ↔
    ∃ θ : WitnessedDifference.ChordSquareRepairPrice.V4 → Bool,
      ∀ e, h.at e = WitnessedDifference.ChordSquareRepairPrice.d0 binaryGroup θ e := by
  rw [flat_iff_assembles]
  exact assembles_iff_vertex_labels h

def bits (o : Outputs) : List Bool :=
  [o.residual.e01,o.residual.e13,o.residual.e32,o.residual.e20,o.residual.e03,o.left,o.right,o.outer]
def edgeWord (n : Nat) : EdgeBits := ⟨n.testBit 0,n.testBit 1,n.testBit 2,n.testBit 3,n.testBit 4⟩
def labelWord (n : Nat) : Labels := ⟨n.testBit 0,n.testBit 1,n.testBit 2,n.testBit 3⟩
def pack : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * pack bs
end AtpuC5Circuit
