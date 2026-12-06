import Std

namespace ComputationReview.GridPatterns

def cap (col digit : Bool) (width : Nat) : Nat :=
  let t := (width + 2) / 3
  min (2 * width) (if col then 7 * t - 3 * digit.toNat else 4 * t + 3 * digit.toNat)

theorem width_three :
    (cap false false 3, cap true false 3, cap false true 3, cap true true 3) = (4, 6, 6, 4) := rfl

def total (col : Bool) (pattern : List Bool) : Nat :=
  54 + 2 * (pattern.map (fun digit => cap col digit 3)).sum

theorem global_charge (base zeros ones : Nat) :
    min (base + 2*(4*zeros + 6*ones)) (base + 2*(6*zeros + 4*ones)) =
      base + 8*(zeros + ones) + 4*min zeros ones := by omega

def clustered := [true,true,true,false,false,false,false,false,false]
def spread := [true,false,false,false,true,false,false,false,true]

def rowLoad (p : List Bool) (i : Nat) : Nat :=
  9 + (((p.drop (3*i)).take 3).map (fun d => cap false d 3)).sum

def bit (w i : Nat) := w / 2^i % 2

def sign (p q : Nat) : Int :=
  let a := bit p 0
  let b := bit p 1
  let c := bit p 2
  (-1) ^ ((a+b*c)*bit q 0 + (a+b+a*c)*bit q 1 + (a+b+c+a*b)*bit q 2)

def rowPiece (x y u v : Nat) : Int :=
  if Nat.xor x y = Nat.xor v u then sign x y * sign v u else 0

def factor (digit : Bool) (x y u v : Nat) : Int :=
  if digit then rowPiece x u y v else rowPiece x y u v

def term (p : List Bool) : Int :=
  (p.zipIdx.map fun (d,i) => if i = 1 then factor d 0 0 1 1 else factor d 0 0 0 0).prod

theorem same_charge :
    (total false clustered, total true clustered) = (138,150) ∧
    (total false spread, total true spread) = (138,150) := by decide

theorem named_row_load : rowLoad clustered 0 = 27 ∧ rowLoad spread 0 = 23 := by decide

theorem opposite_terms : term clustered = 1 ∧ term spread = -1 := by decide

theorem no_cost_decoder :
    ¬ ∃ f : Nat → Nat → Int, ∀ p : List Bool, p.length = 9 →
        term p = f (total false p) (total true p) := by
  rintro ⟨f, h⟩
  have a := h clustered rfl
  have b := h spread rfl
  change term clustered = f 138 150 at a
  change term spread = f 138 150 at b
  rw [opposite_terms.1] at a
  rw [opposite_terms.2] at b
  omega

end ComputationReview.GridPatterns
