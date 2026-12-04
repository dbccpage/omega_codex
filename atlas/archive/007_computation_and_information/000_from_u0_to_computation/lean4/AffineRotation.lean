import Std

namespace ComputationReview.AffineRotation

abbrev Label := Fin 4
abbrev LineValue := Label → Label → Label → Label

/-- Labels 1, 2, 3 stand for 1, t, t² in F₂[t]/(t²+t+1). -/
def fieldMul (a x : Label) : Label :=
  if a = 0 ∨ x = 0 then 0
  else ⟨1 + ((a.val - 1) + (x.val - 1)) % 3, by omega⟩

def fieldLine (a x y : Label) : Label :=
  Fin.ofNat 4 ((fieldMul a x).val ^^^ y.val)

def ringLine (a x y : Label) : Label := a * x - y

/-- Applying the half-edge map twice exchanges the two slope labels twice. -/
theorem rotations_reverse :
    ∀ a x y : Label, fieldLine x a (fieldLine a x y) = y ∧
                     ringLine x a (ringLine a x y) = y := by decide

/-- Distinct slopes 0 and 2 fail to distinguish these two points over Z/4Z. -/
theorem slope_collision :
    (ringLine 0 0 0, ringLine 2 0 0) = (ringLine 0 2 0, ringLine 2 2 0) ∧
    (fieldLine 0 0 0, fieldLine 2 0 0) ≠ (fieldLine 0 2 0, fieldLine 2 2 0) := by decide

private def sum4 (f : Label → Int) : Int := ((List.finRange 4).map f).sum

def planeSum (f : Label → Label → Int) : Int := sum4 (fun x => sum4 (f x))

def normSq (f : Label → Label → Int) : Int := planeSum (fun x y => f x y * f x y)

def adj (line : LineValue) (f : Label → Label → Int) (x y : Label) : Int :=
  sum4 (fun a => f a (line a x y))

def sample (a u : Label) : Int :=
  if a.val % 2 = 1 then 0 else if u.val % 2 = 0 then 1 else -1

/-- The field attains the bound 4‖f‖², while the ring exceeds it on the same input. -/
theorem field_and_ring_energy :
    planeSum sample = 0 ∧ normSq sample = 8 ∧
    normSq (adj fieldLine sample) = 32 ∧ normSq (adj ringLine sample) = 64 := by decide

end ComputationReview.AffineRotation
