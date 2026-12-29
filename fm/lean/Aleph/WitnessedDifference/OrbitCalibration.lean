import WitnessedDifference.DisjointMatrix

namespace WitnessedDifference.OrbitCalibration

open DisjointMatrix

/-- A calibration panel gives an incidence row and the agreed price for
each cycle. Costs and weights are expressed in the chosen common unit. -/
def Fits (cycles orbits : Nat) (matrix : Nat → Nat → Int) (price w : Nat → Int) :=
  ∀ r, r<cycles → applyM orbits matrix w r = price r

def Separates (cycles orbits : Nat) (matrix : Nat → Nat → Int) :=
  ∀ v, (∀ r, r<cycles → applyM orbits matrix v r = 0) → ∀ i, i<orbits → v i=0

private theorem sum_sub (f g : Nat → Int) (n : Nat) :
    sumI (fun i => f i-g i) n = sumI f n - sumI g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumI,ih]; omega

private theorem sub_panel (n : Nat) (matrix : Nat → Nat → Int) (x y : Nat → Int) (r : Nat) :
    applyM n matrix (fun i => x i-y i) r = applyM n matrix x r - applyM n matrix y r := by
  simp only [applyM,Int.mul_sub,sum_sub]

/-- Every compatible measured panel identifies its weights precisely when
the only invisible direction is zero. An arbitrary integer direction can
be tested using *two strictly positive* integer price profiles. -/
theorem identifies_iff (cycles orbits : Nat) (m : Nat → Nat → Int) :
    (∀ price x y, (∀ i, i<orbits → 0<x i) → (∀ i, i<orbits → 0<y i) →
      Fits cycles orbits m price x → Fits cycles orbits m price y →
      ∀ i, i<orbits → x i=y i) ↔ Separates cycles orbits m := by
  constructor
  · intro identify v invisible
    let y := fun i => (v i).natAbs + (1:Int)
    let x := fun i => y i + v i
    have hy (i) (_ : i<orbits) : 0 < y i := by simp [y]
    have hx (i) (_ : i<orbits) : 0 < x i := by
      unfold x y
      cases v i <;> simp <;> omega
    have hv : (fun i => x i-y i) = v := funext fun i => by dsimp [x]; omega
    have eq (r) (hr : r<cycles) : applyM orbits m x r = applyM orbits m y r := by
      have h := sub_panel orbits m x y r
      rw [hv,invisible r hr] at h; omega
    intro i hi
    have h := identify (applyM orbits m y) x y hx hy eq (fun _ _ => rfl) i hi
    dsimp [x] at h; omega
  · intro sep p x y _ _ hx hy i hi
    have h := sep (fun j => x j-y j) (fun r hr => by
      rw [sub_panel,hx r hr,hy r hr,Int.sub_self]) i hi
    omega

/-- An agreed price column for a reference weight yields that very weight
on every orbit whenever the panel separates. -/
theorem unit_price_selects (cycles orbits : Nat) (m : Nat → Nat → Int)
    (sep : Separates cycles orbits m) (unit : Int) (w : Nat → Int)
    (data : Fits cycles orbits m (applyM orbits m (fun _ => unit)) w) :
    ∀ i, i<orbits → w i=unit := by
  intro i hi
  have h := sep (fun j => w j-unit) (fun r hr => by
    rw [sub_panel orbits m w (fun _ => unit), data r hr,Int.sub_self]) i hi
  omega

end WitnessedDifference.OrbitCalibration
