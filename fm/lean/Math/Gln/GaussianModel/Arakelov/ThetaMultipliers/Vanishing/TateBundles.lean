import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.DualBundle
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Defs

noncomputable section
namespace Arakelov.Theta.Core
open GaussianVarieties GaussianVarieties.Jets
open GaussianVarieties.Heart (Toric toric Bundle)

variable (R : Type) [Ring R] [Algebra Qbar R] (r : ℕ)

def line (b : ℤ) : Both (toric R r) (Toric R r) := .ofRing (.id _) (toric R r).central (fun g => (toric R r).deg (g - b)) fun h k =>
  ⟨by simpa using (toric R r).mul_mem h k, by simpa using (toric R r).mul_mem k h⟩

structure Linear where
  L : Cx (toric R r) fun p => -1 - min p (r + 2)
  {b : ℕ}
  resolves : Resolves b L (r + 2)
  rank : 0 < ∑ p ∈ .range (r + 2), (-1) ^ p * (Fintype.card (L.V p) : ℝ)

structure Tate extends Linear R r where
  {c : ℕ}
  {t : ℤ}
  T : Ray (toric R r) c
  gen : Matrix (L.V 0) (T.V 0) (Toric R r)
  le : b ≤ c
  first : (toric R r).Splits c (-2) (-1) t (L.d 0) gen
  second : (toric R r).Splits c (-1) t (t + c) gen (T.d 0)

variable {R r}

def Linear.bound (Θ : Linear R r) : ℕ := (r + 3) * ((r + 1) * Θ.b)

namespace Tate
variable (Θ : Tate R r)

structure IsHereditary (k n : ℕ) : Prop where
  high : Θ.bound + n ≤ Θ.t
  two : ((line R r 0).dual Θ.L 0).Fine 1 (Θ.t - n) Θ.T
  one : ((line R r 0).dual Θ.L 0).Fine 0 (Θ.t + k) Θ.T

def Generates : Prop := ∀ j, ∃ h : Matrix (Θ.L.V 0) (Θ.L.V 1) (Toric R r), let k := (toric R r).pow (Θ.L.V 0) j Θ.b - h * Θ.L.d 0
  ∀ l : List (Fin (r + 1)), Θ.b + l.length = Θ.t + 1 →
    ∃ u : Matrix (Θ.T.V 0) (Θ.L.V 0) (Toric R r), (toric R r).Maps 0 0 u ∧ Θ.gen * u = (l.map (toric R r).axis).prod • k

def bundle : Bundle R r :=
  have p := Local.cons (c := Θ.c) (a := Θ.t) (fun p => splits_mono (Θ.resolves.splits p) Θ.le) (splits_cast Θ.first)
  ⟨_, _, ⟨_, (p.cons (a := Θ.t + Θ.c) (d := Θ.T.d 0) (splits_cast Θ.second (by simp; omega))).split⟩, r + 3, by simp⟩

end Tate
end Arakelov.Theta.Core
