import Gln.AnabelianGeometry.TameKummerData.FreeProPTower

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def tZero : NoncommPadicPowerSeries p ι := fun _ => 0

def tEqUpTo (n : ℕ) (f g : NoncommPadicPowerSeries p ι) : Prop := ∀ u : List ι, u.length ≤ n → f u = g u

open Classical in
def multidegreePart [DecidableEq ι] (μ : ι → ℕ) (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι :=
  fun w => if ∀ c, w.count c = μ c then f w else 0

def magnusWittTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) (g : NoncommPadicPowerSeries p ι),
    1 ≤ j → g ∈ gam p ι j → Lie j (homog j g)

end NoncommPadicPowerSeries

namespace S6Cusps

variable {p : ℕ} [Fact p.Prime] (C : S6Cusps)

def tLead1 (α : C.End' p) (lam : C.ι → C.ι → ℤ_[p]) : Prop :=
  ∃ b : C.ι → NoncommPadicPowerSeries p C.ι, (∀ c, b c ∈ F p C.ι) ∧ α = C.aut b ∧ α (C.xoo p) = C.xoo p ∧
    ∀ c f, f ≠ c → lam c f = b c [f]

def coordinateDivisibleSubset (p : ℕ) [Fact p.Prime] (c : C.ι) (k : ℕ) : Set (NoncommPadicPowerSeries p C.ι) :=
  {g | g ∈ F p C.ι ∧ (p : ℤ_[p]) ^ k ∣ g [c]}

open Classical in
def tRes (c : C.ι) (k : ℕ) (φ : C.End' p) : (C.towerC p c k).End' p := fun g =>
  if h : ∃ h' ∈ F p (C.towerC p c k).ι, C.towerEmb c k h' = φ (C.towerEmb c k g) then h.choose
  else g

def tIoo (p : ℕ) [Fact p.Prime] : C.End' p := fun g => conj (inv (C.xoo p)) g

end S6Cusps

end

end TameKummerData
