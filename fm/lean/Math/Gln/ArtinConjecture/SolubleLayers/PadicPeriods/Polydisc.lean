import Mathlib

open Filter Topology
open scoped Nat

namespace ArtinSoluble.P
noncomputable section

def padicLogarithm {K : Type} [NormedField K] (x : K) : K := limUnder atTop fun n : ℕ => (x ^ (n !) - 1) / (n ! : K)

variable (p : ℕ) [Fact p.Prime] (σ : Type)

abbrev CharsIn (K : Type) [NormedField K] : Type := Multiplicative (σ → ℤ_[p]) →ₜ* Kˣ

abbrev Chars : Type := CharsIn p σ (PadicAlgCl p)

structure Roots where
  e : Multiplicative ℚ_[p] →ₜ* (PadicAlgCl p)ˣ
  ker : ∀ x : ℚ_[p], e (.ofAdd x) = 1 ↔ ‖x‖ ≤ 1

variable {p σ}

def Roots.ζ (z : Roots p) (n : ℕ) : PadicAlgCl p := z.e (.ofAdd (1 / (p : ℚ_[p]) ^ n))

def Roots.θ [Fintype σ] (z : Roots p) (ℓ : σ → ℚ_[p]) (n : ℕ) : Chars p σ :=
  z.e.comp
    { toFun g := .ofAdd ((∑ i, ℓ i * (g.toAdd i : ℚ_[p])) / (p : ℚ_[p]) ^ n)
      map_one' := by simp
      map_mul' a b := by simp [mul_add, Finset.sum_add_distrib, add_div]
      continuous_toFun := continuous_ofAdd.comp <| .div_const (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp continuous_toAdd))) _ }

open Classical in
def coord {K : Type} [NormedField K] (χ : CharsIn p σ K) (i : σ) : K := χ (.ofAdd (Pi.single i 1)) - 1

variable {C : Type} [NormedField C]

def sumAt (a : MvPowerSeries σ C) (t : σ → C) : C := ∑' m, a.coeff m * m.prod fun i k => t i ^ k

def Bdd (a : MvPowerSeries σ C) : Prop := ∃ M, ∀ m, ‖a.coeff m‖ ≤ M

def ConvOn (r : ℝ) (a : MvPowerSeries σ C) : Prop :=
  Tendsto (fun m : σ →₀ ℕ => ‖a.coeff m‖ * r ^ m.degree) cofinite (𝓝 0)

variable [NormedAlgebra (PadicAlgCl p) C]

def ev (a : MvPowerSeries σ C) (χ : Chars p σ) : C := sumAt a fun i => algebraMap _ C (coord χ i)

def HolOn (X : Set (Chars p σ)) (y : Chars p σ → C) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ a : MvPowerSeries σ C, ConvOn r a ∧
    ∀ χ ∈ X, (∀ i, ‖coord χ i‖ ≤ r) → y χ = ev a χ

def IsIwasawa (y : Chars p σ → PadicAlgCl p) : Prop :=
  ∃ (a : MvPowerSeries σ (PadicAlgCl p)) (E : IntermediateField ℚ_[p] (PadicAlgCl p)),
    FiniteDimensional ℚ_[p] E ∧ (∀ m, a.coeff m ∈ E) ∧ Bdd a ∧ y = ev a

end
end ArtinSoluble.P
