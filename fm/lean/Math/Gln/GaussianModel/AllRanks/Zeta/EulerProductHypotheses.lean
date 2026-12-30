import Gln.GaussianModel.AllRanks.Zeta.FunctionalEquation

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical

variable {E : Type} [Field E] [NumberField E] {n a b : ℕ}

def Whole (S : Finset (Place E)) (X : Mat a b E) : Prop := ∀ v ∉ S, ∀ i j, ‖ev v (X i j)‖ ≤ 1

structure IsUsual (S : Finset (Place E)) (Φ : Mat a b E → ℂ) : Prop where
  whole {X} : Φ X ≠ 0 → Whole S X
  congr {X Y} : Whole S X → Whole S Y → X.map arch = Y.map arch → (∀ v ∈ S, X.map (ev v) = Y.map (ev v)) → Φ X = Φ Y

def Close (S : Finset (Place E)) (δ : ℝ) (X Y : Mat a b E) : Prop := ∀ i j, ‖arch (X i j - Y i j)‖ ≤ δ ∧ ∀ v ∈ S, ‖ev v (X i j - Y i j)‖ ≤ δ

def HasEuler (f : GA n E → ℂ) : Prop := ∀ᶠ S in atTop, ∃ (L : ℂ → ℂ) (σ : ℝ), Differentiable ℂ L ∧ (∀ z : ℂ, (n + 1) / 2 < z.re → L z ≠ 0) ∧
  ∀ F, IsBruhat F → IsUsual S F → ∀ z : ℂ, σ < z.re → ∀ g, op F z f g = L z * ∫ x in unitsOff n S, power z x * F x.1 * f (g * x) ∂.haar

def Vanishes (f : GA n E → ℂ) (s : ℂ) (o : ℕ) : Prop := ∀ F, IsBruhat F → ∀ g, (o + 1 : ℕ) ≤ analyticOrderAt (op F · f g) s

structure IsRoot (f : GA n E → ℂ) (s : ℂ) (o : ℕ) : Prop where
  cusp : IsCusp f
  decays : Decays f
  central (t g) : f (scale t * g) = f g
  euler : HasEuler f
  euler_dual : HasEuler fun g => f (dual g)
  vanishes : Vanishes f s o

end Grand.Jacquet
