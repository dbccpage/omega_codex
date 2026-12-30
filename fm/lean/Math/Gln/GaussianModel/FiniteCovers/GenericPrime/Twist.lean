import Gln.GaussianModel.FiniteCovers.GenericPrime.Fit.Defs
import Gln.GaussianModel.FiniteCovers.CostFunction.Defs
import Gln.GaussianModel.FiniteCovers.IsolatedValues.MarkVariables
import Gln.GaussianModel.FiniteCovers.Entropy.Defs

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag Set Filter Real Entropy Isolation Matrix

def markVar {D n : ℕ} (t m : ℕ) (c : Fin D → ℝ) (x : Box D n) : ZMod (2 ^ t) := ⌊2 ^ t * (m * (c ⬝ᵥ x.vec))⌋

def testVar {D n N : ℕ} (m : ℕ) (v : Fin D → ℝ) (x : Box D n × Fin N) : Box D n × ℕ := (x.1.move ((x.2.1 : ℝ) • v), x.2.1 % m)

def extra (a κ n : ℕ) : ℕ := ⌈a * κ * logb 2 n⌉₊

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Cost.Target P) (G : Gauss P.c.C) (F : Coef Z)

def BoundedHeightApproximants (ξ R ε : ℝ) (𝓕 : Z → ℕ → L.SubspaceFlag) : Prop := ∃ y : Z → L.SubspaceFlag, CellIn P.IsSubspaceOfW y ∧ NearBoundedHeightFlag R ε (T.B.cells y) ∧
  ∀ z, T.B.ψ z ≠ 0 → Fits P (window ξ) 1 ε (y z) fun ω => 𝓕 z ω.1

def MarksTwist : Prop := ∀ᶠ κ : ℕ in atTop, ∀ A : ℕ, ∀ ε > 0, ∃ R, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, log n ≤ A * t → t ≤ log n ^ A →
  ∀ (M : Model G (Box F.D n)) (c : Fin F.D → ℝ), ‖c‖ ∈ Icc (2 ^ (-(n / 16 : ℝ))) (2 ^ (n / 16 : ℝ)) →
    BoundedHeightApproximants T (κ * log n) R ε fun z q => (√t)⁻¹ • M.flag (markVar t (q ^ F.a) (c ᵥ* F.M z⁻¹))

def TestFunctionsTwist : Prop := ∀ᶠ κ : ℕ in atTop, ∀ A : ℕ, ∀ ε > 0, ∃ R, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, log n ≤ A * t → t ≤ log n ^ A →
  ∀ (M : Model G (Box F.D n × Fin (2 ^ (t + extra F.a κ n)))) (v : Fin F.D → ℝ), ‖v‖ ≤ 2 ^ (n / 4 : ℝ) → ∀ u, Z.pos u = 0 →
    BoundedHeightApproximants T (κ * log n) R ε fun z q => (√t)⁻¹ • M.neg (testVar (q ^ F.a) (F.M (z * u)⁻¹ *ᵥ v))

end FiniteCoverTheory.Generic
