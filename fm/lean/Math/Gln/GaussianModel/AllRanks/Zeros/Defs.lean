import Gln.GaussianModel.AllRanks.Zeros.LabelContinuity
import Gln.GaussianModel.AllRanks.Zeta.Defs

noncomputable section
namespace Grand.Zero
open Limit Tube
open scoped SchwartzMap
variable {n : ℕ} [HasField n] {P : Type} [Setting n P] {N : Window} (h : 3 ≤ N.size)

def HasLabel (X : Class P) (W : Index n N → Jet 2 (Mat n)) : Prop := ∀ (i) (D : P → ℂ) (x : P → ℝ), (Chart.of h i).Supports D → Tame x →
  (∀ p, z p = 0 → D p ≠ 0 → x p = (chain p).total N (exactCut N 0 0)) →
    cls D * X = cls (z (P := P)) * cls (fun p => value (.of h i) (W i) p * D p) * cls x ^ (frank n - 1)

def Labelled (X : Class P) : Prop := ∃ W, Bounded (Chart.of h · |>.height) W ∧ HasLabel h X W

variable (N) in
def Takes (v : 𝓢(Euc (Fin n), ℝ) → Chain n → ℝ) (ξ Y : Class P) : Prop := ∀ {ι : Type} {R : ι → ℝ} {φ : ι → 𝓢(Euc (Fin n), ℝ)} {u : ι → P → ℝ},
  (∀ l, Bounded R fun i => Schwartz.size l (φ i)) → BoundedTame R u →
  NegligibleOn R (fun i => chain ⁻¹' Omega N (big (R i))) (fun i p => u i p - v (φ i) (chain p)) → Negligible R fun i => cls (u i) * ξ - (φ i 0 : ℂ) • Y

structure IsFar (ξ : Class P) : Prop where
  explicit : Explicit (frank n - 1) ξ
  z_mul : cls (z (P := P)) * ξ = 0
  z'_mul : cls (z' (P := P)) * ξ = 0
  labelled : Labelled h ξ
  vertical {ι : Type} {R b : ι → ℝ} {u : ι → P → ℝ} : BoundedTame R u → Bounded R b →
    (∀ i p, chain p ∈ Omega N (big (R i)) → |u i p| ≤ b i * z p) → Negligible R fun i => cls (u i) * ξ
  hodge : ∃ η, Explicit (frank n - 1) η ∧ Takes N (Tube.hodge (exactCut N 0 0) ·) ξ (cls (z (P := P)) * η) ∧ Takes N (hodge' N 0 ·) ξ (-(cls (z' (P := P)) * η))

structure IsPair (ξ ξ' : Class P) : Prop where
  first : IsFar h ξ
  second : IsFar h ξ'
  mirror : Labelled h (reflect ξ')
  isotropic : num (ξ * star ξ) = 0
  pairing : num (ξ * reflect ξ') ≠ 0

variable (P) in
class HasPairs : Prop where
  out : Zeta.Zero n → ∀ M₀ ≠ 0, ∃ (M : ℕ) (_ : NeZero M) (h : 3 ≤ (Window.sym M).size) (ξ ξ' : Class P), M₀ ∣ M ∧ IsPair h ξ ξ'

end Grand.Zero
