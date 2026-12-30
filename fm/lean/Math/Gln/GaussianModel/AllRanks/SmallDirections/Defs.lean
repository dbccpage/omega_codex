import Gln.GaussianModel.AllRanks.SmallDirections.WeilDivisors
import Gln.GaussianModel.AllRanks.SmallDirections.Norm

noncomputable section

namespace Grand

open NumberField Real Finset 𝔸 Weil

namespace Scalar

variable {n : ℕ}

def addr (X : ℝ) : (Fin n → ℚ) →ₗ[ℚ] Fin n → 𝔸 where
  toFun t i := (t i / X, algebraMap ℚ 𝔸f (t i))
  map_add' _ _ := by ext <;> simp [add_div]
  map_smul' _ _ := by ext <;> simp [Algebra.smul_def, mul_div]

theorem addr_apply (X : ℝ) (t : Fin n → ℚ) (i) : addr X t i = (t i / X, algebraMap ℚ 𝔸f (t i)) := rfl

@[simp] theorem finite_addr (X : ℝ) (t : Fin n → ℚ) : finite (addr X t) = ratToFinite t := rfl

def Covers (X : ℝ) (T : Finset (Fin n → ℚ)) (φ : (Fin n → 𝔸) → ℝ) : Prop := ∀ t, ‖t‖ ≤ X ^ 2 → φ (addr X t) ≠ 0 → t ∈ T

def hit {p : ℕ} (a : ZMod p) : ℝ := (if a = 0 then 1 else 0) - (p : ℝ)⁻¹

structure FewResiduesSubgroup (K : Type) [Field K] [NumberField K] (C r : ℝ) where
  members : AddSubgroup K
  res (v : Place K) : K → ZMod (char v)
  res_sub (v) {x y} : x ∈ members → y ∈ members → res v (x - y) = res v x - res v y
  depth : Divisor K
  depth_nonneg : 0 ≤ depth
  depth_le : depth ≤ primes K r
  cap : Divisor K
  cap_nonneg : 0 ≤ cap
  deg_cap : deg cap ≤ C
  abv_le (𝔭) {x} : x ∈ members → abv (.inr 𝔭) x ≤ exp (cap (.inr 𝔭) - depth (.inr 𝔭) * hit (res (.inr 𝔭) x))

end Scalar

open Scalar

structure SmallDir (n : ℕ) (C X : ℝ) (K : Type) [Field K] [NumberField K] extends FewResiduesSubgroup K C (X ^ n) where
  one_le_const : 1 ≤ C
  one_le : 1 ≤ X
  site : (Fin n → ℚ) →ₗ[ℚ] K
  injective : depth ≠ 0 → Function.Injective site
  site_mem (t : Fin n → ℤ) : site (fun i => t i) ∈ members
  house_le (t) : house (site t) ≤ exp C * (‖t‖ / X)

namespace SmallDir

variable {n : ℕ} {C X : ℝ} {K : Type} [Field K] [NumberField K] (S : SmallDir n C X K)

def scalar (b : K) (T : Finset (Fin n → ℚ)) (φ : (Fin n → 𝔸) → ℝ) : Divisor K := ∑ t ∈ T, φ (addr X t) • logs (b + S.site t)

def height (b : K) (T : Finset (Fin n → ℚ)) (φ : (Fin n → 𝔸) → ℝ) : ℝ := deg |S.scalar b T φ| / X ^ n

structure Offsets {β : Type} [Fintype β] (b : β → K) : Prop where
  mem (j) : b j ∈ S.members
  house_le (j) : house (b j) ≤ exp C
  indep {c : β → ℚ} {t} : ∑ j, c j • b j = S.site t → c = 0

end SmallDir

end Grand
