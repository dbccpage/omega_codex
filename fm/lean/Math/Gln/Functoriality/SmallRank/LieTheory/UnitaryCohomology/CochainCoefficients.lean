import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.Statement
open Matrix Module
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {sg : ι → Bool} {ν κ δ : Type} [Fintype ν] [LinearOrder ν]
  [Fintype κ] [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
def adY (B : PB sg ν κ) (a b : ι) : Matrix ν ν ℂ :=
  if h : sg a = sg b then ∑ t, Classical.choose (B.spanX a b h) t • (B.c t).map Complex.ofReal else 0
def CochainCoefficientAction (B : PB sg ν κ) (w : Coef δ lam) (a b : ι) : End ℂ (Finset ν × δ → ℂ) :=
  Matrix.toLin' (-((1 : Matrix (Finset ν) (Finset ν) ℂ) ⊗ₖ w.ξ (single a b 1) + dLam (adY B a b) ⊗ₖ (1 : Matrix δ δ ℂ))ᵀ)
def ipU (J : Type) [Fintype J] : (J → ℂ) →ₗ⋆[ℂ] (J → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => ∑ p, starRingEnd ℂ (x p) * y p)
    (fun _ _ _ => by simp [add_mul, Finset.sum_add_distrib]) (fun _ _ _ => by simp [Finset.mul_sum, mul_assoc])
    (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib]) (fun _ _ _ => by simp [Finset.mul_sum, mul_left_comm])
def dualCoefficientAction (w : Coef δ lam) (a b : ι) : End ℂ (δ → ℂ) := Matrix.toLin' (-(w.ξ (single a b 1))ᵀ)
def rn (sg : ι → Bool) (r : ι → ℝ) (a : ι) : ℝ := ∑ b, if sg a ≠ sg b then (if r b < r a then 1 else -1) else 0
def CochainCoefficientsUnitaryModule : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (sg : ι → Bool) (V ν κ δ : Type) [AddCommGroup V]
  [Module ℂ V] [Fintype ν] [LinearOrder ν] [Fintype κ] [Fintype δ] [DecidableEq δ] (lam : ι → ℂ)
  (M : UnitaryGKModule sg V) (B : PB sg ν κ) (w : Coef δ lam),
  CompactGlRelations sg (CochainCoefficientAction B w) ∧ IsCompactAdjoint sg (ipU _) (CochainCoefficientAction B w) ∧
  (∀ φ : (Finset ν × δ → ℂ) →ₗ[ℂ] V, (∀ a b, sg a = sg b → ∀ x, φ (CochainCoefficientAction B w a b x) = M.L (single a b 1) (φ x)) →
    IsCompactInvariantCochain M B w fun p => φ (Pi.single p 1)) ∧
  (∀ c, IsCompactInvariantCochain M B w c → ∀ a b, sg a = sg b → ∀ x : Finset ν × δ → ℂ,
    ∑ p, CochainCoefficientAction B w a b x p • c p = M.L (single a b 1) (∑ p, x p • c p))
def CochainCoefficientsTopVector : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (sg : ι → Bool) (ν κ δ : Type)
  [Fintype ν] [LinearOrder ν] [Fintype κ] [Fintype δ] [DecidableEq δ] (lam : ι → ℂ)
  (B : PB sg ν κ) (w : Coef δ lam) (r : ι → ℝ), Function.Injective r → ∀ (u : δ → ℂ) (μ : ι → ℝ), u ≠ 0 →
  Wt (dualCoefficientAction w) μ u → IsCompactHighestWeight sg r (dualCoefficientAction w) u →
  ∃ y : Finset ν × δ → ℂ, y ≠ 0 ∧ (∀ p, 2 * p.1.card ≠ Fintype.card ν → y p = 0) ∧
    Wt (CochainCoefficientAction B w) (μ + rn sg r) y ∧ IsCompactHighestWeight sg r (CochainCoefficientAction B w) y
def CochainCoefficientsWeights : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (sg : ι → Bool) (ν κ δ : Type)
  [Fintype ν] [LinearOrder ν] [Fintype κ] [Fintype δ] [DecidableEq δ] (lam : ι → ℂ)
  (B : PB sg ν κ) (w : Coef δ lam) (d : ℕ) (y : Finset ν × δ → ℂ) (σ : ι → ℝ), y ≠ 0 →
  (∀ p, p.1.card ≠ d → y p = 0) → Wt (CochainCoefficientAction B w) σ y →
  ∃ (u : δ → ℂ) (μ : ι → ℝ) (S : Finset (ι × ι)), u ≠ 0 ∧ Wt (dualCoefficientAction w) μ u ∧ S.card = d ∧
    (∀ q ∈ S, sg q.1 ≠ sg q.2) ∧ σ = μ + fun a => ∑ q ∈ S, ((if q.1 = a then 1 else 0) - (if q.2 = a then 1 else 0))
end UnitaryBaseChange.UnitaryModuleCohomology
