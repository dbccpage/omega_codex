import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.LevelsIsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

def IntegralOnUnipotentCompactDomain : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (S₀ : Finset (Pl k)) (F : G k m → ℂ) (F₀ : ℂ) (ε' : ℝ) (M' : (Ad k)ˣ), Continuous F → IsInvariantUnipotentTrivialColumns 0 F → F₀ ≠ 0 → 0 < ε' → ε' ≤ 1 / 2 → IsModulus₂ Set.univ M' →
  (∀ h, (∀ u ∉ S₀, NK u h) → F h ≠ 0 → ∃ y, Uni y ∧ y * h ∈ (BoundedEntriesSet₂ 2 : Set (G k m))) → (∀ h, (∀ u ∉ S₀, NK u h) → 0 ≤ (F h / F₀).re) → (∀ y, Near Set.univ ε' M' y → 1 / 2 ≤ (F y / F₀).re) →
  Differentiable ℂ (fun s : ℂ => ∫ h in {h | ∀ u ∉ S₀, NK u h}, F h * exp ((s - 1 / 2) * lnd h) ∂qm k m 0) ∧ ∫ h in {h | ∀ u ∉ S₀, NK u h}, F h * exp (((1 / 2 : ℂ) - 1 / 2) * lnd h) ∂qm k m 0 ≠ 0
def KernelActionOnWhittakerAtInfinity : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m r : ℕ) (c : k) (ν : Measure (GL (Fin (m + 1)) (EE k))) [ν.IsHaarMeasure] (β : GL (Fin (m + 1)) (EE k) → ℝ) (κ : GL (Fin (m + 1)) (EE k) → ℂ) (a : GL (Fin m) (EE k) → ℂ), KDf r ν κ →
  (∀ (W : GL (Fin (m + 1)) (EE k) → ℂ) (C : ℝ), Continuous W → (∀ x, ‖W x‖ ≤ C * nm x ^ r) → (∀ u x, Uni u → W (u * x) = psi (algebraMap k _ c * infiniteInclusion (sup 0 u)) * W x) → ∀ h, ∫ x, W (up m.le_succ h * x) * κ x ∂ν = a h * ∫ x, W x * β x ∂ν) →
  ∀ Φ : G k (m + 1) → ℂ, HasModerateGrowthOfOrder r Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ → ∀ g₀ : G k (m + 1), glInfiniteComponent g₀ = 1 → ∀ h, co c 0 (cvE ν κ Φ) (g₀ * jE (up m.le_succ h)) = a h * ∫ x, co c 0 Φ (g₀ * jE x) * β x ∂ν
def UnipotentFactorisationUpperBlock : Prop := ∀ (R : Type) [CommRing R] (m : ℕ) (h : GL (Fin m) R) (b η : GL (Fin (m + 1)) R), Uni b → up m.le_succ h = b * η → ∃ b' η' : GL (Fin m) R, Uni b' ∧ h = b' * η' ∧
  (∀ i j : Fin m, η'.val i j = η.val i.castSucc j.castSucc ∧ η'.inv i j = η.inv i.castSucc j.castSucc) ∧ sup 0 b = sup 0 b' - ∑ i : Fin m, if i.val + 1 = m then η.val i.castSucc (Fin.last m) else 0
def ExistsPreparedPair : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) (S : Finset (Pl k)) (a b : Sys k) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) w w' κ κ', 0 < m → v ∈ S → IsUnramifiedCharacterOff c (S : Set (Pl k)) →
  AA c S a Φ → AA (-c) S b Ξ → WhittakerFactorsAtPlace₂ v c Φ w κ → WhittakerFactorsAtPlace₂ v (-c) Ξ w' κ' → ∃ (r : ℕ) (Φ₁ : G k (m + 1) → ℂ) (κ₁ : G k (m + 1) → ℂ) (F₀ : ℂ) (ε' : ℝ) (M' : (Ad k)ˣ), IsPreparedAutomorphicVector c S a r Φ₁ ∧ HasModerateGrowthOfOrder r Ξ ∧ WhittakerFactorsAtPlace₂ v c Φ₁ w κ₁ ∧ F₀ ≠ 0 ∧ 0 < ε' ∧ ε' ≤ 1 / 2 ∧ IsModulus₂ Set.univ M' ∧
    Continuous (fun h => κ₁ (up m.le_succ h) * κ' h) ∧ IsInvariantUnipotentTrivialColumns 0 (fun h => κ₁ (up m.le_succ h) * κ' h) ∧
    (∀ h, (∀ u ∉ S.erase v, NK u h) → κ₁ (up m.le_succ h) * κ' h ≠ 0 → ∃ y, Uni y ∧ y * h ∈ (BoundedEntriesSet₂ 2 : Set (G k m))) ∧ (∀ h, (∀ u ∉ S.erase v, NK u h) → 0 ≤ (κ₁ (up m.le_succ h) * κ' h / F₀).re) ∧
    ∀ y, Near Set.univ ε' M' y → 1 / 2 ≤ (κ₁ (up m.le_succ y) * κ' y / F₀).re

end GeneralLinearForms.GammaMultiplicativity
