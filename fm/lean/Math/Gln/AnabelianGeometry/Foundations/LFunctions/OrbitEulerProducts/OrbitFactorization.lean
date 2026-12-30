import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.EulerFactorComparison
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.OrbitEulerFactor
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.PeriodicOrbits

noncomputable section

namespace PadicSections
namespace G
namespace OrbitEulerProductCoeff

open PowerSeries HR PowerSeriesDlog EulerProductValuationRing PermPowerOrbits
open Classical

theorem map_constantCoeff_oneSubMulXPow {R : Type} [CommRing R] (y : R) (f : ℕ) :
    Units.map (constantCoeff (R := R)).toMonoidHom (oneSubCMulXPowUnit y f) = 1 := by
  ext1
  by_cases hf : f = 0
  · simp [oneSubCMulXPowUnit, hf]
  · rw [Units.coe_map, oneSubCMulXPowUnit_val _ hf]; simp [hf]

theorem constantCoeff_eulerFactorProdValuationRing (PP : ValuationSubring Qb) (E : UnitsGroupRing₂) (f : ℕ) :
    constantCoeff ((eulerFactorProdValuationRing PP E f : (PowerSeries PP)ˣ) : PowerSeries PP) = 1 := by
  have h : Units.map (constantCoeff (R := PP)).toMonoidHom (eulerFactorProdValuationRing PP E f) = 1 := by
    unfold eulerFactorProdValuationRing
    rw [map_finsuppProd]
    unfold Finsupp.prod
    refine Finset.prod_eq_one fun x _ => ?_
    dsimp only
    rw [map_zpow, map_constantCoeff_oneSubMulXPow, one_zpow]
  have h2 := congrArg (fun u : PPˣ => (u : PP)) h
  simpa using h2

theorem eq_of_mul_eq_one_of_mul_eq_one₂ {R : Type} [CommRing R] {a b c : R} (h1 : a * c = 1) (h2 : b * c = 1) :
    a = b := by
  calc a = a * (b * c) := by rw [h2, mul_one]
    _ = b * (a * c) := by ring
    _ = b := by rw [h1, mul_one]

theorem weightedOrbitZeta_eq_mul_sdiff_orbit {k X : Type} [Field k] (ph : Equiv.Perm X)
    (hfin : ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(ph ^ j)).Finite) (w : X → k)
    (Y : Finset X) (y : X) (hf : 0 < Function.minimalPeriod ph y)
    (hOY : orb ph y ⊆ Y) :
    weightedOrbitZeta ph ((Y : Set X).indicator w) =
      (eulKf (unitGroupRingBracket (∏ i ∈ Finset.range (Function.minimalPeriod ph y), w ((ph ^ i) y)))
        (Function.minimalPeriod ph y) : PowerSeries k) *
      weightedOrbitZeta ph (((Y \ orb ph y : Finset X) : Set X).indicator w) := by
  classical
  obtain ⟨-, -, h3, -⟩ := weightZetaRules_holds k X ph hfin
  have hO := orb_stable ph y hf
  rw [h3 _ (orb ph y : Set X) hO]
  have e1 : (orb ph y : Set X).indicator ((Y : Set X).indicator w) = (orb ph y : Set X).indicator w := by
    rw [Set.indicator_indicator, Set.inter_eq_left.mpr (by exact_mod_cast hOY)]
  have e2 : (orb ph y : Set X)ᶜ.indicator ((Y : Set X).indicator w) =
      ((Y \ orb ph y : Finset X) : Set X).indicator w := by
    rw [Set.indicator_indicator]
    congr 1
    ext x
    simp [and_comm]
  rw [e1, e2]
  congr 1
  have hz := ZetaOrbitEulerFactor.zeta_orbit weightZetaRules_holds ph hfin ((orb ph y : Set X).indicator w) y hf
    (fun x hx => by
      have : x ∉ (orb ph y : Set X) := by rwa [Finset.mem_coe, mem_orb ph y hf]
      simp [this])
  have hc : ∏ i ∈ Finset.range (Function.minimalPeriod ph y), (orb ph y : Set X).indicator w ((ph ^ i) y) =
      ∏ i ∈ Finset.range (Function.minimalPeriod ph y), w ((ph ^ i) y) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (ph ^ i) y ∈ (orb ph y : Set X) := by
      rw [Finset.mem_coe, mem_orb ph y hf]; exact ⟨i, rfl⟩
    simp [this]
  rw [hc] at hz
  exact eq_of_mul_eq_one_of_mul_eq_one₂ hz (eulKf_unitGroupRingBracket _ hf.ne')

end OrbitEulerProductCoeff
end G
end PadicSections
