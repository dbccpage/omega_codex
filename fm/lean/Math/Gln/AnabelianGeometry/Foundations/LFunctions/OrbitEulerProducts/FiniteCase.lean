import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.OrbitFactorization

noncomputable section

namespace PadicSections
namespace G
namespace OrbitEulerProductCoeff

open PowerSeries HR PowerSeriesDlog EulerProductValuationRing PermPowerOrbits
open Classical

def FixedPointExponentHypothesis (PP : ValuationSubring Qb) {X : Type} (ph : Equiv.Perm X) (Nu : Type) [Fintype Nu]
    (w : Nu → X → IsLocalRing.ResidueField PP) (e : ℕ → X → UnitsGroupRing₂) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ x, (ph ^ j) x = x →
    (∀ y ∈ (e j x).coeff.support, (y : Qb) ∈ PP) ∧
    (∀ i : ℕ, 1 ≤ i → e (j * i) x = groupRingPowerMap i (e j x)) ∧ e j (ph x) = e j x ∧
    uMap PP (e j x) = ∑ ν, unitGroupRingBracket (∏ i ∈ Finset.range j, w ν ((ph ^ i) x))

theorem fix_orb {X : Type} (ph : Equiv.Perm X) (y : X) (hf : 0 < Function.minimalPeriod ph y)
    (i j : ℕ) : (ph ^ j) ((ph ^ i) y) = (ph ^ i) y ↔ Function.minimalPeriod ph y ∣ j := by
  rw [fixed_iff, period_pow ph i y hf]

theorem e_orb (PP : ValuationSubring Qb) {X : Type} (ph : Equiv.Perm X) (Nu : Type) [Fintype Nu]
    (w : Nu → X → IsLocalRing.ResidueField PP) (e : ℕ → X → UnitsGroupRing₂) (hE : FixedPointExponentHypothesis PP ph Nu w e)
    (y : X) (hf : 0 < Function.minimalPeriod ph y) (j : ℕ) (hj : 1 ≤ j)
    (hfj : Function.minimalPeriod ph y ∣ j) (i : ℕ) :
    e j ((ph ^ i) y) = groupRingPowerMap (j / Function.minimalPeriod ph y) (e (Function.minimalPeriod ph y) y) := by
  have hyj : (ph ^ j) y = y := (fixed_iff ph j y).2 hfj
  have hinv : ∀ i : ℕ, e j ((ph ^ i) y) = e j y := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hfix : (ph ^ j) ((ph ^ i) y) = (ph ^ i) y := by
        rw [pow_apply_pow, add_comm, ← pow_apply_pow, hyj]
      rw [pow_succ', Equiv.Perm.mul_apply, (hE j hj ((ph ^ i) y) hfix).2.2.1, ih]
  rw [hinv i]
  obtain ⟨k, hk⟩ := hfj
  have hyf : (ph ^ Function.minimalPeriod ph y) y = y := (fixed_iff ph _ y).2 dvd_rfl
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk; omega
    · omega
  rw [hk, Nat.mul_div_cancel_left k hf]
  exact (hE _ hf y hyf).2.1 k hk1

end OrbitEulerProductCoeff
end G
end PadicSections

namespace PadicSections
namespace G
namespace OrbitEulerProductCoeff

open PowerSeries HR PowerSeriesDlog EulerProductValuationRing PermPowerOrbits
open Classical

theorem exists_unit_dlog_coeff_eq_fixed_point_sum (PP : ValuationSubring Qb) {X : Type} (ph : Equiv.Perm X)
    (hfin : ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(ph ^ j)).Finite) (Nu : Type) [Fintype Nu]
    (w : Nu → X → IsLocalRing.ResidueField PP) (e : ℕ → X → UnitsGroupRing₂) (hE : FixedPointExponentHypothesis PP ph Nu w e) (n : ℕ) :
    ∀ Y : Finset X, Y.card = n → (∀ x, ph x ∈ Y ↔ x ∈ Y) → ∃ U : (PowerSeries PP)ˣ,
      constantCoeff (U : PowerSeries PP) = 1 ∧
      PowerSeries.map (IsLocalRing.residue PP) (U : PowerSeries PP) =
        ∏ ν, weightedOrbitZeta ph ((Y : Set X).indicator (w ν)) ∧
      ∀ j, 1 ≤ j → ((coeff j (dlog U) : PP) : Qb) =
        ∑ x ∈ Y, if (ph ^ j) x = x then groupRingSumHom (e j x) else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y hn hYs
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · refine ⟨1, by simp, ?_, ?_⟩
    · have h0 : ∀ ν, ((∅ : Finset X) : Set X).indicator (w ν) = 0 := fun ν => by ext; simp
      simp only [h0, weightZeta_zero, Finset.prod_const_one, Units.val_one, map_one]
    · intro j _
      simp [dlog_one]
  · have hYs2 : ∀ x, ph x ∈ (Y : Set X) ↔ x ∈ (Y : Set X) := by simpa using hYs
    have hf : 0 < Function.minimalPeriod ph y := period_pos ph (Y : Set X) Y.finite_toSet hYs2 hy
    have hOY : orb ph y ⊆ Y := by
      intro x hx
      obtain ⟨i, rfl⟩ := (mem_orb ph y hf x).1 hx
      exact stable_pow ph (Y : Set X) hYs2 (Finset.mem_coe.2 hy) i
    have hyO : y ∈ orb ph y := (mem_orb ph y hf y).2 ⟨0, by simp⟩
    have hlt : (Y \ orb ph y).card < n := by
      rw [← hn]; exact Finset.card_lt_card (Finset.sdiff_ssubset hOY ⟨y, hyO⟩)
    have hYs' : ∀ x, ph x ∈ Y \ orb ph y ↔ x ∈ Y \ orb ph y := by
      intro x
      have := orb_stable ph y hf x
      simp only [Finset.mem_coe] at this
      simp only [Finset.mem_sdiff, hYs x, this]
    obtain ⟨U', h1, h2, h3⟩ := ih _ hlt (Y \ orb ph y) rfl hYs'
    have hyf : (ph ^ Function.minimalPeriod ph y) y = y := (fixed_iff ph _ y).2 dvd_rfl
    obtain ⟨hsupp, -, -, hu⟩ := hE _ hf y hyf
    refine ⟨U' * eulerFactorProdValuationRing PP (e (Function.minimalPeriod ph y) y) (Function.minimalPeriod ph y), ?_, ?_, ?_⟩
    · rw [Units.val_mul, map_mul, h1, constantCoeff_eulerFactorProdValuationRing, mul_one]
    · rw [Units.val_mul, map_mul, h2]
      have hr := congrArg (fun u : (PowerSeries (IsLocalRing.ResidueField PP))ˣ => (u : PowerSeries (IsLocalRing.ResidueField PP)))
        (eulerFactorProdValuationRing_res PP _ hsupp (Function.minimalPeriod ph y))
      simp only [Units.coe_map] at hr
      erw [hr]
      rw [hu, eulKf_sum, Units.coe_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ν _ => ?_
      rw [weightedOrbitZeta_eq_mul_sdiff_orbit ph hfin (w ν) Y y hf hOY, mul_comm]
    · intro j hj
      rw [dlog_mul, map_add]
      change PP.subtype (_ + _) = _
      rw [map_add]
      change ((coeff j (dlog U') : PP) : Qb) + ((coeff j (dlog (eulerFactorProdValuationRing PP _ _)) : PP) : Qb) = _
      rw [h3 j hj, eulerFactorProdValuationRing_dlog_coeff PP _ hsupp hf.ne' j, ← Finset.sum_sdiff hOY]
      congr 1
      rw [sum_orb]
      by_cases hfj : Function.minimalPeriod ph y ∣ j
      · rw [if_pos ⟨by omega, hfj⟩]
        rw [Finset.sum_congr rfl (fun i _ => by
          rw [if_pos ((fix_orb ph y hf i j).2 hfj), e_orb PP ph Nu w e hE y hf j hj hfj i])]
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · rw [if_neg (fun h => hfj h.2)]
        exact (Finset.sum_eq_zero fun i _ => if_neg (fun h => hfj ((fix_orb ph y hf i j).1 h))).symm

end OrbitEulerProductCoeff
end G
end PadicSections
