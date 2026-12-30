import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.Basic
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup

namespace PadicSections
namespace G
namespace PlaceActionConjDegree

variable {E : Type} [Field E]

theorem act_mul (g h : HE.GK E) (W : ValuationSubring (HE.Cl E)) :
    HE.act (g * h) W = HE.act g (HE.act h W) := by
  ext a
  show (g * h).symm a ∈ W ↔ h.symm (g.symm a) ∈ W
  rfl

theorem act_keeps {s : HE.GK E} {W : ValuationSubring (HE.Cl E)} (h : HE.CKeeps s W) :
    HE.act s W = W := by
  ext a
  show s.symm a ∈ W ↔ a ∈ W
  have := h (s.symm a)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem cDegIs_conj (p : ℕ) {y : HE.GK E} {a : ProfiniteInteger} (h : HE.CDegIs p y a) (g : HE.GK E) :
    HE.CDegIs p (g * y * g⁻¹) a := by
  intro n c hc hcn
  have hgc : g⁻¹ c ∈ HE.kSet (K := E) p := by
    obtain ⟨N, hN, hcN⟩ := hc
    exact ⟨N, hN, by rw [← map_pow, hcN]⟩
  have hgn : (g⁻¹ c) ^ (p ^ (n : ℕ)) = g⁻¹ c := by rw [← map_pow, hcn]
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h n _ hgc hgn, map_pow, ← AlgEquiv.mul_apply,
    mul_inv_cancel, AlgEquiv.one_apply]

theorem mem_of_isProRElement_of_relIndex_lt {X : Type} [Group X] [TopologicalSpace X] (N N₁ : Subgroup X) (hN₁ : IsOpenNormalSubgroup N₁)
    {r : ℕ} (hr : r.Prime) (hpos : 0 < N₁.relIndex N) (hc : N₁.relIndex N < r) (y : X) (hyN : y ∈ N)
    (hy : IsProRElement r y) : y ∈ N₁ := by
  have := hN₁.2
  obtain ⟨k, hk⟩ := hy N₁ hN₁
  have hH : (N₁.subgroupOf N).Normal := Subgroup.Normal.subgroupOf inferInstance N
  have hfin : (N₁.subgroupOf N).FiniteIndex := ⟨by rw [← Subgroup.relIndex]; omega⟩
  have hfin' : Finite (N ⧸ N₁.subgroupOf N) := Subgroup.finite_quotient_of_finiteIndex
  set Y : N := ⟨y, hyN⟩
  have h1 : (QuotientGroup.mk Y : N ⧸ N₁.subgroupOf N) ^ (r ^ k) = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact hk
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hr).1 (orderOf_dvd_of_pow_eq_one h1)
  have hd : orderOf (QuotientGroup.mk Y : N ⧸ N₁.subgroupOf N) ∣ Nat.card (N ⧸ N₁.subgroupOf N) :=
    orderOf_dvd_natCard _
  have hcard : Nat.card (N ⧸ N₁.subgroupOf N) = N₁.relIndex N := rfl
  have hle := Nat.le_of_dvd (by omega) hd
  rw [hj, hcard] at hle
  have hj0 : j = 0 := by
    by_contra h0
    have : r ≤ r ^ j := Nat.le_self_pow h0 r
    omega
  rw [hj0, pow_zero, orderOf_eq_one_iff, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hj
  exact hj

end PlaceActionConjDegree
end G
end PadicSections
