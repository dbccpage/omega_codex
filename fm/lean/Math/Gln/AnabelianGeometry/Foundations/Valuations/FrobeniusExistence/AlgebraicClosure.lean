import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.GaloisExtension

namespace PadicSections
namespace G

theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem₇ {F : Type*} [Field F] (w : ValuationSubring F) (x : F) :
    w.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ w) := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [hx, false_or]
  rw [← w.valuation_le_one_iff, not_le, map_inv₀, one_lt_inv_iff₀]
  have : 0 < w.valuation x := (Valuation.pos_iff _).2 hx
  tauto

theorem comap_valuation_lt_one_iff_map {F L : Type*} [Field F] [Field L] (f : F →+* L) (s : ValuationSubring L)
    (x : F) : (s.comap f).valuation x < 1 ↔ s.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₇, valuation_lt_one_iff_eq_zero_or_inv_not_mem₇, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem exists_frobenius_algClosure_pow_card {K : Type} [Field K] (s : ValuationSubring (HE.Cl K))
    [Finite (IsLocalRing.ResidueField (HE.below s))] (k : ℕ) :
    ∃ g : HE.GK K, (∀ a, g a ∈ s ↔ a ∈ s) ∧ ∀ a ∈ s,
      s.valuation (g a - a ^ (Nat.card (IsLocalRing.ResidueField (HE.below s)) ^ k)) < 1 := by
  set L := HE.Cl K
  set A := HE.below s
  let E := separableClosure K L
  letI : Algebra A E := ((algebraMap K E).comp A.subtype).toAlgebra
  haveI : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let w : ValuationSubring E := s.comap (algebraMap E L)
  have hw : w.comap (algebraMap K E) = A := by
    simp only [w, A, HE.below, ValuationSubring.comap_comap]
    rw [← IsScalarTower.algebraMap_eq]
  obtain ⟨τ, hstab, hfr⟩ := exists_frobenius_at_valuationSubring A w hw k
  set N := Nat.card (IsLocalRing.ResidueField A) ^ k
  let g : HE.GK K := τ.liftNormal L
  have hg : ∀ e : E, g (algebraMap E L e) = algebraMap E L (τ e) :=
    fun e => AlgEquiv.liftNormal_commutes τ L e
  refine ⟨g, fun a => ?_, fun a ha => ?_⟩
  all_goals
    let q := ringExpChar E
    haveI : ExpChar L q := expChar_of_injective_algebraMap (algebraMap E L).injective q
    obtain ⟨m, e0, he0⟩ := IsPurelyInseparable.pow_mem E q a
    have hM : q ^ m ≠ 0 := pow_ne_zero _ (expChar_ne_zero E q)
    have hgM : g a ^ q ^ m = algebraMap E L (τ e0) := by rw [← map_pow, ← he0, hg]
  · have e1 : ∀ x : L, x ∈ s ↔ x ^ q ^ m ∈ s := by
      intro x
      rw [← s.valuation_le_one_iff, ← s.valuation_le_one_iff, map_pow,
        pow_le_one_iff_of_nonneg zero_le hM]
    rw [e1, e1 a, hgM, ← he0]
    exact hstab e0
  · have he0w : e0 ∈ w := by
      change algebraMap E L e0 ∈ s
      rw [he0]; exact s.pow_mem ha _
    have h1 := hfr e0 he0w
    rw [comap_valuation_lt_one_iff_map] at h1
    rw [← pow_lt_one_iff_of_nonneg zero_le hM, ← map_pow, sub_pow_expChar_pow, hgM,
      ← pow_mul, mul_comm, pow_mul, ← he0, ← map_pow, ← map_sub]
    exact h1

end G
end PadicSections
