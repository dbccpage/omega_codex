import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.GaloisExtension
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusAbovePlace

theorem frob_over {F L : Type} [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
    [Algebra.IsAlgebraic F L] (s : ValuationSubring L)
    [Finite (IsLocalRing.ResidueField (s.comap (algebraMap F L)))] (k : ℕ) :
    ∃ g : L ≃ₐ[F] L, (∀ a, g a ∈ s ↔ a ∈ s) ∧ ∀ a ∈ s,
      s.valuation (g a - a ^ (Nat.card (IsLocalRing.ResidueField (s.comap (algebraMap F L))) ^ k)) < 1 := by
  haveI : IsAlgClosure F L := ⟨inferInstance, inferInstance⟩
  haveI : Normal F L := IsAlgClosure.normal F L
  set A := s.comap (algebraMap F L)
  let E := separableClosure F L
  letI : Algebra A E := ((algebraMap F E).comp A.subtype).toAlgebra
  haveI : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let w : ValuationSubring E := s.comap (algebraMap E L)
  have hw : w.comap (algebraMap F E) = A := by
    simp only [w, A, ValuationSubring.comap_comap]
    rw [← IsScalarTower.algebraMap_eq]
  obtain ⟨τ, hstab, hfr⟩ := exists_frobenius_at_valuationSubring A w hw k
  let g : L ≃ₐ[F] L := τ.liftNormal L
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

end FrobeniusAbovePlace
end G
end PadicSections
