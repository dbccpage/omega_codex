import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
noncomputable section
open MvPolynomial

variable {k K Ω : Type} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]

theorem exists_valuationSubring_dominating_aeval {n : ℕ} (θ : Fin n → K) (hθ : AlgebraicIndependent k θ) (t : Fin n → Ω) :
    ∃ V : ValuationSubring K, ∀ q : MvPolynomial (Fin n) k, aeval θ q ∈ V ∧
      (aeval t q = 0 ↔ V.valuation (aeval θ q) < 1) := by
  classical
  let ψ : MvPolynomial (Fin n) k →+* K := (aeval θ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom
  let A : Subring K := ψ.range
  let e : MvPolynomial (Fin n) k ≃+* A := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun a b h => hθ (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  let ft : MvPolynomial (Fin n) k →+* Ω := (aeval t : MvPolynomial (Fin n) k →ₐ[k] Ω).toRingHom
  let P0 : Ideal A := Ideal.comap e.symm.toRingHom (RingHom.ker ft)
  have : (RingHom.ker ft).IsPrime := RingHom.ker_isPrime ft
  have : P0.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨hle, hloc⟩ := (LocalSubring.ofPrime A P0).exists_le_valuationSubring.choose_spec
  refine ⟨(LocalSubring.ofPrime A P0).exists_le_valuationSubring.choose, fun q => ?_⟩
  set V := (LocalSubring.ofPrime A P0).exists_le_valuationSubring.choose
  have hA : ψ q ∈ A := ⟨q, rfl⟩
  have hV : ψ q ∈ V := hle (LocalSubring.le_ofPrime A P0 hA)
  refine ⟨hV, ?_⟩
  have hP : (⟨ψ q, hA⟩ : A) ∈ P0 ↔ ft q = 0 := by
    have : e.symm ⟨ψ q, hA⟩ = q := e.symm_apply_apply q
    show ft (e.symm ⟨ψ q, hA⟩) = 0 ↔ _
    rw [this]
  let b : (LocalSubring.ofPrime A P0).toSubring := algebraMap A _ ⟨ψ q, hA⟩
  constructor
  · intro h0
    have hm : b ∈ IsLocalRing.maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P0 _).mpr (hP.mpr h0)
    have hnu : ¬ IsUnit (Subring.inclusion hle b) := fun hu => hm (isUnit_of_map_unit _ _ hu)
    have h1 : ¬ V.valuation (ψ q) = 1 := fun h => hnu ((V.valuation_eq_one_iff ⟨ψ q, hV⟩).mpr h)
    exact lt_of_le_of_ne (V.valuation_le_one ⟨ψ q, hV⟩) h1
  · intro hlt
    by_contra h0
    have hu : IsUnit b := IsLocalization.map_units _ (⟨⟨ψ q, hA⟩, fun h => h0 (hP.mp h)⟩ : P0.primeCompl)
    have h1 : V.valuation (aeval θ q) = 1 := (V.valuation_eq_one_iff ⟨ψ q, hV⟩).mp (hu.map (Subring.inclusion hle))
    rw [h1] at hlt
    exact lt_irrefl _ hlt

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
