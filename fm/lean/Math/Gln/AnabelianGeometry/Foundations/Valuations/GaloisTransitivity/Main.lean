import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaloisTransitivity.UnitDenominator
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.Defs

noncomputable section

namespace PadicSections
namespace G

open scoped Pointwise

theorem comap_endomorphism_valuation_lt_one_iff {L : Type} [Field L] (B : ValuationSubring L) (f : L →+* L)
    (x : L) : (B.comap f).valuation x < 1 ↔ B.valuation (f x) < 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [PadicSections.H.valuation_lt_one_iff_inv_notMem₁₂ _ hx, PadicSections.H.valuation_lt_one_iff_inv_notMem₁₂ _ ((_root_.map_ne_zero f).2 hx),
      ValuationSubring.mem_comap, map_inv₀]

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] (A : ValuationSubring K)
  [Algebra A L] [IsScalarTower A K L]

theorem algebraMap_subring_mem_of_comap_eq (B : ValuationSubring L) (hB : B.comap (algebraMap K L) = A)
    (a : A) : algebraMap A L a ∈ B := by
  rw [IsScalarTower.algebraMap_apply A K L]
  have ha : (a : K) ∈ B.comap (algebraMap K L) := by rw [hB]; exact a.2
  exact ha

def CentreOnIntegralClosure (B : ValuationSubring L) (hB : B.comap (algebraMap K L) = A) :
    Ideal (integralClosure A L) :=
  (IsLocalRing.maximalIdeal B).comap ((algebraMap (integralClosure A L) L).codRestrict B
    (fun s => mem_valuationSubring_of_isIntegral₉ A B (algebraMap_subring_mem_of_comap_eq A B hB)
      ((mem_integralClosure_iff _ _).1 s.2)))

instance centre_integralClosure_isPrime (B : ValuationSubring L) (hB : B.comap (algebraMap K L) = A) :
    (CentreOnIntegralClosure A B hB).IsPrime := by
  unfold CentreOnIntegralClosure; infer_instance

theorem mem_centre_integralClosure_iff (B : ValuationSubring L) (hB : B.comap (algebraMap K L) = A)
    (s : integralClosure A L) :
    s ∈ CentreOnIntegralClosure A B hB ↔ B.valuation (s : L) < 1 := by
  unfold CentreOnIntegralClosure
  rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

end

theorem galois_transitive_on_valuations_holds : GaloisTransitiveOnValuationSubrings := by
  intro K L _ _ _ _ _ B₁ B₂ hc
  set A := B₁.comap (algebraMap K L) with hA
  letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension K L
  haveI hInv : Algebra.IsInvariant A (integralClosure A L)
      (integralClosure A L ≃ₐ[A] integralClosure A L) :=
    Algebra.isInvariant_of_isGalois' A K L (integralClosure A L)
  haveI : Finite (integralClosure A L ≃ₐ[A] integralClosure A L) :=
    Finite.of_equiv _ (galRestrict A K L (integralClosure A L)).toEquiv
  have h1 : B₁.comap (algebraMap K L) = A := rfl
  have h2 : B₂.comap (algebraMap K L) = A := hc.symm
  have hund : (CentreOnIntegralClosure A B₁ h1).under A = (CentreOnIntegralClosure A B₂ h2).under A := by
    ext a
    rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, mem_centre_integralClosure_iff,
      mem_centre_integralClosure_iff]
    change B₁.valuation (algebraMap A L a) < 1 ↔ B₂.valuation (algebraMap A L a) < 1
    rw [IsScalarTower.algebraMap_apply A K L, ← valuation_lt_one_iff_algebraMap_lt_one A B₁ h1,
      ← valuation_lt_one_iff_algebraMap_lt_one A B₂ h2]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A (integralClosure A L)
    (integralClosure A L ≃ₐ[A] integralClosure A L) _ _ hund
  set σ : L ≃ₐ[K] L := (galRestrict A K L (integralClosure A L)).symm g with hσ
  have hgσ : galRestrict A K L (integralClosure A L) σ = g := by rw [hσ]; simp
  refine ⟨σ, ?_⟩
  set B₃ := B₁.comap (σ.symm : L →+* L) with hB₃
  have h3 : B₃.comap (algebraMap K L) = A := by
    ext x
    rw [hB₃, ValuationSubring.mem_comap, ValuationSubring.mem_comap, hA, ValuationSubring.mem_comap]
    change σ.symm (algebraMap K L x) ∈ B₁ ↔ _
    rw [AlgEquiv.commutes]
  have hctr : ∀ s : L, IsIntegral A s → (B₂.valuation s < 1 ↔ B₃.valuation s < 1) := by
    intro s hs
    set sc : integralClosure A L := ⟨s, (mem_integralClosure_iff _ _).2 hs⟩
    have e1 := mem_centre_integralClosure_iff A B₂ h2 sc
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_centre_integralClosure_iff] at e1
    rw [← e1, hB₃, comap_endomorphism_valuation_lt_one_iff]
    have e2 : ((g⁻¹ • sc : integralClosure A L) : L) = σ.symm s := by
      rw [← hgσ, ← map_inv, AlgEquiv.smul_def]
      change algebraMap (integralClosure A L) L _ = _
      rw [algebraMap_galRestrict_apply]
      rfl
    rw [e2]
    rfl
  apply le_antisymm
  · exact valuationSubring_le_of_integral_lt_one A B₂ B₃ h2 (algebraMap_subring_mem_of_comap_eq A B₃ h3)
      (fun s hs h => (hctr s hs).2 h)
  · exact valuationSubring_le_of_integral_lt_one A B₃ B₂ h3 (algebraMap_subring_mem_of_comap_eq A B₂ h2)
      (fun s hs h => (hctr s hs).1 h)

end G
end PadicSections
