import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.DivisorPullback
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.ValuationPullback
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.GaloisFrobeniusFixedField
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

namespace PadicSections
namespace G

open B ConstantElementsSubfield ConstantsAlgebraicClosure

attribute [local instance] constantExtensionAlgebra

section
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem comap_algebraMap_placeComap_algEquiv (σ : ConstantFieldCompositum₃ ka K ≃ₐ[K] ConstantFieldCompositum₃ ka K) (W : HPlace (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K)) :
    (PlaceComapRingEquiv (algebraMap_constant_mem_valuationSubring₂ ka K) σ.toRingEquiv W).1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) =
      W.1.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) := by
  show (W.1.comap (σ.toRingEquiv : ConstantFieldCompositum₃ ka K →+* ConstantFieldCompositum₃ ka K)).comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = _
  rw [ValuationSubring.comap_comap]
  congr 1
  ext a
  exact congrArg Subtype.val (σ.commutes a)

theorem algEquiv_mem_LSp_conormDivisor (hP : ConstExtPlacesCard) (hK : IsFunField ka K) (D : HDiv ka K)
    (σ : ConstantFieldCompositum₃ ka K ≃ₐ[K] ConstantFieldCompositum₃ ka K) (f : ConstantFieldCompositum₃ ka K) (hf : f ∈ LSp (ConormDivisor ka K hP hK D)) :
    σ f ∈ LSp (ConormDivisor ka K hP hK D) := by
  rw [mem_riemannRochSpace_iff_inL₃] at hf ⊢
  exact inL_map_of_placeComapRingEquiv_invariant (algebraMap_constant_mem_valuationSubring₂ ka K) σ.toRingEquiv _
    (fun W => conormDivisor_congr hP hK D _ _ (comap_algebraMap_placeComap_algEquiv σ W)) f hf

theorem mem_LSp_of_algebraMap_mem_conormDivisor (hP : ConstExtPlacesCard) (hPl : ConstExtPlaceOverUnramified) (hK : IsFunField ka K)
    (D : HDiv ka K) (a : K) (ha : algebraMap K (ConstantFieldCompositum₃ ka K) a ∈ LSp (ConormDivisor ka K hP hK D)) :
    a ∈ LSp D := by
  rw [mem_riemannRochSpace_iff_inL₃] at ha ⊢
  intro V t ht
  obtain ⟨⟨W, hW⟩, hU⟩ := hPl ka K hK V
  have htW := hU t ht W hW
  have h := ha W _ htW
  rw [conormDivisor_eq hP hK D V W hW] at h
  have := (valuation_comap_le_zpow_iff (algebraMap K (ConstantFieldCompositum₃ ka K)) W.1 a t (-(D V))).2 h
  rwa [hW] at this

theorem constExt_frobenius_map_smul (φ : ConstantFieldCompositum₃ ka K ≃ₐ[K] ConstantFieldCompositum₃ ka K)
    (hφ : ∀ y : ConstantFieldCompositum₃ ka K, (∃ n : ℕ, 1 ≤ n ∧ y ^ (Nat.card ka ^ n) = y) → φ y = y ^ Nat.card ka)
    (c : closureConstantSubfield ka K) (f : ConstantFieldCompositum₃ ka K) : φ (c • f) = c ^ Nat.card ka • φ f := by
  obtain ⟨n, hn, hc⟩ := exists_constant_pow_card_pow_eq_self ka K c
  have hpow : (algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) c) ^ (Nat.card ka ^ n) =
      algebraMap (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K) c :=
    Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hc)
  rw [Algebra.smul_def, map_mul, hφ _ ⟨n, hn, hpow⟩, ← map_pow, ← Algebra.smul_def]

end

end G
end PadicSections

end
