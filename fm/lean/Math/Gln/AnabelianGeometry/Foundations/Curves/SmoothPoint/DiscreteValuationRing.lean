import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.DiscreteValuationPlace
open IsLocalRing

theorem isDiscreteValuationRing_localization_of_span {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] (P : Ideal A) [P.IsPrime]
    (π σ G1 G2 : A) (hP : P = Ideal.span {π, σ}) (hrel : π * G1 + σ * G2 = 0) (hG2 : G2 ∉ P)
    (hπ : π ≠ 0) :
    ValuationRing (Localization.AtPrime P) ∧
      maximalIdeal (Localization.AtPrime P) = Ideal.span {algebraMap A (Localization.AtPrime P) π} := by
  set R := Localization.AtPrime P
  have hπP : π ∈ P := by rw [hP]; exact Ideal.subset_span (by simp)
  have hσP : σ ∈ P := by rw [hP]; exact Ideal.subset_span (by simp)
  have hmax : maximalIdeal R = Ideal.span {algebraMap A R π} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨⟨b, c⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
      have hb : b ∈ P := (IsLocalization.AtPrime.mk'_mem_maximal_iff R P b c).1 hx
      rw [hP, Ideal.mem_span_pair] at hb
      obtain ⟨a1, a2, hb⟩ := hb
      obtain ⟨u, hu⟩ := IsLocalization.map_units R (⟨G2, hG2⟩ : P.primeCompl)
      have hrel' : algebraMap A R π * algebraMap A R G1 + algebraMap A R σ * (u : R) = 0 := by
        rw [hu, ← map_mul, ← map_mul, ← map_add, hrel, map_zero]
      have hσ : algebraMap A R σ = algebraMap A R π * (-(algebraMap A R G1 * ↑u⁻¹)) := by
        have : algebraMap A R σ = algebraMap A R σ * (u : R) * ↑u⁻¹ := by
          rw [mul_assoc, Units.mul_inv, mul_one]
        rw [this]
        linear_combination (↑u⁻¹ : R) * hrel'
      have hbx : algebraMap A R b ∈ Ideal.span {algebraMap A R π} := by
        rw [← hb, map_add, map_mul, map_mul, hσ]
        refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) ?_
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
      show IsLocalization.mk' R b c ∈ _
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ hbx
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R P π).2 hπP
  have hnf : ¬ IsField R := by
    intro hf
    have h0 : algebraMap A R π ≠ 0 := by
      intro h
      exact hπ (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors (by rw [h, map_zero]))
    have hmem : algebraMap A R π ∈ maximalIdeal R := hmax ▸ Ideal.subset_span rfl
    obtain ⟨i, hi⟩ := hf.mul_inv_cancel h0
    exact (mem_maximalIdeal _).1 hmem (isUnit_iff_exists_inv.2 ⟨_, hi⟩)
  have hpr : (maximalIdeal R).IsPrincipal := ⟨⟨_, hmax⟩⟩
  exact ⟨((IsDiscreteValuationRing.TFAE R hnf).out 5 2).1 hpr, hmax⟩

end PadicSections.G.ArtinSchreierPicard.DiscreteValuationPlace
