import Gln.ArtinConjecture.AllFieldsProofs.Operators.HidaResolution.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Operators.CompactSubgroupConjugation.Global
import Gln.ArtinConjecture.AllFieldsProofs.Operators.CompactSubgroupConjugation.CompactInduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockConjugationInduction
open CategoryTheory ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh

variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] (X : Side p K)
  {δ : Fin N → (Af K)ˣ →* Rˣ} {B : Blk N M K} {J : Subgroup (GA K M)}

theorem conj_reduce (le : B.V ⊆ wild p K) (co : IsCompactOpenSubgroupAt B.V J) : ∃ J' : Subgroup (GA K M), J' ≤ cong 1 K M ∧ IsCompactOpenSubgroupAt B.V J' ∧
    ∀ W : Rep.{0} R J, IsSmoothRep W → Module.Finite R W → ∃ W' : Rep.{0} R J', IsSmoothRep W' ∧ Module.Finite R W' ∧
      Nonempty ((compactInductionFunctor R B.V J).obj W ≅ (compactInductionFunctor R B.V J').obj W') := by
  obtain ⟨c, hc, hJ⟩ := ArtinAllFieldsProofs.CompactConjugateIntegral.exists_conj_int ((finite_wild p K).subset le) co.compact co.at_
  refine ⟨ArtinAllFieldsProofs.CompactConjugateIntegral.cj J c, ?_, ?_, fun W sm fin => ?_⟩
  · intro g hg
    have h := hJ _ (ArtinAllFieldsProofs.CompactConjugateIntegral.mem_conjugateSubgroup_iff₆.1 hg)
    simpa [mul_assoc] using h
  · refine ⟨?_, ?_, ?_⟩
    · have e : (ArtinAllFieldsProofs.CompactConjugateIntegral.cj J c : Set (GA K M)) = (fun g => c⁻¹ * g * c) '' (J : Set (GA K M)) := by
        ext g
        simp only [SetLike.mem_coe, ArtinAllFieldsProofs.CompactConjugateIntegral.mem_conjugateSubgroup_iff₆, Set.mem_image]
        constructor
        · intro h; exact ⟨_, h, by group⟩
        · rintro ⟨j, hj, rfl⟩; simpa [mul_assoc] using hj
      rw [e]
      exact co.compact.image ((continuous_const.mul continuous_id).mul continuous_const)
    · have e : (part B.V ⁻¹' (ArtinAllFieldsProofs.CompactConjugateIntegral.cj J c : Set (GA K M))) =
          (fun g => c * g * c⁻¹) ⁻¹' (part B.V ⁻¹' (J : Set (GA K M))) := by
        ext g
        simp only [Set.mem_preimage, SetLike.mem_coe, ArtinAllFieldsProofs.CompactConjugateIntegral.mem_conjugateSubgroup_iff₆, map_mul, map_inv, hc]
      rw [e]
      exact co.isOpen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    · intro g hg
      have h2 := co.at_ _ (ArtinAllFieldsProofs.CompactConjugateIntegral.mem_conjugateSubgroup_iff₆.1 hg)
      rw [map_mul, map_mul, map_inv, hc] at h2
      simpa using h2
  · refine ⟨Rep.of (W.ρ.comp (ArtinAllFieldsProofs.CompactConjugateIntegral.ej J c)), ?_, fin, ArtinAllFieldsProofs.CompactConjugateIntegral.compactInduction_iso_conj B.V J c hc W⟩
    intro w
    have hcont : Continuous (ArtinAllFieldsProofs.CompactConjugateIntegral.ej J c) :=
      continuous_induced_rng.2 ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    have t := hcont.tendsto 1
    rw [map_one] at t
    exact t.eventually (sm w)

end ArtinAllFieldsProofs.BlockConjugationInduction
