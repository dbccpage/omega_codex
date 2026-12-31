import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.Defs

noncomputable section

namespace PadicSections
namespace G

open Module IntermediateField

theorem exists_kummer_subfield_holds : PrimePowerExtensionHasKummerSubfield := by
  intro E F F' _ _ _ _ _ _ _ _ _ l a hE hl hlE hdeg
  have : Fact l.Prime := ⟨hl⟩
  have hcard : Nat.card (F' ≃ₐ[F] F') = l ^ (a + 1) := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := F' ≃ₐ[F] F') l (n := a)
    (by rw [hcard]; exact pow_dvd_pow l (Nat.le_succ a))
  have hidx : H.index = l := by
    have h1 := H.card_mul_index
    rw [hH, hcard, pow_succ] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos a) h1
  have : H.Normal := Subgroup.normal_of_index_eq_minFac_card (by
    rw [hidx, hcard, hl.pow_minFac (Nat.succ_ne_zero a)])
  refine ⟨fixedField H, inferInstance, ?_, ?_⟩
  · have h1 := Module.finrank_mul_finrank F (fixedField H) F'
    rw [finrank_fixedField_eq_card, hH, hdeg, pow_succ] at h1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hl.pos a) (h1.trans (mul_comm _ _))
  · set K := fixedField H
    have hK : finrank F K = l := by
      have h1 := Module.finrank_mul_finrank F K F'
      rw [finrank_fixedField_eq_card, hH, hdeg, pow_succ] at h1
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hl.pos a) (h1.trans (mul_comm _ _))
    have : NeZero (l : E) := ⟨hlE⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E l
    have hζF : IsPrimitiveRoot (algebraMap E F ζ) l :=
      hζ.map_of_injective (algebraMap E F).injective
    have hprim : (primitiveRoots (finrank F K) F).Nonempty :=
      ⟨algebraMap E F ζ, by rw [hK]; exact (mem_primitiveRoots hl.pos).mpr hζF⟩
    have hcyc : IsCyclic (K ≃ₐ[F] K) := by
      apply isCyclic_of_prime_card (p := l)
      rw [IsGalois.card_aut_eq_finrank, hK]
    obtain ⟨α, ⟨f, hf⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic F K hprim
    exact ⟨α, f, by rw [hf, hK], hα⟩

end G
end PadicSections
