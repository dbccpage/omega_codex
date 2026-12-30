import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem isIntegral_or_exists_valuationSubring_not_mem {L : Type} [Field L] (R : Subring L) (I : Ideal R) (hI : I ≠ ⊤)
    (hloc : ∀ r : R, r ∉ I → IsUnit r) (b : L) (hb : b ≠ 0) :
    IsIntegral R b ∨ ∃ V : ValuationSubring L, R ≤ V.toSubring ∧ R.subtype '' I ⊆ V.nonunits ∧
      b ∉ V := by
  classical
  letI : Invertible b⁻¹ := invertibleOfNonzero (inv_ne_zero hb)
  by_cases htop : I.map (algebraMap R (Algebra.adjoin R {b⁻¹})) ⊔
      Ideal.span {⟨b⁻¹, Algebra.subset_adjoin rfl⟩} = ⊤
  · left
    obtain ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top b⁻¹ I hI htop
    have H : IsUnit p.leadingCoeff := hloc _ (fun h => hI (by
      have h2 := I.sub_mem h hp
      rw [sub_sub_cancel] at h2
      exact (Ideal.eq_top_iff_one I).2 h2))
    refine ⟨Polynomial.C H.unit⁻¹.1 * p, by simp [Polynomial.Monic], ?_⟩
    simp only [invOf_eq_inv, inv_inv] at hpx
    rw [Polynomial.eval₂_mul]
    exact mul_eq_zero_of_right _ hpx
  · right
    obtain ⟨V, hV1, hV2⟩ :=
      Ideal.image_subset_nonunits_valuationSubring (A := (Algebra.adjoin R {b⁻¹}).toSubring) _ htop
    refine ⟨V, fun r hr => hV1 ((Algebra.adjoin R {b⁻¹}).algebraMap_mem ⟨r, hr⟩), ?_, ?_⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact hV2 ⟨algebraMap R (Algebra.adjoin R {b⁻¹}) r, Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hr), rfl⟩
    · intro hbV
      have hn := hV2 ⟨⟨b⁻¹, Algebra.subset_adjoin rfl⟩, Ideal.mem_sup_right (Ideal.subset_span rfl), rfl⟩
      exact ((V.inv_mem_nonunits_iff).1 hn).resolve_left hb hbV
