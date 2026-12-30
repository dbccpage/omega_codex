import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionGenusBound.Defs

noncomputable section

namespace PadicSections
namespace G

open B Classical

private theorem grdOne2D2Rel_val {K F : Type} [Field K] [Field F] [Algebra K F] (x : HPlace K F)
    (a a' : K) (f : F) (h1 : x.1.valuation (f - algebraMap K F a) < 1)
    (h2 : x.1.valuation (f - algebraMap K F a') < 1) : a = a' := by
  by_contra hne
  have hne' : a - a' ≠ 0 := sub_ne_zero.2 hne
  have hd : algebraMap K F (a - a') = (f - algebraMap K F a') - (f - algebraMap K F a) := by
    rw [map_sub]; ring
  have hlt : x.1.valuation (algebraMap K F (a - a')) < 1 := by
    rw [hd]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h1)
  have hu : IsUnit (⟨_, x.2.1 (a - a')⟩ : x.1) :=
    IsUnit.of_mul_eq_one ⟨_, x.2.1 (a - a')⁻¹⟩
      (Subtype.ext (by simp only [MulMemClass.mk_mul_mk, OneMemClass.coe_one, ← map_mul,
        mul_inv_cancel₀ hne', map_one]))
  have h1' := (x.1.valuation_eq_one_iff _).1 hu
  exact (ne_of_lt hlt) h1'

theorem grdOne2D2Rel_holds : ClassRelationTransitive := by
  intro k₁ L _ _ _ O z ι Wv Fb _ _ res P Q R h1 h2
  have key : ∀ (i : ι) (x : HPlace (IsLocalRing.ResidueField O) (Fb i)) (b : L) (c c' : O),
      GrdAt O Wv Fb res i x b c → GrdAt O Wv Fb res i x b c' →
      IsLocalRing.residue O c = IsLocalRing.residue O c' := by
    rintro i x b c c' ⟨h, hc⟩ ⟨h', hc'⟩
    exact grdOne2D2Rel_val x _ _ _ hc hc'
  have tr : ∀ (i : ι) (x : HPlace (IsLocalRing.ResidueField O) (Fb i)) (b : L) (c c' : O),
      IsLocalRing.residue O c = IsLocalRing.residue O c' → GrdAt O Wv Fb res i x b c' →
      GrdAt O Wv Fb res i x b c := by
    rintro i x b c c' he ⟨h, hc⟩
    exact ⟨h, by rw [he]; exact hc⟩
  rcases h1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases h2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
  · refine Or.inl ⟨a1, b2, fun b hb => ?_⟩
    obtain ⟨c, hc1, hc2⟩ := a3 b hb
    obtain ⟨c', hc1', hc2'⟩ := b3 b hb
    exact ⟨c, hc1, tr _ _ _ _ _ (key _ _ _ _ _ hc2 hc1') hc2'⟩
  · exact absurd a2 b1
  · exact absurd b1 a2
  · refine Or.inr ⟨a1, b2, fun b hb => ?_⟩
    obtain ⟨c, hc1, hc2⟩ := a3 b hb
    obtain ⟨c', hc1', hc2'⟩ := b3 b hb
    exact ⟨c, hc1, tr _ _ _ _ _ (key _ _ _ _ _ hc2 hc1') hc2'⟩

end G
end PadicSections
