import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem goodRed_red_add₃ (G : V.GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a + b) = G.red a + G.red b := by
  rw [V.Defs_red_mem G ha, V.Defs_red_mem G hb, V.Defs_red_mem G (G.A.add_mem _ _ ha hb), ← map_add]
  rfl

theorem goodRed_red_mul₆ (G : V.GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a * b) = G.red a * G.red b := by
  rw [V.Defs_red_mem G ha, V.Defs_red_mem G hb, V.Defs_red_mem G (G.A.mul_mem _ _ ha hb), ← map_mul]
  rfl

theorem goodRed_red_one₃ (G : V.GoodRed E O F Fb) : G.red 1 = 1 := by
  rw [V.Defs_red_mem G G.A.one_mem, ← map_one G.res]; rfl

theorem goodRed_red_zero₂ (G : V.GoodRed E O F Fb) : G.red 0 = 0 := by
  rw [V.Defs_red_mem G G.A.zero_mem, ← map_zero G.res]; rfl

theorem goodRed_inv_mem_of_red_ne_zero (G : V.GoodRed E O F Fb) {g : F} (hg : g ∈ G.A) (h0 : G.red g ≠ 0) :
    g⁻¹ ∈ G.A := by
  have hv : G.A.valuation g = 1 := by
    refine le_antisymm ((G.A.valuation_le_one_iff _).2 hg) ?_
    by_contra hlt
    push Not at hlt
    apply h0
    rw [V.Defs_red_mem G hg]
    exact (G.res_eq_zero ⟨g, hg⟩).2 hlt
  rw [← G.A.valuation_le_one_iff, map_inv₀, hv, inv_one]

theorem goodRed_red_inv (G : V.GoodRed E O F Fb) {g : F} (hg : g ∈ G.A) (h0 : G.red g ≠ 0) :
    G.red g⁻¹ = (G.red g)⁻¹ := by
  have hg0 : g ≠ 0 := by rintro rfl; exact h0 (goodRed_red_zero₂ G)
  have hi := goodRed_inv_mem_of_red_ne_zero G hg h0
  have h1 : G.red g * G.red g⁻¹ = 1 := by
    rw [← goodRed_red_mul₆ G hg hi, mul_inv_cancel₀ hg0, goodRed_red_one₃]
  exact eq_inv_of_mul_eq_one_right h1

theorem goodRed_exists_mem_red_eq_of_adjoin_eq_top (G : V.GoodRed E O F Fb) (T : Subfield F)
    (hk : ∀ a : IsLocalRing.ResidueField O, ∃ (c : E) (hc : c ∈ O),
      algebraMap E F c ∈ T ∧ IsLocalRing.residue O ⟨c, hc⟩ = a)
    (S : Set F) (hSA : S ⊆ G.A) (hST : S ⊆ T)
    (hgen : IntermediateField.adjoin (IsLocalRing.ResidueField O) (G.red '' S) = ⊤) :
    ∀ x : Fb, ∃ g : F, g ∈ G.A ∧ g ∈ T ∧ G.red g = x := by
  let R : IntermediateField (IsLocalRing.ResidueField O) Fb :=
    { carrier := {x | ∃ g : F, g ∈ G.A ∧ g ∈ T ∧ G.red g = x}
      mul_mem' := by
        rintro _ _ ⟨a, ha, haT, rfl⟩ ⟨b, hb, hbT, rfl⟩
        exact ⟨a * b, G.A.mul_mem _ _ ha hb, T.mul_mem haT hbT, goodRed_red_mul₆ G ha hb⟩
      one_mem' := ⟨1, G.A.one_mem, T.one_mem, goodRed_red_one₃ G⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, haT, rfl⟩ ⟨b, hb, hbT, rfl⟩
        exact ⟨a + b, G.A.add_mem _ _ ha hb, T.add_mem haT hbT, goodRed_red_add₃ G ha hb⟩
      zero_mem' := ⟨0, G.A.zero_mem, T.zero_mem, goodRed_red_zero₂ G⟩
      algebraMap_mem' := by
        intro a
        obtain ⟨c, hc, hcT, rfl⟩ := hk a
        refine ⟨algebraMap E F c, (G.int_iff c).2 hc, hcT, ?_⟩
        rw [V.Defs_red_mem G ((G.int_iff c).2 hc), G.res_const c hc]
      inv_mem' := by
        rintro _ ⟨g, hg, hgT, rfl⟩
        by_cases h0 : G.red g = 0
        · exact ⟨0, G.A.zero_mem, T.zero_mem, by rw [h0, inv_zero, goodRed_red_zero₂]⟩
        · exact ⟨g⁻¹, goodRed_inv_mem_of_red_ne_zero G hg h0, T.inv_mem hgT, goodRed_red_inv G hg h0⟩ }
  have hle : IntermediateField.adjoin (IsLocalRing.ResidueField O) (G.red '' S) ≤ R := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, hSA hf, hST hf, rfl⟩
  intro x
  rw [hgen] at hle
  exact hle (IntermediateField.mem_top (x := x))

end K
end PadicSections
