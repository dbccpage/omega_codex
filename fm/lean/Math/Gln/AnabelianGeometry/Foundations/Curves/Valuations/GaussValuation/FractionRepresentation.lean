import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.MonomialSpan
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.ReductionMap
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.PrimitiveElements

noncomputable section

namespace PadicSections
namespace V

open MvPolynomial

def ScaledTableRingElements {E F : Type*} [Field E] [Field F] [Algebra E F] (O : ValuationSubring E)
    {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial O) (x : F)
    (om : Fin (m + 1) → F) (h : SatisfiesMulTable ((algebraMap E F).comp (algebraMap O E)) c x om) :
    Subalgebra E F where
  carrier := {z | ∃ (e : E) (r : MulTableRing O m c), z = algebraMap E F e * TableRingEvalHom _ c x om h r}
  mul_mem' := by
    rintro _ _ ⟨e1, r1, rfl⟩ ⟨e2, r2, rfl⟩
    exact ⟨e1 * e2, r1 * r2, by rw [map_mul, map_mul]; ring⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := by
    rintro _ _ ⟨e1, r1, rfl⟩ ⟨e2, r2, rfl⟩
    by_cases h1 : e1 = 0
    · exact ⟨e2, r2, by simp [h1]⟩
    by_cases h2 : e2 = 0
    · exact ⟨e1, r1, by simp [h2]⟩
    rcases O.mem_or_inv_mem (e1 / e2) with hu | hu
    · refine ⟨e2, (⟨e1 / e2, hu⟩ : O) • r1 + r2, ?_⟩
      have : algebraMap O E ⟨e1 / e2, hu⟩ = e1 / e2 := rfl
      rw [map_add, tableRingEvalHom_smul, RingHom.comp_apply, this, map_div₀, mul_add, ← mul_assoc,
        mul_div_cancel₀ _ ((map_ne_zero (algebraMap E F)).2 h2)]
    · rw [inv_div] at hu
      refine ⟨e1, r1 + (⟨e2 / e1, hu⟩ : O) • r2, ?_⟩
      have : algebraMap O E ⟨e2 / e1, hu⟩ = e2 / e1 := rfl
      rw [map_add, tableRingEvalHom_smul, RingHom.comp_apply, this, map_div₀, mul_add, ← mul_assoc,
        mul_div_cancel₀ _ ((map_ne_zero (algebraMap E F)).2 h1)]
  zero_mem' := ⟨0, 0, by simp⟩
  algebraMap_mem' e := ⟨e, 1, by simp⟩

theorem adjoin_le_scaledTableRingElements {E F : Type*} [Field E] [Field F] [Algebra E F] (O : ValuationSubring E)
    {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial O) (x : F)
    (om : Fin (m + 1) → F) (h : SatisfiesMulTable ((algebraMap E F).comp (algebraMap O E)) c x om) :
    Algebra.adjoin E (insert x (Set.range om)) ≤ ScaledTableRingElements O c x om h := by
  rw [Algebra.adjoin_le_iff]
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact ⟨1, Ideal.Quotient.mk _ (X none), by rw [tableRingEvalHom_X]; simp⟩
  · exact ⟨1, Ideal.Quotient.mk _ (X (some i)), by rw [tableRingEvalHom_X]; simp⟩

theorem eq_zero_or_eq_mul_tableRingEvalHom_div {E F : Type*} [Field E] [Field F] [Algebra E F] {O : ValuationSubring E}
    {m : ℕ} {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial O} {x : F}
    {om : Fin (m + 1) → F} (h : SatisfiesMulTable ((algebraMap E F).comp (algebraMap O E)) c x om)
    (hgen : IntermediateField.adjoin E (insert x (Set.range om)) = ⊤)
    (hindk : LinearIndependent (IsLocalRing.ResidueField O)
      (MulTableMonomial (IsLocalRing.ResidueField O) m fun i j k => (c i j k).map (IsLocalRing.residue O)))
    (z : F) :
    z = 0 ∨ ∃ (e : E) (r s : MulTableRing O m c), TableRingReduction (IsLocalRing.residue O) m c r ≠ 0 ∧
      TableRingReduction (IsLocalRing.residue O) m c s ≠ 0 ∧
      z = algebraMap E F e * TableRingEvalHom _ c x om h r / TableRingEvalHom _ c x om h s := by
  have hz : z ∈ IntermediateField.adjoin E (insert x (Set.range om)) := by
    rw [hgen]; exact IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  obtain ⟨e1, r1, rfl⟩ := adjoin_le_scaledTableRingElements O c x om h ha
  obtain ⟨e2, r2, rfl⟩ := adjoin_le_scaledTableRingElements O c x om h hb
  by_cases h1 : r1 = 0
  · left; simp [h1]
  by_cases h2 : r2 = 0
  · left; simp [h2]
  obtain ⟨u1, -, r1', hr1, rfl⟩ := exists_eq_smul_tableRingReduction_ne_zero hindk r1 h1
  obtain ⟨u2, -, r2', hr2, rfl⟩ := exists_eq_smul_tableRingReduction_ne_zero hindk r2 h2
  right
  refine ⟨e1 * algebraMap O E u1 / (e2 * algebraMap O E u2), r1', r2', hr1, hr2, ?_⟩
  simp only [tableRingEvalHom_smul, RingHom.comp_apply, map_mul, map_div₀]
  ring

end V
end PadicSections
