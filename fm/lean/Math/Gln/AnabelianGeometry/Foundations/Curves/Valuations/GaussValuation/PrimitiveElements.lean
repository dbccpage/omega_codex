import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.MonomialSpan
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.ReductionMap

noncomputable section

namespace PadicSections
namespace V

open MvPolynomial

theorem tableRingEvalHom_sum {E F : Type*} [Field E] [Field F] [Algebra E F] {O : ValuationSubring E}
    {m : ℕ} {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial O} {x : F}
    {om : Fin (m + 1) → F} (h : SatisfiesMulTable ((algebraMap E F).comp (algebraMap O E)) c x om)
    (s : Finset (ℕ × Fin (m + 1))) (g : ℕ × Fin (m + 1) → O) :
    TableRingEvalHom _ c x om h (∑ b ∈ s, g b • MulTableMonomial O m c b) =
      ∑ b ∈ s, (algebraMap O E (g b)) • (x ^ b.1 * om b.2) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tableRingEvalHom_smul, tableRingEvalHom_mono, Algebra.smul_def, RingHom.comp_apply]

theorem tableRingReduction_sum {E : Type*} [Field E] {O : ValuationSubring E}
    {m : ℕ} {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial O}
    (s : Finset (ℕ × Fin (m + 1))) (g : ℕ × Fin (m + 1) → O) :
    TableRingReduction (IsLocalRing.residue O) m c (∑ b ∈ s, g b • MulTableMonomial O m c b) =
      ∑ b ∈ s, IsLocalRing.residue O (g b) • MulTableMonomial _ m _ b := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tableRingReduction_smul, tableRingReduction_mono]

theorem tableRingEvalHom_inj {E F : Type*} [Field E] [Field F] [Algebra E F] {O : ValuationSubring E}
    {m : ℕ} {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial O} {x : F}
    {om : Fin (m + 1) → F} (h : SatisfiesMulTable ((algebraMap E F).comp (algebraMap O E)) c x om)
    (hind : LinearIndependent E (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2)) :
    Function.Injective (TableRingEvalHom _ c x om h) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨p, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (mem_span_mulTableMonomial O m c q)
  rw [Finsupp.sum, tableRingEvalHom_sum] at hq
  have h0 := linearIndependent_iff'.1 hind p.support _ hq
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  have : p b = 0 := Subtype.ext (h0 b hb)
  rw [this, zero_smul]

theorem tableRingReduction_unit {E : Type*} [Field E] {O : ValuationSubring E}
    {m : ℕ} {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial O}
    (hindk : LinearIndependent (IsLocalRing.ResidueField O)
      (MulTableMonomial (IsLocalRing.ResidueField O) m fun i j k => (c i j k).map (IsLocalRing.residue O)))
    (s : Finset (ℕ × Fin (m + 1))) (g : ℕ × Fin (m + 1) → O) (a : ℕ × Fin (m + 1)) (ha : a ∈ s)
    (hu : IsUnit (g a)) :
    TableRingReduction (IsLocalRing.residue O) m c (∑ b ∈ s, g b • MulTableMonomial O m c b) ≠ 0 := by
  rw [tableRingReduction_sum]
  intro h0
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu (linearIndependent_iff'.1 hindk s _ h0 a ha)

theorem exists_eq_smul_tableRingReduction_ne_zero {E : Type*} [Field E] {O : ValuationSubring E}
    {m : ℕ} {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial O}
    (hindk : LinearIndependent (IsLocalRing.ResidueField O)
      (MulTableMonomial (IsLocalRing.ResidueField O) m fun i j k => (c i j k).map (IsLocalRing.residue O)))
    (q : MulTableRing O m c) (hq : q ≠ 0) :
    ∃ u : O, u ≠ 0 ∧ ∃ r, TableRingReduction (IsLocalRing.residue O) m c r ≠ 0 ∧ q = u • r := by
  classical
  obtain ⟨p, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (mem_span_mulTableMonomial O m c q)
  have hne : p.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    exact hq (by simp)
  obtain ⟨a0, ha0, hmax⟩ := Finset.exists_max_image p.support (fun b => O.valuation (p b : E)) hne
  have hpa0 : (p a0 : E) ≠ 0 := fun h0 => (Finsupp.mem_support_iff.1 ha0) (Subtype.ext h0)
  have hmem : ∀ b ∈ p.support, (p b : E) / (p a0 : E) ∈ O := by
    intro b hb
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hmax b hb) zero_le'
  let g : ℕ × Fin (m + 1) → O := fun b => if hb : b ∈ p.support then ⟨_, hmem b hb⟩ else 0
  have hg : ∀ b ∈ p.support, p b = p a0 * g b := by
    intro b hb
    apply Subtype.ext
    simp only [g, dif_pos hb, MulMemClass.coe_mul]
    field_simp
  have hga0 : g a0 = 1 := by
    apply Subtype.ext
    simp only [g, dif_pos ha0, OneMemClass.coe_one]
    exact div_self hpa0
  refine ⟨p a0, Finsupp.mem_support_iff.1 ha0, ∑ b ∈ p.support, g b • MulTableMonomial O m c b,
    tableRingReduction_unit hindk _ g a0 ha0 (by rw [hga0]; exact isUnit_one), ?_⟩
  rw [Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [smul_smul, ← hg b hb]

end V
end PadicSections
