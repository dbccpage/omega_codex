import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.EllipticCurves.SupersingularFrobenius.Iterate
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.SpecializationFunctorial
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.ValueAtPlace
noncomputable section
open Classical
namespace PadicSections.G.LtL_T2_C
open PadicSections.B PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine

theorem pt_infinite {K : Type} [Field K] [IsAlgClosed K] {b : K} (hb : IsLegendreParameter b) : Infinite (Pt b) := by
  have hy : ∀ x : K, ∃ y : K, y ^ 2 = x * (x - 1) * (x - b) := fun x =>
    IsAlgClosed.exists_pow_nat_eq _ two_pos
  let f : K → Pt b := fun x => Point.some x (hy x).choose (PadicSections.G.LegendreReduction.legendre_nonsingular_of_equation₄ hb (hy x).choose_spec)
  have hf : Function.Injective f := by
    intro x x' h
    simp only [f, Point.some.injEq] at h
    exact h.1
  exact Infinite.of_injective f hf

section S
variable {l : ℕ} {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L]

theorem algebraMap_constant_extension_comm (hXt : IsConstantFieldExtension₄ l κ F K L) (c : κ) :
    algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c) := hXt.2.2.2.2.2.2.2.2 c

theorem U0_ex (hXt : IsConstantFieldExtension₄ l κ F K L) {a : κ} (ha : IsLegendreParameter a) {u0 : PtL a F} {x y : F} (hu : HasAffineCoordinates₂ u0 x y) :
    ∃ U : PtL (algebraMap κ K a) L, HasAffineCoordinates₂ U (algebraMap F L x) (algebraMap F L y) := by
  obtain ⟨h, -⟩ := hu
  have q := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp h).1
  have q' : algebraMap F L y ^ 2 = algebraMap F L x * (algebraMap F L x - 1) *
      (algebraMap F L x - algebraMap K L (algebraMap κ K a)) := by
    have := congrArg (algebraMap F L) q
    rw [← algebraMap_constant_extension_comm hXt a]
    simpa only [map_pow, map_mul, map_sub, map_one] using this
  have ha' : IsLegendreParameter (algebraMap K L (algebraMap κ K a)) :=
    PadicSections.G.LegendreSpecialization.legendreParameter_map₂ _ (PadicSections.G.LegendreSpecialization.legendreParameter_map₂ _ ha)
  exact ⟨_, PadicSections.G.LegendreReduction.legendre_nonsingular_of_equation₄ ha' q', rfl⟩

theorem gen_top (hXt : IsConstantFieldExtension₄ l κ F K L) {x y : F} (hxy : IntermediateField.adjoin κ {x, y} = ⊤) :
    IntermediateField.adjoin K {algebraMap F L x, algebraMap F L y} = ⊤ := by
  set E := IntermediateField.adjoin K {algebraMap F L x, algebraMap F L y} with hE
  let T : IntermediateField κ F := (E.toSubfield.comap (algebraMap F L)).toIntermediateField (by
        intro c
        show algebraMap F L (algebraMap κ F c) ∈ E
        rw [algebraMap_constant_extension_comm hXt c]; exact E.algebraMap_mem _)
  have hmT : ∀ z, z ∈ T ↔ algebraMap F L z ∈ E := fun z => Iff.rfl
  have hT : IntermediateField.adjoin κ {x, y} ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact (hmT _).2 (IntermediateField.subset_adjoin _ _ (by simp))
    · exact (hmT _).2 (IntermediateField.subset_adjoin _ _ (by simp))
  rw [hxy] at hT
  have hr : Set.range (algebraMap F L) ⊆ E := by
    rintro _ ⟨z, rfl⟩
    exact (hmT z).1 (hT (IntermediateField.mem_top (x := z)))
  have := hXt.2.2.2.2.2.2.2.1.1
  rw [eq_top_iff, ← this, IntermediateField.adjoin_le_iff]
  exact hr

end S
end PadicSections.G.LtL_T2_C
