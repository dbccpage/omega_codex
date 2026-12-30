import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.UnipotentApproximation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NumberField.AdelicBox
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound

theorem add_approx (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] : ∃ B0 : ℝ, ∀ x : RamanujanSelberg.Ad k, ∃ q : k,
    (∀ w : InfinitePlace k, ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
      ((x - algebraMap k (RamanujanSelberg.Ad k) q).1 w)‖ ≤ B0) ∧
    ∀ v : RamanujanSelberg.Pl k, Valued.v ((x - algebraMap k (RamanujanSelberg.Ad k) q).2 v) ≤ 1 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (ZSpan.fundamentalDomain_isBounded (mixedEmbedding.latticeBasis k))
  refine ⟨C, fun x => ?_⟩
  obtain ⟨q0, hq0, -⟩ := NumberField.AdelicBox.existsUnique_algebraMap_add_mem_adelicBox k x
  have hx : x - algebraMap k (RamanujanSelberg.Ad k) (-q0) = algebraMap k _ q0 + x := by
    rw [map_neg, sub_neg_eq_add, add_comm]
  refine ⟨-q0, fun w => ?_, fun v => ?_⟩
  · rw [hx]
    have hw : InfinitePlace.IsComplex w := IsTotallyComplex.isComplex w
    have h2 := hC _ hq0.1
    calc ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
          ((algebraMap k (RamanujanSelberg.Ad k) q0 + x).1 w)‖
        = ‖(InfiniteAdeleRing.ringEquiv_mixedSpace k ((algebraMap k (RamanujanSelberg.Ad k) q0 + x).1)).2 ⟨w, hw⟩‖ := rfl
      _ ≤ ‖(InfiniteAdeleRing.ringEquiv_mixedSpace k ((algebraMap k (RamanujanSelberg.Ad k) q0 + x).1)).2‖ := norm_le_pi_norm _ _
      _ ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace k ((algebraMap k (RamanujanSelberg.Ad k) q0 + x).1)‖ := norm_snd_le _
      _ ≤ C := h2
  · rw [hx]; exact hq0.2 v
end ArtinGaloisProofs.SliceL2Bound
