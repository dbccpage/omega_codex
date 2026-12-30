import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.TermMeasurable
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.RankOrbits

theorem int_tsum_prod {X α β : Type} [MeasurableSpace X] [Countable α] [Countable β] (ν : Measure X)
    (f : α × β → X → ℂ) (hm : ∀ p, AEStronglyMeasurable (f p) ν) (hfin : ∫⁻ x, ∑' p, ‖f p x‖ₑ ∂ν ≠ ∞) :
    ∫ x, ∑' p, f p x ∂ν = ∑' a, ∫ x, ∑' q, f (a, q) x ∂ν := by
  have hsum : ∑' p, ∫⁻ x, ‖f p x‖ₑ ∂ν ≠ ∞ := by
    rwa [← lintegral_tsum fun p => (hm p).enorm]
  rw [integral_tsum hm hsum]
  have hS : Summable fun p => ∫ x, f p x ∂ν := by
    refine Summable.of_norm_bounded (g := fun p => (∫⁻ x, ‖f p x‖ₑ ∂ν).toReal) ?_ fun p => ?_
    · exact ENNReal.summable_toReal hsum
    · calc ‖∫ x, f p x ∂ν‖ ≤ (∫⁻ x, ENNReal.ofReal ‖f p x‖ ∂ν).toReal := norm_integral_le_lintegral_norm _
        _ = _ := by simp_rw [ofReal_norm]
  rw [hS.tsum_prod' ?_]
  · refine tsum_congr fun a => ?_
    have hsa : ∑' q, ∫⁻ x, ‖f (a, q) x‖ₑ ∂ν ≠ ∞ := by
      refine ne_top_of_le_ne_top hsum ?_
      (first | simpa using! (ENNReal.tsum_comp_le_tsum_of_injective (fun q q' h => (Prod.mk.inj h).2) _) | (convert (ENNReal.tsum_comp_le_tsum_of_injective (fun q q' h => (Prod.mk.inj h).2) _) using 2 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (convert (ENNReal.tsum_comp_le_tsum_of_injective (fun q q' h => (Prod.mk.inj h).2) _) using 3 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (convert (ENNReal.tsum_comp_le_tsum_of_injective (fun q q' h => (Prod.mk.inj h).2) _) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (have hh := (ENNReal.tsum_comp_le_tsum_of_injective (fun q q' h => (Prod.mk.inj h).2) _); simp_all; done) | with_unfolding_all exact (ENNReal.tsum_comp_le_tsum_of_injective (fun q q' h => (Prod.mk.inj h).2) _))
    rw [integral_tsum (fun q => hm (a, q)) hsa]
  · exact fun a => hS.comp_injective (fun q q' h => (Prod.mk.inj h).2)

section selfDualEulerProduct_of_whittakerL1Bound
open NumberField Matrix
open scoped Classical
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k]

theorem yfull_mem {N r : ℕ} (c : YCo k N r) : yfull N r c ∈ AdelicUpperUnipotent k N := by
  have h : yfull N r c ∈ ({u : RamanujanSelberg.G k N | IsUnitriangularOverRing (u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))} : Set (RamanujanSelberg.G k N)) := isUnitriangularOverRing_sectionPoint N r c
  rw [← coe_adelicUnipotent_eq] at h
  exact h

theorem unipotentCharacter_blockDiagonal (g : GlobalChoices k) {N r : ℕ} (hN : 2 * r < N) (x₁ x₃ : AdelicUpperUnipotent k r) :
    (g.Z N).χ (dg N r (x₁ : RamanujanSelberg.G k r) x₃) = (g.Z r).χ x₁ * (g.Z r).χ x₃ := by
  have h₁ := unitriangular_coe_of_mem_UA x₁.2
  have h₃ := unitriangular_coe_of_mem_UA x₃.2
  rw [chi_sd, chi_sd, chi_sd, superdiagonalSum_blockDiagonal N r hN h₁ h₃, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem blockDiagonal_mem_adelicUnipotent {N r : ℕ} (x₁ x₃ : AdelicUpperUnipotent k r) : dg N r (x₁ : RamanujanSelberg.G k r) x₃ ∈ AdelicUpperUnipotent k N := by
  have h : dg N r (x₁ : RamanujanSelberg.G k r) x₃ ∈ ({u : RamanujanSelberg.G k N | IsUnitriangularOverRing (u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))} : Set (RamanujanSelberg.G k N)) :=
    (blockDiagonal_unitriangular_apply N r (unitriangular_coe_of_mem_UA x₁.2) (unitriangular_coe_of_mem_UA x₃.2)).1
  rw [← coe_adelicUnipotent_eq] at h
  exact h

theorem bar_mem (g : GlobalChoices k) {r : ℕ} (x : AdelicUpperUnipotent k r) : g.bar (x : RamanujanSelberg.G k r) ∈ AdelicUpperUnipotent k r := by
  have hx := unitriangular_coe_of_mem_UA x.2
  have h : g.bar (x : RamanujanSelberg.G k r) ∈ ({u : RamanujanSelberg.G k r | IsUnitriangularOverRing (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))} : Set (RamanujanSelberg.G k r)) := by
    show IsUnitriangularOverRing ((g.bar (x : RamanujanSelberg.G k r) : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))
    rw [bar_val]
    exact ⟨fun i => by rw [map_apply, hx.1, map_one], fun i j hij => by rw [map_apply, hx.2 i j hij, map_zero]⟩
  rw [← coe_adelicUnipotent_eq] at h
  exact h

end selfDualEulerProduct_of_whittakerL1Bound
end ArtinGaloisProofs.RankOrbits
