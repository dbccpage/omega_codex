import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.TorusScaling
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.ApproximateIdentity
section
open Matrix MeasureTheory Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections
namespace GindikinKarpelevichCone
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem unipotentChart_eq_unitriangular_coord (Y : NP n → 𝕜) : uN Y = uG Y := by
  have M : (of fun a c => if h : a < c then Y ⟨(a, c), h⟩ else if a = c then 1 else 0 : Matrix (Fin n) (Fin n) 𝕜) = (uG Y).val := by
    ext a c
    rw [unitriangularOf_val, Matrix.add_apply, Matrix.one_apply]
    simp only [of_apply, sU]
    by_cases h : a < c
    · simp [h, h.ne]
    · simp [h]
  unfold uN
  rw [M]
  refine Units.ext ?_
  exact Classical.epsilon_spec (p := fun g : GL (Fin n) 𝕜 => g.val = (uG Y).val) ⟨uG Y, rfl⟩
end GindikinKarpelevichCone
theorem gk0 : GindikinKarpelevichOpenCone₂ := fun 𝕜 _ n ν h => by
  have := UnitaryWhittaker.AJac0.int_loc (volume : Measure 𝕜) h
  simp only [GindikinKarpelevichCone.unipotentChart_eq_unitriangular_coord]
  exact this
end ArchimedeanWhittakerTheory.GodementSections
end
end
section
namespace ArchimedeanWhittakerTheory.GodementSections
theorem gindikinKarpelevichOpenCone_and_existsCharacterFamilies : GindikinKarpelevichOpenCone₂ ∧ ExistsCharacterFamilies := ⟨gk0, exC⟩
end ArchimedeanWhittakerTheory.GodementSections
end
