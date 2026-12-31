import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.ConjugationBasic
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
open NumberField Filter Topology Set
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A.HeckeCharacterExtension
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange RankinSelbergTheory.AsC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (trI)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (E : Emb K L)

theorem A_inj : Function.Injective E.A := fun x y e => by
  have h1 : E.R x.1 = E.R y.1 := congrArg Prod.fst e
  have h2 : E.F x.2 = E.F y.2 := congrArg Prod.snd e
  refine Prod.ext ?_ ?_
  · have := (AddMonoidHomClass.isometry_of_norm E.R E.R_norm).injective
    exact this h1
  · refine ext_ev fun v => ?_
    obtain ⟨w, hw⟩ := exists_mem_plOv (K := K) (L := L) v
    have a := E.F_ev v ⟨w, hw⟩ x.2
    have b := E.F_ev v ⟨w, hw⟩ y.2
    rw [h2, b] at a
    exact ((lcm (⟨w, hw⟩ : placesOver₃ L v)).injective a).symm
theorem ideleInclusion_injective : Function.Injective (iA E) := fun x y e =>
  LocalHarmonicAnalysis.FlathNumberField.injective_vI (A_inj E (by rw [← vI_iA_eq, ← vI_iA_eq, e]))
theorem exists_eq_ratI_of_iA_eq_ratI {x : IdeleGroup₃ K} {y : Lˣ} (e : iA E x = principalIdele₂ L y) : ∃ a : Kˣ, x = principalIdele₂ K a := by
  have e1 : E.A (ideleToAdele x) = φK L y := by rw [← vI_iA_eq, e, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]
  have e2 : (φK L (y : L)).1 = E.R (ideleToAdele x).1 := (congrArg Prod.fst e1).symm
  have m : (y : L) ∈ range (algebraMap K L) := E.nd y fun z => by
    rw [map_mul, Prod.fst_mul, e2, mul_assoc, ← map_mul]
    exact E.trR _
  obtain ⟨a, ha⟩ := m
  have a0 : a ≠ 0 := fun h => y.ne_zero (by rw [← ha, h, map_zero])
  refine ⟨Units.mk0 a a0, ideleInclusion_injective E ?_⟩
  rw [e, ideleBaseChange_rational]
  congr 1
  exact Units.ext ha.symm
theorem isClosed_range_principalIdele : IsClosed ((principalIdele₂ L).range : Set (IdeleGroup₃ L)) := by
  have hc : IsClosed (I1 L : Set (IdeleGroup₃ L)) := isClosed_eq continuous_ideleNorm₃ continuous_const
  have := hc.isClosedEmbedding_subtypeVal.isClosedMap _ (Λ1closed (K := L))
  convert this using 1
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨_, ideleNorm_principal_eq_one a⟩, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨a, e⟩, rfl⟩
    exact ⟨a, e⟩
end CyclicBaseChange.A.HeckeCharacterExtension
