import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilDeligneConductors.LevelZeroCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.InertialFiniteness
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.inertFin
open LocalCorrespondence LocalCorrespondence.LF

theorem main (hLLC : LocalCorrespondence.LLC) (hCs : WeilDeligneDictionary.Conductors) (hFC : ArtinGalois.WeilRepBoundedConductorFiniteness.FinCond) : ArtinGalois.InertialFinitenessGaloisExt.InertFin := by
  intro a ε r hL x n c
  have hW : ArtinGalois.EL.WDa := ArtinGalois.EL.weilRepFirstReduction_holds hLLC
  have hC : WeilDeligneDictionary.Conductor ε := (hCs.2.2 a ε r hL).1
  obtain ⟨D, hDu⟩ := ArtinGaloisProofs.UnramifiedAdditiveCharacter₂.exists_unr hLLC.2.1 x
  have hD := levelZero_of_unramified hDu
  obtain ⟨K, dK, R, -, hR⟩ := hFC a ε r hL x D n (c + 2 * n * (0 : ℤ).natAbs)
  choose Lf hLf hLR using fun j => exists_field (R j)
  haveI : ∀ j, FiniteDimensional x.K (Lf j) := hLf
  refine ⟨⨆ j, Lf j, IntermediateField.finiteDimensional_iSup_of_finite, fun σ hσ w hw hfix => ?_⟩
  obtain ⟨k, d, U, hU, hs⟩ := (hW x).2.1 n (r x n σ)
  have hV : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D (r x n σ) c := condLe_of_conductor_exponent_le hC hD (r x n σ) hσ
  refine rho_one_of_tr hW (r x n σ) d U hs fun i => ?_
  obtain ⟨hUi, hdi⟩ := ArtinGaloisProofs.e_st.cond_parts hL hC D (isGreatest_zero_of_levelZero hD) (r x n σ) hV d U (fun i => (hU i).2) hs i
  obtain ⟨j, hj⟩ := hR (d i) (U i) hdi (hU i).1 hUi
  exact unramifiedTwist_eq_one hj hw (hLR j w hw fun z hz => hfix z (le_iSup Lf j hz))

end ArtinGaloisProofs.inertFin

theorem ArtinGalois.InertialTypesFiniteConductor.inertFinC_holds : ArtinGalois.InertialTypesFiniteConductor.InertFinC := by
  unfold ArtinGalois.InertialTypesFiniteConductor.InertFinC
  exact ArtinGaloisProofs.inertFin.main
