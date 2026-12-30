import Gln.ArtinConjecture.GaloisFields.Families.FactorPermutation.LatticeStability
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperators
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.permUniqEx_holds : ArtinGalois.Fam.PermUniqEx := by
  unfold ArtinGalois.Fam.PermUniqEx
  intro B D c W0 γ hγ
  refine ⟨⟨(ArtinGaloisProofs.LatticePermutationAction.PP W0 γ hγ).toLinearMap, ArtinGaloisProofs.LatticePermutationAction.isPermV_factorPermutationEquiv W0 γ hγ, ArtinGaloisProofs.LatticePermutationAction.PP_mem_descendedBasicLattice c W0 γ hγ⟩,
    fun P P' hP hP' => ?_⟩
  rw [ArtinGaloisProofs.LatticePermutationAction.perm_uniq W0 γ hγ P hP, ArtinGaloisProofs.LatticePermutationAction.perm_uniq W0 γ hγ P' hP']
