import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.FrobeniusFixingField
import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.TowerRefinement
set_option autoImplicit false
open Filter
noncomputable section
namespace ArtinGalois.Fam.F10_three
open ArtinGalois.Fam

theorem pFrobUp_holds : ArtinGalois.Fam.F10_three.PFrobUp := by
  unfold ArtinGalois.Fam.F10_three.PFrobUp
  intro K K1 _ _ h w P f hP hf hm
  exact ArtinGaloisProofs.PrimeDegreeCyclicChain.frobUp_aux K K1 h w P f hP hf hm

theorem pChain_holds : ArtinGalois.Fam.F10_three.PChain := by
  unfold ArtinGalois.Fam.F10_three.PChain
  intro B D A m L e h
  classical
  have key : ∀ n, (L 0 n = D.K ∧ (∀ i < m, ArtinGalois.Data.CycExt (e i) (L i n) (L (i + 1) n)) ∧ ¬ A.TildeCompositumField ≤ L m n) →
      ∃ M : ℕ → DworkFamily.St.Fld, M 0 = D.K ∧ M (ArtinGaloisProofs.PrimeDegreeCyclicChain.deg e m).length = L m n ∧
        ∀ j < (ArtinGaloisProofs.PrimeDegreeCyclicChain.deg e m).length,
          ArtinGalois.Data.CycExt ((ArtinGaloisProofs.PrimeDegreeCyclicChain.deg e m).getD j 0) (M j) (M (j + 1)) ∧ A.Rot (M (j + 1)) :=
    fun n hn => ArtinGaloisProofs.PrimeDegreeCyclicChain.chain_at A e (fun i => L i n) m hn.1 hn.2.1 hn.2.2
  choose M hM using key
  refine ⟨(ArtinGaloisProofs.PrimeDegreeCyclicChain.deg e m).length, fun j n => if hn : _ then M n hn j else D.K,
    fun j => (ArtinGaloisProofs.PrimeDegreeCyclicChain.deg e m).getD j 0, fun j hj => ArtinGaloisProofs.PrimeDegreeCyclicChain.deg_prime hj, ?_⟩
  filter_upwards [h] with n hn
  simp only [dif_pos hn]
  exact hM n hn

end ArtinGalois.Fam.F10_three
end
