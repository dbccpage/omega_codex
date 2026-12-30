import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.HeckeFamily
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.CrystallineOfKurihara
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.LayerDefs
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.LayerZeta
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.InitialForms.BaseLayer
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L
open Main
set_option synthInstance.maxHeartbeats 200000
variable {B : ArtinGalois.Fam.Base} {Δ : Main.Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bl : Base B.p}

theorem Given.crystalline_of (h : Given Δ c Bl) (h2 : PartB2 Δ) (hc : Δ.Large c) (st : Crys.Statement B.p)
    (rho : ∀ (G : Ground Δ c) (M : Model G Bl), R.HasRho M.Y) (low : G.D.F = Δ.d9.F) (M : Model G Bl) {P : Ideal AlgebraicIntegers₃}
    (hP : ArtinGalois.Data.Over B.p P) : M.Crystalline P := by
  have := NormedAlgebra.restrictScalars ℚ_[B.p] ℂ_[B.p] (Ultra ℂ_[B.p])
  obtain ⟨_, _⟩ : ∃ _ : NormedAlgebra (PadicAlgCl B.p) (Ultra ℂ_[B.p]), IsScalarTower (PadicAlgCl B.p) ℂ_[B.p] (Ultra ℂ_[B.p]) :=
    let i := NormedAlgebra.restrictScalars (PadicAlgCl B.p) ℂ_[B.p] (Ultra ℂ_[B.p]); ⟨i, .of_algebraMap_eq' rfl⟩
  obtain ⟨𝔰⟩ := Fam.nonempty_source Bl
  refine Crys.CrystallineJets.crystalline_of_kurihara M h h2 hc ⟨h2.c1, h2.c7, h2.c9, (Fix.b2_exists Δ).1, (Fix.b2_exists Δ).2, h2.b2_4⟩ st rho low 𝔰 ?_ P
  intro A _ _ _ _ _ _ _ _ _ _ _ R G M f F L
  exact (F.zeta h2).exists_isKuriharaForms L ((F.zeta h2).seed (F.isTrue h2 fun x => (IsScalarTower.algebraMap_apply (PadicAlgCl B.p) ℂ_[B.p] (Ultra ℂ_[B.p]) x).symm))

end ArtinSoluble.L
