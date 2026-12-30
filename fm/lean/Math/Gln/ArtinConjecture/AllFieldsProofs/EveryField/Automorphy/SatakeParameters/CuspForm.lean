import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.CuspFormStatement
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open NumberField Filter

theorem S5FormPSat (K : CharactersWithLocalConditions.Fld) [NumberField K] (π : AutomorphicTensorProduct.CF K) (v : RamanujanSelberg.Pl K) :
    AutomorphicTensorProduct.sat (π.f.loc v) = RamanujanSelberg.satR π.f v := rfl

theorem s5Form_holds : S5Form := by
  intro K _ π hu
  let p : AutomorphicRepresentationsGL.UC K := ⟨π.1, π.2, hu⟩
  obtain ⟨f, hfn, hf, -⟩ := RamanujanSelberg.up K p
  have hs : ∀ᶠ v in cofinite, (π.f.loc v).Sph :=
    (LocalHarmonicAnalysis.flathAll K π.rk π.f).unr.mono fun w h => h _ (RamanujanSelberg.satakeLocalComponentProperties_holds K π.rk π.f w).2.1
  have hsph : ArtinGalois.Aut.Sph f.φ := hs.mono fun v h => ⟨_, hf v h⟩
  refine ⟨f, hfn, fun v hv => ⟨f.φ, Submodule.subset_span ⟨hsph, f.cusp, Eventually.of_forall fun _ _ h => h⟩,
    f.cusp.ne, ?_⟩⟩
  rw [S5FormPSat]
  exact hf v hv

end ArtinAllFieldsProofs.EfAuto
