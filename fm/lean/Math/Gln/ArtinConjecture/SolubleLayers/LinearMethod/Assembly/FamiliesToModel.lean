import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.FamilyExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.AuxiliaryFamilyProperties
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.FamilyStatements
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.FamilyModel
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.HeckeModel
import Gln.ArtinConjecture.GaloisFields.NumberFields.MarkedLimitPrimes.Existence
import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.Main
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.HeckePolynomialGaloisInvariance
namespace ArtinSoluble.L.Nodes
open Main
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Ground Δ c} {Bz : Z.Base J.p}

set_option maxHeartbeats 800000 in
theorem model_at (famF : ArtinGalois.ZZ.FamF) (ins : ArtinGalois.Fam.AutomorphicInputs) (hF : FamilyTheorems) (hB : Bz.Fits) {S : R.Setting J.p} (hS : G.Fits S) : ∃ M : G.Model Bz, M.S = S := by
  obtain ⟨X, fake, lev⟩ := ArtinGalois.ModelFromHalves.family_model_holds famF hF hB hS
  obtain ⟨Y, e, eW, eO, alg, H, smul, blocks, central, toAxisHom, tA, axis, ψ⟩ := ArtinGalois.ModelFromMarkedPrimes.hecke_model_holds ArtinGalois.ModelFromMarkedPrimes.marksEx_holds ins hF hB hS
  let Y' : ArtinSoluble.R.Family S :=
    { Y with Θ := fun t T => ArtinSoluble.Iwasawa.mapCoeff _ eW.symm.toRingHom (X.meas t T (ArtinSoluble.Z.eta S false le_rfl) (ArtinSoluble.toCl _ T)) }
  refine ⟨⟨hB, S, hS, X, fake, lev, Y', e, eW, eO, alg, H, smul, blocks, central, fun t T => ?_, toAxisHom, tA, axis, ψ⟩, rfl⟩
  show ArtinSoluble.Iwasawa.mapCoeff _ eW.toRingHom (ArtinSoluble.Iwasawa.mapCoeff _ eW.symm.toRingHom _) = _
  rw [ArtinSoluble.Iwasawa.mapCoeff_mapCoeff, show eW.toRingHom.comp eW.symm.toRingHom = .id _ from RingHom.ext eW.apply_symm_apply, ArtinSoluble.Iwasawa.mapCoeff_id]

theorem hecke (hF : FamilyTheorems) (M : G.Model Bz) : R.Hecke M.Y := ArtinGalois.ModelHeckePolynomial.f_R_hecke_h_holds ArtinGalois.Fam.heckePolynomialGaloisInvariant_holds hF.up.spec hF M

end ArtinSoluble.L.Nodes
