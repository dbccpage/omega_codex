import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.SatakeBaseChange
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Crys.CrystallineJets
open Polynomial Multivectors
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G G' : Main.Ground Δ c} {R : Type} [CommRing R]

set_option synthInstance.maxHeartbeats 200000

theorem satake_weight_eq_one_baseChange {l : ArtinGalois.Fam.DatumLiesOver G.D G'.D} {b} (bc : ArtinGalois.Fam.IsFamilyBaseChangeMap G'.fam G.fam l b) {χ χ' x} (h : G.fam.Cl χ x) (h' : G'.fam.Cl χ' (x.comp b))
    (one : χ.μ = 1) : χ'.μ = 1 := MonoidHom.ext fun w => by
  obtain ⟨v, e⟩ := ν_weight l w
  have := ((h'.2.2.2.1 (w, 1)).symm.trans (congrArg x ((bc.1.1 _).trans (congrArg _ ((iwasawaAlgebraMap_id l.ν l.cont).2 _ _ e))))).trans (h.2.2.2.1 (v, 1))
  simpa [one] using this

end ArtinSoluble.L.Crys.CrystallineJets
