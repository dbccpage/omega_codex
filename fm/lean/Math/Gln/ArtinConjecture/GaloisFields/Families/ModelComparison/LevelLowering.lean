import Gln.ArtinConjecture.GaloisFields.Families.ModelComparison.OpenIdealMatching
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LevelLoweringOperators
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.fmc0
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem core (hLD : LevDownM2) (hOU : OpUnifF) : UniformLevelOperators := by
  unfold UniformLevelOperators
  intro h1 h2 h3 h4 B D c W0 C hN hS hSp n χ f φ a1 a2 a3 a4 a5 a6 a7 _a8 I hI _hfin _hcpl hop
  obtain ⟨πU, hπ, hK⟩ := top h1 h2 h4 W0 C hSp
  obtain ⟨c1, hc1⟩ := hOU B D c W0 n χ f φ a1 a2 a3 a4 a5 a6 a7 I hI hop
  refine ⟨πU, hπ, c1, fun cc hcc m => ?_⟩
  obtain ⟨K, hKm⟩ := hK n _ (hop m)
  exact desc (P := fun cc => MatchT W0 C πU n (aI f I m) cc)
    (fun cc h hs => hLD B D c W0 C hN hS hSp πU hπ n _ (hop m) cc (hc1 m cc h) (hc1 m (cc + 1) (by omega)) hs)
    K hKm cc hcc

end ArtinGaloisProofs.fmc0
