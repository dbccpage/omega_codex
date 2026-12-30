import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.ExistenceCriterion
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open ArtinGaloisProofs.F8T_tower

theorem towerImplication_holds : TowerImplication := by
  intro _ hI B K K' _ _ _ n hn hR φ0 φ0' hb
  have ht := (reach_tower hR).1
  obtain ⟨e1, e2, e3⟩ := ex_tower hI hn ht φ0 φ0' hb
  refine ⟨e1, fun h e' P => e2 e' P, fun h w' w hov hT => ?_, fun Z hZ => test_tower hI B hn ht φ0 Z hZ φ0' hb⟩
  obtain ⟨hT', H⟩ := e3 w w' (eq_placeUnder_of_liesOver h hov) hT
  refine ⟨hT', fun ar ε r hL e V V' he hV hres => ?_⟩
  obtain ⟨hs, -⟩ := (hI.smo K' n φ0' hn (cu_and_cu_of_baseChange hb).2).1 ar ε r hL w'
  obtain ⟨V2, hV2⟩ := hs
  have hr2 := H ar ε r hL e he V V2 hV hV2
  obtain rfl := eq_placeUnder_of_liesOver h hov
  have hiso := res_unique (exists_weilImage_placeUnder hL.1 h w' e) hres hr2
  obtain ⟨σ, hloc, hi⟩ := hV2
  exact ⟨σ, hloc, iso_trans hi hiso⟩

end ArtinGalois.Fam
end
