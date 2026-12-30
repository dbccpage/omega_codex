import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.TrivialFormExistence
open ArtinSoluble ArtinSoluble.Z Polynomial NumberField
open AutomorphicRepresentationsGL (Hecke)

variable (K : IntermediateField ℚ Qb) [NumberField K]

theorem alg_one : LocalCoefficients.Alg (Hecke.one K) (-(0 : (K →+* ℂ) → ℤ)) := fun _ _ _ => by simp [Hecke.one]

theorem loc_one (w : RamanujanSelberg.Pl K) (z) : (Hecke.one K).loc w z = 1 := by
  rw [Hecke.loc_apply]; simp [Hecke.one]

theorem unr_one (w : RamanujanSelberg.Pl K) : (Hecke.one K).Unr w := fun z _ => loc_one K w z

theorem euler_triv (w : RamanujanSelberg.Pl K) : (Form.ofHecke (alg_one K)).euler w = 1 - X := by
  obtain ⟨a, ε, r, ha, -⟩ := Form.FC.llc.2.2.1
  obtain ⟨Φ, hΦ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf w)
  have nm := (ha (LocalCorrespondence.lf w)).2.1 Φ
  rw [hΦ, zpow_neg_one] at nm
  rw [(Form.isHecke_ofHecke (alg_one K)).euler_unr (unr_one K w) nm]
  simp [loc_one]

end ArtinAllFieldsLemmas.TrivialFormExistence

theorem ArtinAllFieldsProofs.Z.G.trivExists_holds : ArtinAllFieldsProofs.Z.G.TrivExists := by
  unfold ArtinAllFieldsProofs.Z.G.TrivExists
  intro K _
  exact ⟨ArtinSoluble.Z.Form.ofHecke (ArtinAllFieldsLemmas.TrivialFormExistence.alg_one K), ⟨rfl, fun v => ArtinAllFieldsLemmas.TrivialFormExistence.euler_triv K _⟩, rfl⟩
