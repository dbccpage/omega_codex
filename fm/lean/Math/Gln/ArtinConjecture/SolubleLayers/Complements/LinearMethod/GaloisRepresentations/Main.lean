import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slices.Existence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Laws
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.GaloisRepresentations.SliceHypotheses
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.GaloisRepresentations.EulerBranch
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Model
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B)

theorem l61 (hF : Main.FamilyTheorems) (h2 : Main.PartB2 Δ) : R.HasRho M.Y := M.hasRho fun a ha => by
  obtain ⟨𝔰⟩ := Fam.nonempty_source B
  obtain ⟨s, h⟩ := exists_slices hF ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ M.Y.𝕋W)).2 ha)
  exact Cut.exists_repAt (D := M.setting) s.cut (s.imports hF h2 𝔰 (𝔰.laws M.setting.κ_pos)) h

theorem whole_system_tie_map_algebraMap (hF : Main.FamilyTheorems) (h2 : Main.PartB2 Δ) (𝔰 : Fam.Source B) (hV : (𝔰.values M.setting.basic).Laws) {ρ} (hρ : R.IsRho M.Y ρ) (t b : Bool) :
    (M.whole hF hV t b).sys.KuriharaIdentity (ρ.map (algebraMap _ _)) := by
  have : IsDomain M.Y.𝕋W := have := (hF.f8_0 J _ c _ _ G.fam).1; M.eW.toMulEquiv.isDomain _
  refine (Rep.Sys.genericKuriharaRelation_of_slices (θ := (M.whole hF hV t b).sys) (M.isDet hρ) fun a ha => ?_).tie_of_torusGaloisFormMatrix (M.isDet hρ)
  obtain ⟨e, he, n⟩ := hρ.irreducibleAt_𝔓 M.hecke ⊤ M.S.cyclotomicCharacterK.ker (fun _ _ h => h) (R.HeckeFamilyGluing.exists_act _)
  have n : (ρ.gram e).det ≠ 0 := fun z => n (z ▸ zero_mem _)
  obtain ⟨s, h⟩ := exists_slices hF (mul_ne_zero ha ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ M.Y.𝕋W)).2 n))
  rw [map_mul, mul_ne_zero_iff] at h
  refine ⟨s.X.Λ, _, inferInstance, inferInstance, inferInstance, s.cut.f, inferInstance, ((M.whole hF hV t b).map s.cut.f).sys, h.1,
    ⟨fun S _ => Rep.Whole.map_sys _ _ S, fun _ _ => rfl, rfl⟩, ?_⟩
  rw [Det.map_map]
  exact Cut.genericKuriharaRelation (D := M.setting) s.cut (s.imports hF h2 𝔰 hV) hρ ⟨e, he, by rw [Det.det_gram_map]; exact h.2⟩ t b

end ArtinSoluble.L.Model
