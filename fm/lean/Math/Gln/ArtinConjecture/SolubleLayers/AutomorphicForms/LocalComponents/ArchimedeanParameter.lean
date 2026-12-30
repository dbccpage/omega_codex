import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.ArchimedeanParameter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter

namespace ArtinSoluble.X.D9
open Filter
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ}

theorem Arch.exists_cusp (hn : 0 < n) (c : RamanujanSelberg.IsCuspForm φ) (s : ArtinGalois.Aut.Sph φ) :
    ∃ π : AutomorphicRepresentationsGL.Cusp K (Fin n), π.Unitary ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (RamanujanSelberg.satR π v) := by
  obtain ⟨P, u, l⟩ := RamanujanSelberg.down K ⟨n, hn, φ, c⟩
  exact ⟨P, u, s.mono fun v ⟨a, s⟩ => ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ _ P v l).1 _ s).2 ▸ s⟩

theorem complexParameter_iff₂ (hn : 0 < n) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (u : π.Unitary) (ne : φ ≠ 0) (s : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (RamanujanSelberg.satR π v))
    (w : AutomorphicRepresentationsGL.CP K) (P) : ArtinGalois.Aut.HasComplexLocalParameter w.1 w.2 φ P ↔ P = π.parC w := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  exact ⟨ArtinGaloisProofs.StepInfinitesimalCharacter.eq_parC_of_parC e he (ArtinGaloisProofs.FormToCuspidalRepresentation.mem_cuspidal_of_mem_spanOfForm e he hn π u φ s) _ _ P, fun h => h ▸ ArtinGaloisProofs.StepInfinitesimalCharacter.parC_form_of_representation e he
    (ArtinGaloisProofs.FormToCuspidalRepresentation.mem_spanOfForm_of_mem_finiteVectors e he hn π u φ (s.mono fun _ h => ⟨_, h⟩) (s.mono fun _ h _ k => ArtinGaloisProofs.F8B_cen.sat_unique ne k h)) _ _⟩

theorem SmInf_holds : ArtinGalois.Fam.UniqueComplexParameter₂ := fun _ _ _ _ hn c w hw =>
  let ⟨π, u, s⟩ := Arch.exists_cusp hn c.1 c.2
  (existsUnique_congr (complexParameter_iff₂ hn π u c.1.ne s ⟨w, hw⟩)).2 existsUnique_eq

end ArtinSoluble.X.D9
