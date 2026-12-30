import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.HeckeCharacterUnique
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.CentralCharacterOfMembers
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Fam.F8B_hk2

theorem isCentralCharacter_cast {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (σ : LocalCorrespondence.Irr x n) {ω : x.Kˣ →* ℂˣ} (h' : σ.IsCentralCharacter ω) :
    (h ▸ σ : LocalCorrespondence.Irr x m).IsCentralCharacter ω := by
  subst h; exact h'

variable {k : Fld} [NumberField k] [IsCMField k]

theorem central_function_eq_centralCharacter (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) (hk : BaseField k) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {f f' : RamanujanSelberg.Form k}
    (hm : Tw.Member e t f) (hm' : Tw.Member e t f') {c : (RamanujanSelberg.Ad k)ˣ →* Circle} (hc : Cen f.φ c) (z : (RamanujanSelberg.Ad k)ˣ) :
    (c z : ℂ) = (ccU f'.cusp z : ℂ) := by
  have := membersShareCentralCharacter_holds pr k hk Tw e t f f' (fun z => (c z : ℂ)) (fun z => (ccU f'.cusp z : ℂ)) hm hm' hc
    (fun z g => cuspForm_scalar_mul_eq_centralCharacter_mul f'.cusp z g)
  exact congrFun this z

theorem deep_cc (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) (hk : BaseField k) {Tw : Tower2 k} {e : ℕ} {t t0 : Tw.Dat}
    (hD : ArtinGalois.AutomorphicHeckeAnalysis.DeepIso Tw e t t0) {f f0 : RamanujanSelberg.Form k} (hm : Tw.Member e t f) (hm0 : Tw.Member e t0 f0)
    {c c0 : (RamanujanSelberg.Ad k)ˣ →* Circle} (hc : Cen f.φ c) (hc0 : Cen f0.φ c0) (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.Sd)
    (x : (w.adicCompletion k)ˣ) : c (ArtinGaloisProofs.F8B_cen.loc w x) = c0 (ArtinGaloisProofs.F8B_cen.loc w x) := by
  obtain ⟨f1, f1', hf1, hf1', hm1, hm1', hdc⟩ := hD
  obtain ⟨σ, σ', l, l', hi⟩ := hdc w hw
  have h1 := isCentralCharacter_cast hf1 σ (isCentralCharacter_local_component f1 w σ l)
  have h2 := isCentralCharacter_cast hf1' σ' (isCentralCharacter_local_component f1' w σ' l')
  have he := isCentralCharacter_unique_of_iso hi h1 h2
  have he' := congrArg (fun ω : (LocalCorrespondence.lf w).Kˣ →* ℂˣ => (ω x : ℂ)) he
  simp only [MonoidHom.comp_apply] at he'
  apply Circle.ext
  rw [central_function_eq_centralCharacter pr hk hm hm1 hc, central_function_eq_centralCharacter pr hk hm0 hm1' hc0]
  exact he'

end ArtinGaloisProofs.FamilyCount
