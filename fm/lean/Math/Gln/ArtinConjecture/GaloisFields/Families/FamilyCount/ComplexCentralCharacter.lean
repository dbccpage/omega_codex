import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.InfiniteIdele
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.Equivalence
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

variable {k : Fld} [NumberField k] [IsCMField k]

def eC (w : InfinitePlace k) : w.Completion ≃+* ℂ :=
  NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)

theorem infinitesimalChar_of_member (tr : Tree) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f)
    (τ : k →+* ℂ) : formInfinitesimalCharacter f τ = (Tw.l τ).map (fun m : ℤ => (m : ℂ)) := by
  have hs := member_sph hm
  have hI : HasFormInfinitesimalCharacter f τ ((Tw.l τ).map (fun m : ℤ => (m : ℂ))) :=
    ⟨f.φ, ArtinGaloisProofs.F8B_hk2.self_mem_formSpace hs f.cusp, f.cusp.ne, hm.2.1 τ⟩
  have huniq := (tr.conductorInfCharCompat₂ k f hs).2.1 τ
  have hex : ∃ l, HasFormInfinitesimalCharacter f τ l := ⟨_, hI⟩
  unfold formInfinitesimalCharacter
  rw [dif_pos hex]
  exact huniq.unique hex.choose_spec hI

theorem cen_inf_member (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k}
    (hm : Tw.Member e t f) {c : (RamanujanSelberg.Ad k)ˣ →* Circle} (hc : ArtinGalois.Fam.F8B_hk2.Cen f.φ c) (w : InfinitePlace k) (x : ℂ) :
    (c (infinitePlaceIdele₂ w (eC w) (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x))) : ℂ) =
      Complex.exp (x * ((Tw.l w.embedding).map (fun m : ℤ => (m : ℂ))).sum +
        star x * ((Tw.l (NumberField.ComplexEmbedding.conjugate w.embedding)).map (fun m : ℤ => (m : ℂ))).sum) := by
  have tr := pr.tree
  have h := pr.cenInf k f (member_sph hm) w x (pt f.cusp)
  have hj : (ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w (RamanujanSelberg.blockScalarDiagonal f.n (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x))) : RamanujanSelberg.G k f.n) =
      RamanujanSelberg.blockScalarDiagonal f.n (infinitePlaceIdele₂ w (eC w) (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x))) := infinite_embedding_scalar _ _ _
  rw [hj, ← ArtinGaloisProofs.HeckeCharacterOfForm.scalarMatrix_mul_comm₆, hc, infinitesimalChar_of_member tr hm, infinitesimalChar_of_member tr hm] at h
  exact mul_right_cancel₀ (pt_ne f.cusp) h

theorem cen_inf_eq (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) {Tw : Tower2 k} {e e' : ℕ} {t t' : Tw.Dat} {f f' : RamanujanSelberg.Form k}
    (hm : Tw.Member e t f) (hm' : Tw.Member e' t' f') {c c' : (RamanujanSelberg.Ad k)ˣ →* Circle}
    (hc : ArtinGalois.Fam.F8B_hk2.Cen f.φ c) (hc' : ArtinGalois.Fam.F8B_hk2.Cen f'.φ c') (w : InfinitePlace k)
    (E : w.Completion ≃+* ℂ) (z : ℂˣ) : c (infinitePlaceIdele₂ w E z) = c' (infinitePlaceIdele₂ w E z) := by
  rw [infinitePlaceIdele_change_iso w E (eC w) z]
  set z' := Units.map ((eC w).toRingHom.comp E.symm.toRingHom).toMonoidHom z
  have hz : z' = Units.mk0 (Complex.exp (Complex.log (z' : ℂ))) (Complex.exp_ne_zero _) :=
    Units.ext (by simp [Complex.exp_log (Units.ne_zero z')])
  rw [hz]
  apply Circle.ext
  rw [cen_inf_member pr hm hc, cen_inf_member pr hm' hc']

end ArtinGaloisProofs.FamilyCount
