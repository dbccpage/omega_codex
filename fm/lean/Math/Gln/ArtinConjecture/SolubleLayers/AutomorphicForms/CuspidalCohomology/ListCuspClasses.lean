import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.ListSmooth
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.ListLevel
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.ListWeight
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.ListLocalConditions
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.SubquotientGluing
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter Matrix ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ finitePlaceInclusion₂ cpt)
open Z.K (cob)

set_option maxHeartbeats 800000 in
theorem cuspClasses_holds : CuspClasses := by
  intro f _ E _ _ e 𝒱 k wt
  obtain ⟨P, hP⟩ := f.exists_isCusp
  obtain ⟨w, a, b⟩ := exists_isWt f e 𝒱 k wt hP
  generalize complexTwistedRep e 𝒱 k = V at a ⊢
  obtain ⟨H, h, small⟩ := exists_small f.odd.pos a b (eigen_eq_ev hP)
  obtain ⟨x, x0⟩ := Cl.exists_ne (K := f.K) h.irr
  have C {U} (n : IsNeat U) (θ) : IsClass (IsComplexCochain V U) f.euler θ ↔ θ ∈ ClassesAllLevels.cls V f.euler ∧ θ ∈ Glue.fix right U := (ClassesAllLevels.cls_spec V _).2 n θ
  have B {U} (n : IsNeat U) {θ} (c : IsClass (IsComplexCochain V U) f.euler θ) : Exact (IsComplexCochain V U) θ ↔ θ ∈ ClassesAllLevels.coboundariesAllLevels V :=
    ((ClassesAllLevels.coboundaries_spec V).2 n θ).trans (and_iff_left ((C n θ).1 c).2)
  obtain ⟨cl, im, k⟩ := Glue.exists_cl (ρ := H.π) (ClassesAllLevels.coboundaries_spec V).1 (ClassesAllLevels.cls_spec V f.euler).1
    (fun θ ⟨U, o, c⟩ => ⟨U, o, fun u m => funext₂ (c.mem.right u m)⟩) ⟨Cl.stab (K := f.K) H.π x, h.smooth x, x, fun _ => id, x0⟩
    (fun S s _ => Cl.mem_of_irr (K := f.K) h.irr S s) h.adm fun W o => by
      obtain ⟨U, le, n, s⟩ := small W o
      refine ⟨U, le, n.isOpen, n.compact, fun r hr => ?_⟩
      simp only [← C n]
      exact (s r hr).imp fun cl k => ⟨k.1, fun η c => (k.2 η c).imp_left (·.trans (B n c))⟩
  exact ⟨{
    H := H.Y, ρ := H.π, irr := h.irr, smooth := h.smooth, adm := fun U n => h.adm U n.isOpen, cl
    image := fun U n => by simp only [C n]; exact im U n.compact
    ker := fun U n η c => (k η ⟨U, n.isOpen, c⟩).1.trans (B n c).symm
    smul := fun U n η c => (k η ⟨U, n.isOpen, c⟩).2
    loc := form_loc hP h, unr := form_unr hP h, sph := form_sph hP h }⟩

end ArtinSoluble.X.CuspidalCohomology
