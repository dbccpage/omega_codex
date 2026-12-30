import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeSupport.SupportFromBelow
open NumberField Filter
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.SphericalBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction

theorem weakBaseChange_spherical_cofinite {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {n : ℕ} (hn : 0 < n)
    (φ1 : RamanujanSelberg.G k n → ℂ) (h1 : RamanujanSelberg.IsCuspForm φ1) (φ2 : RamanujanSelberg.G k' n → ℂ) (h2 : RamanujanSelberg.IsCuspForm φ2)
    (hw : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra;
      ArtinGalois.Aut.WeakBC (ArtinGalois.Fam.mkF hn φ1 h1) ⟨1, fun _ => ArtinGalois.Fam.mkF hn φ2 h2, fun _ => 0⟩) : ArtinGalois.Aut.Sph φ2 := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hs : ∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat (und h w) φ1 a := BaseChangeAndInduction.eventually_placeUnder (h := h) hw.1
  filter_upwards [hs, hw.2.2.2] with w ⟨a, ha⟩ hS
  have hu : und h w = w.under (𝓞 k) := by rw [AutomorphicTensorProduct.placeBelow_eq_iff₃]; rfl
  rw [hu] at ha
  obtain ⟨b, hb, -⟩ := hS a ha
  exact ⟨b 0, hb 0⟩

end ArtinGaloisProofs.SphericalBaseChange

open ArtinGaloisProofs.SphericalBaseChange in
theorem ArtinGalois.Fam.toralParameterOfSupportToral_holds : ArtinGalois.Fam.ToralParameterOfSupportToral := by
  unfold ArtinGalois.Fam.ToralParameterOfSupportToral ArtinGalois.Fam.L3a
  intro hS hT K1 K2 _ _ h n hn φ1 φ2 h1 h2 hFD hG hP hW w e he
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  obtain ⟨s, σ, η, C⟩ := cyc h hG hP
  obtain ⟨π, u, hl⟩ := RamanujanSelberg.down K1 (ArtinGalois.Fam.mkF hn φ1 h1)
  obtain ⟨p, u', hl'⟩ := RamanujanSelberg.down K2 (ArtinGalois.Fam.mkF hn φ2 h2)
  have hWB := wbc hn φ1 h1 φ2 h2 hW π hl p hl'
  have hv : AutomorphicTensorProduct.und h w = w.under (𝓞 K1) := by rw [AutomorphicTensorProduct.placeBelow_eq_iff₃]; rfl
  have hs1 : ArtinGalois.Aut.Sph φ1 := hW.1
  have hs2 : ArtinGalois.Aut.Sph φ2 := weakBaseChange_spherical_cofinite hn φ1 h1 φ2 h2 hW
  have H : ∀ v, AutomorphicTensorProduct.und h w = v →
      (BaseChangeAndInduction.PS (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v)) → BaseChangeAndInduction.IsLocalCharacterBaseChange h (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v)) (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass p w))) ∧
      ((∀ c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass p w), ∃ χ : BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV K1 v), Continuous χ ∧ c = BaseChangeAndInduction.ch (BaseChangeAndInduction.cN h w χ)) →
        BaseChangeAndInduction.PS (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v))) := by
    rintro v rfl
    have := support_baseChange hS C hP w {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf p hn} (BaseChangeAndInduction.LocalBaseChange₃.unit_single u) (BaseChangeAndInduction.LocalBaseChange₃.unit_single u') hWB
    rw [isobaricSupport_singleton₆, isobaricSupport_singleton₆] at this
    exact this
  obtain ⟨hA, hB⟩ := H _ hv
  refine ⟨⟨fun hTv => fwd hT hn hv u u' h1 h2 hs1 hs2 hl hl' e he hA hTv,
    fun ⟨_, hQ⟩ => bwd hT hn hv u u' h1 h2 hs1 hs2 hl hl' e he hA hB hQ⟩,
    fun _ => perm hT hn hv u u' hl hl' e he hA⟩
