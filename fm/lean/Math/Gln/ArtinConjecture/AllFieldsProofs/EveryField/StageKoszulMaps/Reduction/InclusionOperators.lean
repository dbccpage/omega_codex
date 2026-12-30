import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Reduction.TwistedChains
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory ArtinAllFields.Zeta

theorem rep_of_incl_gen {A R' MB MW : Type} [CommRing A] [CommRing R'] [AddCommGroup MB] [Module R' MB] [AddCommGroup MW] [Module R' MW]
    [ArtinAllFields.Ch.DifferentialGrading MB] [ArtinAllFields.Ch.DifferentialGrading MW] {𝔟 : Ideal A} {φ : A →+* R'} {XB XW : ArtinAllFields.CyclicPatchedModules.Cx A} (aB : FrameConstruction.Red MB 𝔟 φ XB) (aW : FrameConstruction.Red MW 𝔟 φ XW)
    (incl : XB ⟶ XW) {ι' : MB → MW} (hι : Function.Injective ι') (hinc : FrameConstruction.Rep aB aW 0 (ArtinAllFields.CyclicPatchedModules.mat incl) ι')
    {zW : XW ⟶ XW} {zW' : MW → MW} (hW : FrameConstruction.Rep aW aW 0 (ArtinAllFields.CyclicPatchedModules.mat zW) zW') {z : XB ⟶ XB} (hz : z ≫ incl = incl ≫ zW)
    {zB' : MB → MB} (hzB : ∀ x, ι' (zB' x) = zW' (ι' x)) : FrameConstruction.Rep aB aB 0 (ArtinAllFields.CyclicPatchedModules.mat z) zB' := by
  intro i j e x
  have ej : j = i := by omega
  subst ej
  have e0 : j + 0 = j := add_zero j
  apply hι
  have h1 := hinc j j e0 ((ArtinAllFields.CyclicPatchedModules.mat z j j) x)
  have h2 := hW j j e0 ((ArtinAllFields.CyclicPatchedModules.mat incl j j) x)
  have h3 := hinc j j e0 x
  rw [hzB, ← h1, ← h3, ← h2]
  congr 1
  simp only [ArtinAllFields.CyclicPatchedModules.mat_same]
  have := congrArg (fun f : XB ⟶ XW => (f.f j).hom x) hz
  simpa using this

end ArtinAllFieldsProofs.StageKoszulMapReduction
