import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.IwasawaLimits
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.Augmentation
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.LevelIndependence
set_option autoImplicit false
open Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientEnlargement₂
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

theorem dense [CanP] (hRec : ApiRec) {B : Base} {D : Datum B} {c c' : Coef B} (h : c.Ep ≤ c'.Ep) {H : Type}
    (C : Cx D c' H) {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕' : FamilyThroughAnchor C.loci φ0) (h21 : IsFamilyThroughForm C 𝓕'.χ0 φ0 𝓕'.toCmp)
    {𝔊 : Loci D c} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (r : 𝓕'.A) (hr : r ≠ 0) :
    ∃ (L : Type) (_ : Field L) (y : 𝓕'.A →+* L), y r ≠ 0 ∧ 𝔊.occ L (y.comp (𝓕'.π.comp (ι D h))) := by
  obtain ⟨-, -, -, -, x1, -, -, hden, hApx, -⟩ := h21
  by_contra hcon
  apply hr
  rw [← Ideal.mem_bot, ← hden, Ideal.mem_sInf]
  rintro _ ⟨χ, x, hx, rfl⟩
  by_contra hxr
  obtain ⟨⟨Fs, hFs⟩, -⟩ := hApx χ x hx
  exact hcon ⟨Ql B.p, inferInstance, x, hxr, (hRec B D c 𝔊 φ0 𝓕).1 χ _ Fs hx.2.1 (limOf D h hFs.1)⟩

theorem main [CanP] : ArtinGalois.ReciprocityTheoremAssembly.CoefficientEnlargement := by
  intro hFI B D A c c' h φ 𝔊 𝔊' 𝓕 𝓕' hs hs'
  have hS := hFI.weightRingProperties₂
  have hRec := hFI.apiRec
  have hFk := hFI.familyThroughAnchorTheorems₂
  obtain ⟨H, C, rfl, hH, -⟩ := hFI.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨H', C', rfl, hH', -⟩ := hFI.up.spec B D c' 𝔊' 𝓕'.ok.1 𝓕'.can
  have hP := (hFk B D c H C 𝓕.can hH).2 φ 𝓕
  have hP' := (hFk B D c' H' C' 𝓕'.can hH').2 φ 𝓕'
  have ho := (((hFI.familyAxis B D A c φ hs).2 C.loci 𝓕.can).2 𝓕).1
  have ho' := (((hFI.familyAxis B D A c' φ hs').2 C'.loci 𝓕'.can).2 𝓕').1
  have hχ : 𝓕'.χ0 = 𝓕.χ0 := ArtinGaloisProofs.FamilyLevelIndependence.arith_ext hS _ _ (ho'.1.trans ho.1.symm) (ho'.2.trans ho.2.symm)
  have hpt : (𝓕'.x0.comp 𝓕'.π).comp (ι D h) = 𝓕.x0.comp 𝓕.π := by
    have h1 := limOf D h 𝓕'.hx0.1.2
    rw [hχ] at h1
    exact ArtinGaloisProofs.FamilyLevelIndependence.lim_unique hS h1 𝓕.hx0.1.2
  have e0 : 𝓕'.x0.comp (𝓕'.π.comp (ι D h)) = 𝓕.x0.comp 𝓕.π := (RingHom.comp_assoc _ _ _).symm.trans hpt
  have hgood : C.loci.good (Ql B.p) (𝓕'.x0.comp (𝓕'.π.comp (ι D h))) := by
    rw [e0]
    exact hP.2.2.2.2.1
  have hker : RingHom.ker 𝓕.π ≤ RingHom.ker (𝓕'.x0.comp (𝓕'.π.comp (ι D h))) := fun a ha => by
    rw [RingHom.mem_ker] at ha ⊢
    rw [e0, RingHom.comp_apply, ha, map_zero]
  obtain ⟨-, f, hf⟩ := (hRec B D c C.loci φ 𝓕).2 𝓕'.A (𝓕'.π.comp (ι D h))
    ((algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓕'.A).comp (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc h)))
    (fun s x hx => by
      rw [RingHom.comp_apply, coefficientMap_levelwiseAlgebraMap, RingHom.comp_apply]
      exact 𝓕'.compat _ _ (isLimS D h hx))
    (fun r hr => dense hRec h C' 𝓕' hP'.1 𝓕 r hr)
    ⟨Ql B.p, inferInstance, 𝓕'.x0, hgood, hker⟩
  obtain ⟨g, hg⟩ : ∃ g : 𝓕.TT →+* 𝓕'.TT, g.comp 𝓕.πT = 𝓕'.πT.comp (ι D h) := ⟨f, hf⟩
  clear hf f
  refine ⟨g, fun s => ?_, fun w _ => ?_, fun x' hx' => ?_⟩
  · obtain ⟨l, hls, hl⟩ := (hS B D c).2.1
    obtain ⟨s0, rfl⟩ := hls s
    have e1 : algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (l s0) = 𝓕.πT (levelwiseAlgebraMap D c s0) := by
      show algebraMap 𝓕.A 𝓕.TT (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A (l s0)) = algebraMap 𝓕.A 𝓕.TT (𝓕.π (levelwiseAlgebraMap D c s0))
      rw [𝓕.compat s0 (l s0) ((hl _ _).2 rfl)]
    rw [e1, ← RingHom.comp_apply g 𝓕.πT, hg, RingHom.comp_apply, coefficientMap_levelwiseAlgebraMap]
    show algebraMap 𝓕'.A 𝓕'.TT (𝓕'.π (levelwiseAlgebraMap D c' (cbS D h s0))) = _
    rw [𝓕'.compat _ _ (isLimS D h ((hl _ _).2 rfl))]
    rfl
  · show ((LimitHeckePolynomial₂ D c w).map 𝓕.πT).map g = (LimitHeckePolynomial₂ D c' w).map 𝓕'.πT
    rw [Polynomial.map_map, hg, ← map_HW_coefficient_enlargement D h w, Polynomial.map_map]
  · show (x'.comp g).comp (algebraMap 𝓕.A 𝓕.TT) = 𝓕.x0
    refine RingHom.ext fun a => ?_
    obtain ⟨t, rfl⟩ := 𝓕.surj a
    have e2 := congrArg (fun z => x' z) (RingHom.congr_fun hg t)
    have e3 : x' (algebraMap 𝓕'.A 𝓕'.TT (𝓕'.π (ι D h t))) = 𝓕'.x0 (𝓕'.π (ι D h t)) := RingHom.congr_fun hx' _
    have e4 := RingHom.congr_fun hpt t
    exact e2.trans (e3.trans e4)

end ArtinGaloisProofs.CoefficientEnlargement₂

theorem ArtinGalois.ReciprocityTheoremAssembly.coefficientEnlargementAll_holds : ArtinGalois.ReciprocityTheoremAssembly.CoefficientEnlargementAll := by
  intro _
  exact ArtinGaloisProofs.CoefficientEnlargement₂.main
