import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.FunctionFields

noncomputable section

open Classical

namespace PadicSections.G.ModelTransport

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.ValuationComapEquiv PadicSections.G.DivisorTransportEquiv PadicSections.G.RiemannRochSpaceTransport PadicSections.G.FunctionFieldTransport

theorem model_ok_of_ringEquiv {k Ω F F' : Type} [Field k] [Field Ω] [Algebra k Ω] [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (M : CurveModelData k Ω F') (hM : M.ok) (ψ : F ≃+* F')
    (hψ : ∀ c, ψ (algebraMap k F c) = algebraMap k F' ((RingEquiv.refl k) c)) :
    (⟨M.C, M.j.comp ψ.toRingHom, M.e ∘ (hq ψ (RingEquiv.refl k) hψ)⟩ : CurveModelData k Ω F).ok := by
  obtain ⟨hF', hMd, h1, h2, h3, h4, h5, h6, h7⟩ := hM
  refine ⟨(isFun_iff ψ (RingEquiv.refl k) hψ).2 hF', hMd, fun c => ?_, h2, ?_, fun v V => ?_, fun V => ?_,
    fun v t ht => h6 _ _ ((unif_iff ψ (RingEquiv.refl k) hψ v t).1 ht), fun D => ?_⟩
  · show M.j (ψ (algebraMap k F c)) = _
    rw [hψ]; exact h1 c
  · rw [h3]; ext x
    simp only [RingHom.mem_fieldRange, RingHom.comp_apply]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨ψ.symm y, by simp⟩
    · rintro ⟨z, rfl⟩; exact ⟨ψ z, rfl⟩
  · show V = M.e (hq ψ (RingEquiv.refl k) hψ v) ↔ _
    rw [h4, hq_val_eq_comap, ← ValuationSubring.comap_comap]
    constructor
    · intro h; rw [h]; exact comap_comap_symm ψ v.1
    · intro h
      have e1 := congrArg (fun A : ValuationSubring F => A.comap ψ.symm.toRingHom) h
      simp only at e1
      rw [← e1]
      have e2 := comap_comap_symm ψ.symm (V.1.comap (M.j : F' →+* M.C.F))
      simpa using e2.symm
  · show M.C.IsRationalPointOver _ V ↔ V ∈ Set.range (M.e ∘ hq ψ (RingEquiv.refl k) hψ)
    rw [h5, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  · show B.LSp (Finsupp.mapDomain (M.e ∘ hq ψ (RingEquiv.refl k) hψ) D) = _
    rw [Finsupp.mapDomain_comp, ← divisorMap_eq_mapDomain ψ (RingEquiv.refl k) hψ, h7]
    have hl : (B.LSp (dm ψ (RingEquiv.refl k) hψ D) : Set F') = ψ '' (B.LSp D : Set F) := by
      ext f'
      obtain ⟨f, rfl⟩ := ψ.surjective f'
      simp only [Set.mem_image, SetLike.mem_coe]
      rw [mem_riemannRochSpace_iff_inL, ← inRiemannRochSpace_divisorMap_iff, ← mem_riemannRochSpace_iff_inL]
      constructor
      · intro h; exact ⟨f, h, rfl⟩
      · rintro ⟨g, hg, hgf⟩; rw [← ψ.injective hgf]; exact hg
    rw [hl, Set.image_image]
    rfl

end PadicSections.G.ModelTransport
