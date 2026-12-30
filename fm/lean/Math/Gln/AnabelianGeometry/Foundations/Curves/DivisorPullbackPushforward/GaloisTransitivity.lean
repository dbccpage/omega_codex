import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs
import Gln.AnabelianGeometry.Foundations.Valuations.GaloisTransitivity.Main

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]

theorem mem_fixedPoints_iff_mem_range (a : F →ₐ[k] E) (H : Subgroup (E ≃ₐ[k] E))
    (hH : IntermediateField.fixedField H = a.fieldRange) (x : E) :
    x ∈ FixedPoints.subfield H E ↔ ∃ y, a y = x := by
  have h1 : x ∈ FixedPoints.subfield H E ↔ x ∈ IntermediateField.fixedField H := Iff.rfl
  rw [h1, hH]
  exact Iff.rfl

theorem finrank_eq_card_of_fixedField_eq_range (a : F →ₐ[k] E) (H : Subgroup (E ≃ₐ[k] E)) [Fintype H]
    (hH : IntermediateField.fixedField H = a.fieldRange) :
    @Module.finrank F E _ _ a.toRingHom.toAlgebra.toModule = Fintype.card H := by
  letI : Algebra F E := a.toRingHom.toAlgebra
  let f : F →+* FixedPoints.subfield H E :=
    a.toRingHom.codRestrict (FixedPoints.subfield H E)
      (fun x => (mem_fixedPoints_iff_mem_range a H hH _).2 ⟨x, rfl⟩)
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h => a.toRingHom.injective (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨y, hy⟩ := (mem_fixedPoints_iff_mem_range a H hH z.1).1 z.2
    exact ⟨y, Subtype.ext hy⟩
  let i : F ≃+* FixedPoints.subfield H E := RingEquiv.ofBijective f hbij
  have := Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl E) (by ext x; rfl)
  rw [this, FixedPoints.finrank_eq_card]

theorem exists_push_eq_of_comap_eq (a : F →ₐ[k] E) (H : Subgroup (E ≃ₐ[k] E)) [Fintype H]
    (hH : IntermediateField.fixedField H = a.fieldRange) (W W' : B.HPlace k E)
    (h : W.1.comap a.toRingHom = W'.1.comap a.toRingHom) :
    ∃ g : H, B.HPlace.push (kaA (g : E ≃ₐ[k] E)) W = W' := by
  have hc : W.1.comap (algebraMap (FixedPoints.subfield H E) E) =
      W'.1.comap (algebraMap (FixedPoints.subfield H E) E) := by
    ext z
    obtain ⟨y, hy⟩ := (mem_fixedPoints_iff_mem_range a H hH z.1).1 z.2
    have e := congrArg (fun R : ValuationSubring F => y ∈ R) h
    simp only [ValuationSubring.mem_comap] at e ⊢
    change z.1 ∈ W.1 ↔ z.1 ∈ W'.1
    rw [← hy]
    exact Iff.of_eq e
  obtain ⟨σ, hσ⟩ := galois_transitive_on_valuations_holds (FixedPoints.subfield H E) E W.1 W'.1 hc
  obtain ⟨g, hg⟩ := FixedPoints.toAlgAut_surjective H E σ
  refine ⟨g, Subtype.ext ?_⟩
  rw [hσ]
  ext x
  simp only [B.HPlace.push, kaA, ValuationSubring.mem_comap]
  have : σ.symm x = (g : E ≃ₐ[k] E).symm x := by
    rw [AlgEquiv.symm_apply_eq, ← hg]
    change x = (g : E ≃ₐ[k] E) ((g : E ≃ₐ[k] E).symm x)
    simp
  change (g : E ≃ₐ[k] E).symm x ∈ W.1 ↔ σ.symm x ∈ W.1
  rw [this]

end

end PadicSections.G.Mv
