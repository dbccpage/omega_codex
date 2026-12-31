import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.TorsionClassDescent

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem autDivisor_comm {K K₂ k Ω F : Type} [Field K] [Field K₂] [Field k] [Field Ω] [Algebra K k]
    [Algebra K₂ Ω] [Algebra k Ω] [Field F] [Algebra k F] (C : Cv K₂ Ω) (hC : C.IsCurveModelWithThetaCharacteristic) (j : F →+* C.F)
    (F₀ : Subfield F) (hKf : Kf (k := k) K F₀)
    (hCF : C.F₀ = Subfield.closure (Set.range (fun c : K₂ => algebraMap Ω C.F (algebraMap K₂ Ω c)) ∪
        j '' (F₀ : Set F)))
    (hL1 : ∀ c : k, j (algebraMap k F c) = algebraMap Ω C.F (algebraMap k Ω c))
    (σ : Ω ≃ₐ[K₂] Ω) (dk : k ≃ₐ[K] k) (hdk : ∀ c : k, algebraMap k Ω (dk c) = σ (algebraMap k Ω c))
    (s : ConstantPreservingAut₃ k F) (hs : FixesSubfieldActsOnConstants F₀ dk s) (a : F) : (C.lift σ).σ (j a) = j (s.σ a) := by
  have hlift := hC.1.2.2.2.2.2.2.1 σ
  have hEq : Set.EqOn (((C.lift σ).σ.toRingHom).comp j) (j.comp s.σ.toRingHom)
      (Subfield.closure (Set.range (algebraMap k F) ∪ (F₀ : Set F))) := by
    apply RingHom.eqOn_field_closure
    rintro x (⟨c, rfl⟩ | hx)
    · simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hL1, hlift.1, hs.2, hL1, hdk]
    · simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hs.1 x hx]
      apply hlift.2
      rw [hCF]
      exact Subfield.subset_closure (Or.inr ⟨x, hx, rfl⟩)
  have := hEq (by rw [hKf.2.1]; exact Subfield.mem_top a)
  simpa using this

theorem equiv_place_push_comm {Ω F E : Type} {k : Type} [Field k] [Field Ω] [Field F] [Field E] [Algebra k F]
    [Algebra Ω E] (j : F →+* E) (e : HPlace k F → HPlace Ω E)
    (hL4 : ∀ v V, V = e v ↔ V.1.comap j = v.1) (s : ConstantPreservingAut₃ k F) (t : ConstantPreservingAut₃ Ω E)
    (hc : ∀ a, t.σ (j a) = j (s.σ a)) (v : HPlace k F) :
    e (HPlace.push s v) = HPlace.push t (e v) := by
  symm
  rw [hL4]
  have hsym : ∀ b, t.σ.symm (j b) = j (s.σ.symm b) := by
    intro b
    apply t.σ.injective
    rw [RingEquiv.apply_symm_apply, hc, RingEquiv.apply_symm_apply]
  have hv := (hL4 v (e v)).1 rfl
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap]
  change t.σ.symm (j x) ∈ (e v).1 ↔ s.σ.symm x ∈ v.1
  rw [hsym, ← hv]
  rfl

theorem mapDomain_divisor_push_comm {Ω F E : Type} {k : Type} [Field k] [Field Ω] [Field F] [Field E] [Algebra k F]
    [Algebra Ω E] (j : F →+* E) (e : HPlace k F → HPlace Ω E)
    (hL4 : ∀ v V, V = e v ↔ V.1.comap j = v.1) (s : ConstantPreservingAut₃ k F) (t : ConstantPreservingAut₃ Ω E)
    (hc : ∀ a, t.σ (j a) = j (s.σ a)) (D : HDiv k F) :
    (Finsupp.mapDomain e (HDiv.push s D) : HDiv Ω E) = HDiv.push t (Finsupp.mapDomain e D) := by
  change Finsupp.mapDomain e (Finsupp.mapDomain (HPlace.push s) D) =
    Finsupp.mapDomain (HPlace.push t) (Finsupp.mapDomain e D)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext v
  exact equiv_place_push_comm j e hL4 s t hc v

end PadicSections.G.ZarhinThetaJacobians
