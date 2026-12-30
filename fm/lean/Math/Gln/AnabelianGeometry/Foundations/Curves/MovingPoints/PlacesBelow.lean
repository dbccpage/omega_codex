import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.CorrespondingPairs

namespace PadicSections
namespace G

open PadicSections.B

theorem OOpMvB_lt_aux {L : Type} [Field L] (B : ValuationSubring L) (y : L) :
    B.valuation y < 1 ↔ (y = 0 ∨ y⁻¹ ∉ B) := by
  by_cases hy : y = 0
  · subst hy; simp
  · simp only [hy, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
    have h0 : 0 < B.valuation y := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hy
    rw [one_lt_inv₀ h0]

theorem OOpMvB_comap_lt {L M : Type} [Field L] [Field M] (A : ValuationSubring M) (f : L →+* M)
    (x : L) : (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  rw [OOpMvB_lt_aux, OOpMvB_lt_aux, ValuationSubring.mem_comap, map_inv₀,
    map_eq_zero_iff f f.injective]

variable {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]

theorem OOpMvB_mem {z : F →ₐ[k] K₁} {Q : HPlace k F} {P : HPlace k K₁}
    (hQ : Q.1 = P.1.comap z.toRingHom) (x : F) : x ∈ Q.1 ↔ z x ∈ P.1 := by
  rw [hQ]; rfl

theorem OOpMvB_lt {z : F →ₐ[k] K₁} {Q : HPlace k F} {P : HPlace k K₁}
    (hQ : Q.1 = P.1.comap z.toRingHom) (x : F) :
    Q.1.valuation x < 1 ↔ P.1.valuation (z x) < 1 := by
  rw [hQ, OOpMvB_comap_lt]; rfl

theorem OOpMvB_ev [IsAlgClosed k] (hF : IsFunField k F) {z : F →ₐ[k] K₁} {Q : HPlace k F}
    {P : HPlace k K₁} (hQ : Q.1 = P.1.comap z.toRingHom) {x : F} (hx : x ∈ Q.1) :
    PlaceValue P (z x) = PlaceValue Q x := by
  apply placeValue_eq
  have h := fontaineMazurCompatibleSystem₂_value hF hx
  rw [OOpMvB_lt hQ, map_sub, AlgHom.commutes] at h
  exact h

theorem OOpMvB_fin_unit [IsAlgClosed k] (hK : IsFunField k K₁) {x : K₁} (hx : x ≠ 0) :
    {P : HPlace k K₁ | ¬ (x ∈ P.1 ∧ ¬ P.1.valuation x < 1)}.Finite := by
  obtain ⟨D, hD⟩ := fontaineMazurCompatibleSystem₂_div hK hx
  refine D.support.finite_toSet.subset fun P hP => ?_
  simp only [Set.mem_setOf_eq] at hP
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  apply hP
  rw [fontaineMazurCompatibleSystem₂_mem_iff hK hD, fontaineMazurCompatibleSystem₂_lt_iff hK hD, h0]
  omega

theorem OOpMvB_fin_pole [IsAlgClosed k] (hK : IsFunField k K₁) (x : K₁) :
    {P : HPlace k K₁ | x ∉ P.1}.Finite := by
  by_cases hx : x = 0
  · subst hx; simp [ValuationSubring.zero_mem]
  · exact (OOpMvB_fin_unit hK hx).subset fun P hP h => hP h.1

theorem OOpMvB_fin_zero [IsAlgClosed k] (hK : IsFunField k K₁) {x : K₁} (hx : x ≠ 0) :
    {P : HPlace k K₁ | P.1.valuation x < 1}.Finite :=
  (OOpMvB_fin_unit hK hx).subset fun P hP h => h.2 hP

theorem OOpMvB_fiber [IsAlgClosed k] (hK : IsFunField k K₁) {z : F →ₐ[k] K₁}
    {zP : HPlace k K₁ → HPlace k F} (hz : ∀ P, (zP P).1 = P.1.comap z.toRingHom)
    (Q : HPlace k F) : {P | zP P = Q}.Finite := by
  have hne : ∃ y : F, y ∉ Q.1 := by
    by_contra h
    push_neg at h
    exact Q.2.2 (eq_top_iff.2 fun y _ => h y)
  obtain ⟨y, hy⟩ := hne
  have hy0 : y ≠ 0 := fun h => hy (h ▸ Q.1.zero_mem)
  have hv : Q.1.valuation y⁻¹ < 1 := by
    rw [OOpMvB_lt_aux, inv_inv]; exact Or.inr hy
  have hz0 : z y⁻¹ ≠ 0 := by
    rw [map_inv₀]; exact inv_ne_zero ((map_ne_zero_iff _ z.toRingHom.injective).2 hy0)
  refine (OOpMvB_fin_zero hK hz0).subset fun P hP => ?_
  simp only [Set.mem_setOf_eq] at hP ⊢
  subst hP
  exact (OOpMvB_lt (hz P) _).1 hv

theorem OOpMvB_preimage [IsAlgClosed k] (hK : IsFunField k K₁) {z : F →ₐ[k] K₁}
    {zP : HPlace k K₁ → HPlace k F} (hz : ∀ P, (zP P).1 = P.1.comap z.toRingHom)
    {S : Set (HPlace k F)} (hS : S.Finite) : {P | zP P ∈ S}.Finite := by
  have : {P | zP P ∈ S} = ⋃ Q ∈ S, {P | zP P = Q} := by
    ext P; simp
  rw [this]
  exact hS.biUnion fun Q _ => OOpMvB_fiber hK hz Q

theorem OOpMvB_dist [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁)
    {z₁ z₂ : F →ₐ[k] K₁} {zP₁ zP₂ : HPlace k K₁ → HPlace k F}
    (hz₁ : ∀ P, (zP₁ P).1 = P.1.comap z₁.toRingHom) (hz₂ : ∀ P, (zP₂ P).1 = P.1.comap z₂.toRingHom)
    {P₀ : HPlace k K₁} (h0 : zP₁ P₀ ≠ zP₂ P₀) : {P | zP₁ P = zP₂ P}.Finite := by
  have hne : z₁ ≠ z₂ := by
    rintro rfl
    exact h0 (Subtype.ext ((hz₁ P₀).trans (hz₂ P₀).symm))
  obtain ⟨f, hf⟩ := DFunLike.ne_iff.1 hne
  have hx : z₁ f - z₂ f ≠ 0 := sub_ne_zero.2 hf
  refine ((OOpMvB_fin_unit hK hx).union (OOpMvB_fin_pole hK (z₁ f))).subset fun P hP => ?_
  simp only [Set.mem_setOf_eq] at hP
  simp only [Set.mem_union, Set.mem_setOf_eq]
  by_cases hfQ : f ∈ (zP₁ P).1
  · left
    have h1 := (OOpMvB_mem (hz₁ P) f).1 hfQ
    have h2 := (OOpMvB_mem (hz₂ P) f).1 (hP ▸ hfQ)
    have e1 := OOpMvB_ev hF (hz₁ P) hfQ
    have e2 := OOpMvB_ev hF (hz₂ P) (hP ▸ hfQ)
    rw [hP] at e1
    have v := PadicSections.K.PlaceFunctionValue.sub (fontaineMazurCompatibleSystem₂_value hK h1) (fontaineMazurCompatibleSystem₂_value hK h2)
    rw [e1, e2, sub_self] at v
    unfold PadicSections.K.PlaceFunctionValue.Val at v
    rw [map_zero, sub_zero] at v
    exact fun h => h.2 v
  · right
    exact fun h => hfQ ((OOpMvB_mem (hz₁ P) f).2 h)

end G
end PadicSections
