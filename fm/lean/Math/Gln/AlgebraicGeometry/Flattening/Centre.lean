import Gln.AlgebraicGeometry.Flattening.Extension.Part01

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory.Centre

variable {S : Scheme.{u}}

theorem sub_iff (I : S.IdealSheafData) (U : S.Opens) :
    (I.support : Set S) ⊆ (U : Set S)ᶜ ↔ ∀ V : S.affineOpens, V.1 ≤ U → I.ideal V = ⊤ := by
  constructor
  · intro h V hV
    rw [← Ideal.span_eq (I.ideal V), ← V.2.self_le_iSup_basicOpen_iff]
    intro x hx
    have : x ∉ I.support := fun h' => h h' (hV hx)
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff] at this
    push Not at this
    obtain ⟨f, hf, hxf⟩ := this
    exact Opens.mem_iSup.2 ⟨⟨f, hf⟩, hxf⟩
  · intro h x hx hU
    obtain ⟨V, hxV, hV⟩ := Ext.shrink (W := U) hU
    have := (Scheme.IdealSheafData.mem_support_iff_of_mem hxV).1 hx
    rw [h V hV, Scheme.mem_zeroLocus_iff] at this
    exact this 1 trivial (by rwa [Scheme.basicOpen_of_isUnit _ isUnit_one])

end FlatteningTheory.Centre

namespace FlatteningTheory

theorem rowCentre : RowCentre.{u} := by
  intro S _ _ U hU
  have loc : ∀ P : S.IdealSheafData, (∀ V : S.affineOpens, V.1 ≤ U → P.ideal V = ⊤) →
      ∀ x ∈ U, ∃ V : S.affineOpens, x ∈ V.1 ∧ (P.ideal V).FG := fun P hP x hx => by
    obtain ⟨V, hxV, hV⟩ := Ext.shrink hx
    exact ⟨V, hxV, (hP V hV).symm ▸ Ideal.fg_top _⟩
  constructor
  · have h0 := Scheme.IdealSheafData.coe_support_vanishingIdeal (X := S) U.compl
    have h1 := (Centre.sub_iff _ U).1 h0.le
    obtain ⟨K, hK, hle, he⟩ := rowExt S _ U hU (loc _ h1)
    exact ⟨K, hK, ((Centre.sub_iff _ U).2 fun V hV => (he V hV).trans (h1 V hV)).antisymm
      (h0.ge.trans (Scheme.IdealSheafData.support_antitone hle))⟩
  · rintro I hI V J hJ ⟨k, hk⟩
    obtain ⟨P, hPV, hP⟩ := Ext.push V J
    have h1 : ∀ V' : S.affineOpens, V'.1 ≤ U → P.ideal V' = ⊤ := fun V' hV' => by
      have := hP (I ^ k) V' fun x _ hx => ⟨V, hx, by
        rwa [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, hPV]⟩
      rwa [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, (Centre.sub_iff I U).1 hI.le V' hV',
        Ideal.top_pow, top_le_iff] at this
    obtain ⟨K, hK, -, he⟩ := rowExt S P (V.1 ⊔ U) (V.2.isCompact.union hU) fun x hx =>
      (Opens.mem_sup.1 hx).elim (fun h => ⟨V, h, hPV.symm ▸ hJ⟩) (loc P h1 x)
    exact ⟨K, hK, (he V le_sup_left).trans hPV,
      (Centre.sub_iff _ U).2 fun V' hV' => (he V' (hV'.trans le_sup_right)).trans (h1 V' hV')⟩

end FlatteningTheory
