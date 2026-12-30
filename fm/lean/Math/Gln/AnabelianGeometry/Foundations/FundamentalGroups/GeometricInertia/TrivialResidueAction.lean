import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.RootsOfUnityConstant
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.Cover
import Gln.AnabelianGeometry.Foundations.Curves.OpenSubgroupField.DivisorProperties
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricInertia.ConjugateInertia

noncomputable section
namespace PadicSections
namespace G
open B

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}

theorem glGeoA5_layer (a : M ka K l) :
    ∃ H : Subgroup (Gal ka K l), IsOpenSub H ∧ a ∈ FixedFieldInfDelta H := by
  have hT : IsOpenSub (⊤ : Subgroup (Gal ka K l)) := by
    show IsOpen ((⊤ : Subgroup (Gal ka K l)) : Set (Gal ka K l))
    rw [Subgroup.coe_top]; exact isOpen_univ
  obtain ⟨H, hH, -, -, hfix⟩ := tCoverLeaf ka K l ⊤ hT {a}
  refine ⟨H, hH, ?_⟩
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  exact hfix a (Finset.mem_singleton_self a) g hg.1

theorem glGeoA5_stab_lt (g : Gal ka K l) (W : ValuationSubring (M ka K l))
    (hgW : ∀ b, g b ∈ W ↔ b ∈ W) (e : M ka K l) (he : W.valuation e < 1) :
    W.valuation (g e) < 1 := by
  rw [glGeoA1_lt_iff] at he ⊢
  refine ⟨(hgW e).2 he.1, fun h0 hi => ?_⟩
  have h0' : e ≠ 0 := fun h => h0 (by rw [h, map_zero])
  apply he.2 h0'
  rw [← hgW, map_inv₀]
  exact hi

theorem glGeoA5_res (hK : IsFunField ka K) (g : Gal ka K l) (hg : g ∈ Delta ka K l)
    (W : ValuationSubring (M ka K l)) (hW : W ≠ ⊤) (hgW : ∀ b, g b ∈ W ↔ b ∈ W)
    (a : M ka K l) (ha : a ∈ W) : W.valuation (g a - a) < 1 := by
  obtain ⟨H, hH, haH⟩ := glGeoA5_layer (ka := ka) (K := K) (l := l) a
  let _ := FixedFieldConstantsAlgebra H
  obtain ⟨hac, hF, hk⟩ := aRes5H2_lev ka K l hK H hH
  have hx : restrictValuationSubring (FixedFieldInfDelta H) W ≠ ⊤ := fun h => hW (((tResLeaf ka K l hK H hH).1 W).1 h)
  let P : HPlace (AkM ka K l) (FixedFieldInfDelta H) := ⟨restrictValuationSubring (FixedFieldInfDelta H) W, hk _, hx⟩
  have hd : P.deg = 1 := (tGenLeaf (AkM ka K l) (FixedFieldInfDelta H) hac hF hk).deg_one P
  obtain ⟨c, hc⟩ := degreeOnePlace_res P hd ⟨a, haH⟩ ha
  set c' : FixedFieldInfDelta H := algebraMap (AkM ka K l) (FixedFieldInfDelta H) c with hc'
  have hlt : W.valuation (a - (c' : M ka K l)) < 1 := by
    have := (aRes5H1_lt (FixedFieldInfDelta H) W (⟨a, haH⟩ - c')).1 hc
    simpa using this
  have hgc : g (c' : M ka K l) = c' := by
    have hm : (c' : M ka K l) ∈ AkM ka K l := c.2
    exact hg _ ((tAkLeaf ka K l _).1 hm)
  have h2 := glGeoA5_stab_lt g W hgW _ hlt
  rw [map_sub, hgc] at h2
  have : g a - a = (g a - (c' : M ka K l)) - (a - c') := by ring
  rw [this]
  exact lt_of_le_of_lt (W.valuation.map_sub _ _) (max_lt h2 hlt)

end G
end PadicSections

end
