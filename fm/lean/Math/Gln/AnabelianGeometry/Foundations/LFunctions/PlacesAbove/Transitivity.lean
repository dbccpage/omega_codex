import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.LocalUnitCondition
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.ContractionProper

noncomputable section

namespace PadicSections
namespace G
namespace GaloisActionOnPlaces₄

variable {K : Type} [Field K]

theorem act_mul (a b : HE.GK K) (u : ValuationSubring (HE.Cl K)) :
    HE.act (a * b) u = HE.act a (HE.act b u) := by
  ext z
  simp only [HE.act, ValuationSubring.mem_comap]
  rfl

theorem act_self (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) (hg : ∀ a, g a ∈ u ↔ a ∈ u) :
    HE.act g u = u := by
  ext z
  simp only [HE.act, ValuationSubring.mem_comap]
  have := hg (g.symm z)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem act_pow (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) (hg : ∀ a, g a ∈ u ↔ a ∈ u) (n : ℕ) :
    HE.act (g ^ n) u = u := by
  induction n with
  | zero => ext z; simp only [pow_zero, HE.act, ValuationSubring.mem_comap]; exact Iff.rfl
  | succ n ih => rw [pow_succ, act_mul, act_self g u hg, ih]

theorem below_act (σ : HE.GK K) (u : ValuationSubring (HE.Cl K)) :
    HE.below (HE.act σ u) = HE.below u := by
  ext a
  simp only [HE.below, HE.act, ValuationSubring.mem_comap]
  change σ.symm (algebraMap K (HE.Cl K) a) ∈ u ↔ _
  rw [AlgEquiv.commutes]

theorem comap_act_fix (M : IntermediateField K (HE.Cl K)) (h : HE.GK K) (hh : ∀ a ∈ M, h a = a)
    (w : ValuationSubring (HE.Cl K)) :
    (HE.act h w).comap (algebraMap M (HE.Cl K)) = w.comap (algebraMap M (HE.Cl K)) := by
  ext z
  simp only [HE.act, ValuationSubring.mem_comap]
  change h.symm (z : HE.Cl K) ∈ w ↔ (z : HE.Cl K) ∈ w
  have : h.symm (z : HE.Cl K) = z := by
    rw [AlgEquiv.symm_apply_eq]; exact (hh z z.2).symm
  rw [this]

theorem const_mem {F : Type} [Field F] (ka' : Subfield F) [Finite ka'] (w : ValuationSubring F)
    (c : ka') : (c : F) ∈ w := by
  let _ : Fintype ka' := Fintype.ofFinite ka'
  have hx : (c : F) ^ Fintype.card ka' = c := by
    rw [← SubmonoidClass.coe_pow, FiniteField.pow_card]
  by_contra hxs
  rw [← w.valuation_le_one_iff, not_le] at hxs
  have h2 : 1 < Fintype.card ka' := Fintype.one_lt_card
  have := lt_self_pow₀ hxs h2
  rw [← map_pow, hx] at this
  exact lt_irrefl _ this

theorem comap_comap_below (M : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) :
    (w.comap (algebraMap M (HE.Cl K))).comap (algebraMap K M) = HE.below w := by
  rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]; rfl

def IntermediatePlaceBelow {ka : Type} [Field ka] [Algebra ka K] (M : IntermediateField K (HE.Cl K)) (ka' : Subfield M)
    [Finite ka'] (x : B.HPlace ka K) (w : ValuationSubring (HE.Cl K)) (hw : HE.below w = x.1) :
    B.HPlace ka' M :=
  ⟨w.comap (algebraMap M (HE.Cl K)), fun c => const_mem ka' _ c, by
    intro h
    apply x.2.2
    rw [← hw, ← comap_comap_below M w, h]
    ext z; simp⟩

theorem Yp_val_eq_comap {ka : Type} [Field ka] [Algebra ka K] (M : IntermediateField K (HE.Cl K)) (ka' : Subfield M)
    [Finite ka'] (x : B.HPlace ka K) (w : ValuationSubring (HE.Cl K)) (hw : HE.below w = x.1) :
    (IntermediatePlaceBelow M ka' x w hw).1 = w.comap (algebraMap M (HE.Cl K)) := rfl

theorem placeLiesOver_Yp {ka : Type} [Field ka] [Algebra ka K] (H : Subgroup (HE.GK K)) (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H))
    [Finite ka'] (x : B.HPlace ka K) (w : ValuationSubring (HE.Cl K)) (hw : HE.below w = x.1) :
    FunctionFieldLFunctionRoots.placeLiesOver₃ x (IntermediatePlaceBelow (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ka' x w hw) := by
  unfold FunctionFieldLFunctionRoots.placeLiesOver₃
  rw [Yp_val_eq_comap, comap_comap_below, hw]

theorem exists_eq_comap_act_Kp {ka : Type} [Field ka] [Algebra ka K] (H : Subgroup (HE.GK K))
    (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) [Finite ka'] (x : B.HPlace ka K) (u : ValuationSubring (HE.Cl K))
    (hu : HE.below u = x.1) (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) (hy : FunctionFieldLFunctionRoots.placeLiesOver₃ x y) :
    ∃ σ : HE.GK K, y.1 = (HE.act σ u).comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K)) := by
  obtain ⟨w, hw⟩ := exists_valuationSubring_comap_eq₇ (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K)) y.1
  have hb : HE.below u = HE.below w := by
    rw [hu, ← comap_comap_below, hw]; exact hy.symm
  obtain ⟨σ, hσ⟩ := InfinitelyManyPlacesLemmas.conj u w hb
  exact ⟨σ, by rw [hσ, hw]⟩

end GaloisActionOnPlaces₄
end G
end PadicSections
