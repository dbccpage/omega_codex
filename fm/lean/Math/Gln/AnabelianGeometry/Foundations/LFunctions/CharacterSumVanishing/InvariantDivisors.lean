import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.InterpolationMap
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.InterpolationProperties

noncomputable section

namespace PadicSections
namespace G
namespace TwistRelation

open B V Function FiniteOrbitPeriodicity ResidueTwist

variable {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] (X : FrobeniusTwistData₂ kb F)

attribute [local instance] Classical.propDecidable

def InvariantEffectiveDivisors (N : ℤ) : Set (HDiv kb F) :=
  {Δ | 0 ≤ Δ ∧ HDiv.push X.s Δ = Δ ∧ (∀ V ∈ X.T, Δ V = 0) ∧ HDiv.deg Δ = N}

def Rel (Δ Δ' : HDiv kb F) : Prop :=
  ∃ f : F, f ≠ 0 ∧ X.s.σ f = f ∧ IsDivOf kb F f (Δ' - Δ)

theorem rel_refl (Δ : HDiv kb F) : Rel X Δ Δ :=
  ⟨1, one_ne_zero, map_one _, fun V t _ => by simp⟩

theorem rel_symm {Δ Δ' : HDiv kb F} (h : Rel X Δ Δ') : Rel X Δ' Δ := by
  obtain ⟨f, hf0, hfs, hfD⟩ := h
  refine ⟨f⁻¹, inv_ne_zero hf0, by rw [map_inv₀, hfs], ?_⟩
  have := isDivOf_inv_neg₂ hfD
  rwa [neg_sub] at this

theorem rel_trans {Δ Δ' Δ'' : HDiv kb F} (h : Rel X Δ Δ') (h' : Rel X Δ' Δ'') : Rel X Δ Δ'' := by
  obtain ⟨f, hf0, hfs, hfD⟩ := h
  obtain ⟨f', hf0', hfs', hfD'⟩ := h'
  refine ⟨f * f', mul_ne_zero hf0 hf0', by rw [map_mul, hfs, hfs'], ?_⟩
  have := isDivOf_mul_add₄ hfD hfD'
  rwa [show Δ' - Δ + (Δ'' - Δ') = Δ'' - Δ by abel] at this

def setoidE (N : ℤ) : Setoid (InvariantEffectiveDivisors X N) where
  r a b := Rel X a.1 b.1
  iseqv := ⟨fun a => rel_refl X a.1, fun h => rel_symm X h, fun h h' => rel_trans X h h'⟩

def invariantDivisorRep (N : ℤ) (Δ : HDiv kb F) : HDiv kb F :=
  if h : Δ ∈ InvariantEffectiveDivisors X N then (@Quotient.out _ (setoidE X N) (@Quotient.mk _ (setoidE X N) ⟨Δ, h⟩)).1
  else Δ

theorem invariantDivisorRep_mem {N : ℤ} {Δ : HDiv kb F} (h : Δ ∈ InvariantEffectiveDivisors X N) : invariantDivisorRep X N Δ ∈ InvariantEffectiveDivisors X N := by
  unfold invariantDivisorRep; rw [dif_pos h]; exact Subtype.property _

theorem invariantDivisorRep_rel {N : ℤ} {Δ : HDiv kb F} (h : Δ ∈ InvariantEffectiveDivisors X N) : Rel X (invariantDivisorRep X N Δ) Δ := by
  unfold invariantDivisorRep; rw [dif_pos h]
  exact @Quotient.mk_out _ (setoidE X N) ⟨Δ, h⟩

theorem invariantDivisorRep_eq_of_rel {N : ℤ} {Δ Δ' : HDiv kb F} (h : Δ ∈ InvariantEffectiveDivisors X N) (h' : Δ' ∈ InvariantEffectiveDivisors X N)
    (hr : Rel X Δ Δ') : invariantDivisorRep X N Δ = invariantDivisorRep X N Δ' := by
  unfold invariantDivisorRep; rw [dif_pos h, dif_pos h']
  congr 2
  exact @Quotient.sound _ (setoidE X N) ⟨Δ, h⟩ ⟨Δ', h'⟩ hr

theorem invariantDivisorRep_idem {N : ℤ} {Δ : HDiv kb F} (h : Δ ∈ InvariantEffectiveDivisors X N) :
    invariantDivisorRep X N (invariantDivisorRep X N Δ) = invariantDivisorRep X N Δ :=
  invariantDivisorRep_eq_of_rel X (invariantDivisorRep_mem X h) h (invariantDivisorRep_rel X h)

def divOf (f : F) : HDiv kb F :=
  if h : ∃ D : HDiv kb F, IsDivOf kb F f D then Classical.choose h else 0

include X in
theorem divOf_spec {f : F} (hf : f ≠ 0) : IsDivOf kb F f (divOf (kb := kb) f) := by
  obtain ⟨-, -, hdiv, -, -, -, -⟩ := CBaseT_base kb F X.fin
  have h := hdiv f hf
  unfold divOf; rw [dif_pos h]; exact Classical.choose_spec h

include X in
theorem fixed_div_push {f : F} (hfs : X.s.σ f = f) {D : HDiv kb F} (hD : IsDivOf kb F f D) :
    HDiv.push X.s D = D := by
  obtain ⟨-, hu, -, -, -, -, -⟩ := CBaseT_base kb F X.fin
  have h := isDivOf_push₆ X.s hD
  rw [hfs] at h
  exact ResidueValueDivisor.div_unique hu h hD

include X in
theorem div_zero_of_unit {f : F} {D : HDiv kb F} (hD : IsDivOf kb F f D) {W : HPlace kb F}
    (hW : W.1.valuation f = 1) : D W = 0 := by
  obtain ⟨-, hu, -, -, -, -, -⟩ := CBaseT_base kb F X.fin
  obtain ⟨t, ht⟩ := hu W
  have h := hD W t ht
  rw [hW] at h
  exact (ResidueValueDivisor.zpow_unif_inj ht (h.symm.trans (zpow_zero _).symm))

include X in
theorem deg_eq_zero_of_isDivOf₆ {f : F} (hf : f ≠ 0) {D : HDiv kb F} (hD : IsDivOf kb F f D) :
    HDiv.deg D = 0 :=
  principal_degree_zero_of_riemannRoch CBaseT_base K.riemannRoch_by_repartitions kb F X.fin D ⟨f, hf, hD⟩

theorem good_add_mem {N : ℤ} {D0 : HDiv kb F} (hD0 : D0 ∈ InvariantEffectiveDivisors X N) {f : F} (hf : Good X D0 f)
    {D : HDiv kb F} (hD : IsDivOf kb F f D) : D0 + D ∈ InvariantEffectiveDivisors X N := by
  obtain ⟨-, hu, -, -, -, -, -⟩ := CBaseT_base kb F X.fin
  obtain ⟨h0, hp, hT, hdeg⟩ := hD0
  have hle := (ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hD D0).1 hf.2.2.1
  refine ⟨fun V => ?_, ?_, fun V hV => ?_, ?_⟩
  · have := hle V; simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]; omega
  · rw [map_add, hp, fixed_div_push X hf.2.1 hD]
  · rw [Finsupp.add_apply, hT V hV, div_zero_of_unit X hD (hf.2.2.2 V hV), add_zero]
  · rw [RiemannRochInterpolation.deg_add, hdeg, deg_eq_zero_of_isDivOf₆ X hf.1 hD, add_zero]

theorem rel_good {N : ℤ} {D0 Δ : HDiv kb F} (hD0 : D0 ∈ InvariantEffectiveDivisors X N) (hΔ : Δ ∈ InvariantEffectiveDivisors X N) {f : F}
    (hf0 : f ≠ 0) (hfs : X.s.σ f = f) (hfD : IsDivOf kb F f (Δ - D0)) : Good X D0 f := by
  obtain ⟨-, hu, -, -, -, -, -⟩ := CBaseT_base kb F X.fin
  refine ⟨hf0, hfs, (ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hfD D0).2 fun V => ?_, fun W hW => ?_⟩
  · have := hΔ.1 V
    simp only [Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    omega
  · exact valuation_eq_one_of_isDivOf_apply_zero hu hfD (by rw [Finsupp.sub_apply, hΔ.2.2.1 W hW, hD0.2.2.1 W hW, sub_zero])

end TwistRelation
end G
end PadicSections
