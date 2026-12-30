import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace PlaceValueExistence

open FunctionFieldLFunctionRoots₂

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem val_const (x : B.HPlace k L) (c : k) (hc : c ≠ 0) : x.1.valuation (algebraMap k L c) = 1 := by
  have h1 : algebraMap k L c ∈ x.1 := x.2.1 c
  have h2 : (algebraMap k L c)⁻¹ ∈ x.1 := by rw [← map_inv₀]; exact x.2.1 c⁻¹
  have hne : algebraMap k L c ≠ 0 := by simpa using hc
  have a := (x.1.valuation_le_one_iff _).2 h1
  have b := (x.1.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at b
  have hv : x.1.valuation (algebraMap k L c) ≠ 0 := by simpa using hne
  exact le_antisymm a (by
    by_contra hlt
    push Not at hlt
    have := one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hv, hlt⟩
    exact absurd b (not_le.mpr this))

theorem vl_eq_of_valuation_sub_lt_one (x : B.HPlace k L) (f : L) (a : k) (ha : x.1.valuation (f - algebraMap k L a) < 1) :
    vl x f = a := by
  have hs : x.1.valuation (f - algebraMap k L (vl x f)) < 1 := Classical.epsilon_spec (p := fun a =>
    x.1.valuation (f - algebraMap k L a) < 1) ⟨a, ha⟩
  by_contra hne
  have hd : algebraMap k L (a - vl x f) = (f - algebraMap k L (vl x f)) - (f - algebraMap k L a) := by
    rw [map_sub]; ring
  have h1 := val_const x (a - vl x f) (sub_ne_zero.mpr (Ne.symm hne))
  rw [hd] at h1
  have := lt_of_le_of_lt (x.1.valuation.map_sub _ _) (max_lt hs ha)
  rw [h1] at this
  exact lt_irrefl _ this

theorem placeValue_mul₆ (x : B.HPlace k L) (f g : L) (a b : k) (ha : x.1.valuation (f - algebraMap k L a) < 1)
    (hb : x.1.valuation (g - algebraMap k L b) < 1) : vl x (f * g) = vl x f * vl x g := by
  rw [vl_eq_of_valuation_sub_lt_one x f a ha, vl_eq_of_valuation_sub_lt_one x g b hb]
  apply vl_eq_of_valuation_sub_lt_one
  have e : f * g - algebraMap k L (a * b) =
      (f - algebraMap k L a) * (g - algebraMap k L b) + algebraMap k L a * (g - algebraMap k L b) +
        algebraMap k L b * (f - algebraMap k L a) := by rw [map_mul]; ring
  rw [e]
  have hca : ∀ c : k, x.1.valuation (algebraMap k L c) ≤ 1 := fun c =>
    (x.1.valuation_le_one_iff _).2 (x.2.1 c)
  refine lt_of_le_of_lt (x.1.valuation.map_add _ _) (max_lt (lt_of_le_of_lt (x.1.valuation.map_add _ _)
    (max_lt ?_ ?_)) ?_)
  · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le ha hb.le
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hca a)) hb
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hca b)) ha

theorem exists_valuation_sub_lt_one_of_deg_one (x : B.HPlace k L) (hx : x.deg = 1) (f : L) (hf : f ∈ x.1) :
    ∃ a : k, x.1.valuation (f - algebraMap k L a) < 1 := by
  unfold B.HPlace.deg at hx
  set Q := x.ring ⧸ (x.max).comap x.ring.subtype
  have h1 : (Submodule.Quotient.mk (⟨1, x.1.one_mem⟩ : x.ring) : Q) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    show ¬ x.1.valuation 1 < 1
    simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).mp hx
    (Submodule.Quotient.mk (⟨f, hf⟩ : x.ring))
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero] at hc
  have : x.1.valuation (algebraMap k L c - f) < 1 := by
    have h := hc
    simp only [Submodule.mem_comap, Submodule.coe_subtype] at h
    have e : ((c • (⟨1, x.1.one_mem⟩ : x.ring) - ⟨f, hf⟩ : x.ring) : L) = algebraMap k L c - f := by
      simp [Algebra.smul_def]
    rw [e] at h
    exact h
  rwa [← neg_sub, Valuation.map_neg]

end PlaceValueExistence
end G
end PadicSections
