import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DegreesAndAutomorphisms
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.InvolutionAction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.Basic

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem valuation_pos_of_isUnif₁₂ {V : HPlace k F} {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem inL_of_isDivOf_of_add_nonneg₂ {f : F} {E D : HDiv k F} (hE : IsDivOf k F f E)
    (h : ∀ V, 0 ≤ D V + E V) : InL D f := by
  intro V t ht
  rw [hE V t ht]
  exact zpow_le_zpow_right_of_le_one₀ (valuation_pos_of_isUnif₁₂ ht) ht.1.le (by linarith [h V])

theorem add_nonneg_of_isDivOf_of_inL (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t) {f : F} {E D : HDiv k F}
    (hE : IsDivOf k F f E) (h : InL D f) (V : HPlace k F) : 0 ≤ D V + E V := by
  obtain ⟨t, ht⟩ := hU V
  have h1 := h V t ht
  rw [hE V t ht] at h1
  have := (zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_of_isUnif₁₂ ht) ht.1).1 h1
  linarith

theorem inL_sub_mul_of_inL_of_isDivOf {f u : F} {D E : HDiv k F} (hf : InL D f) (hu : IsDivOf k F u E) :
    InL (D - E) (u * f) := by
  intro V t ht
  have h0 := Voc_unif_ne_zero V ht
  rw [map_mul, hu V t ht, Finsupp.sub_apply, show -(D V - E V) = E V + -(D V) by ring,
    zpow_add₀ h0]
  gcongr
  exact hf V t ht

theorem mem_lSp_iff_inL {D : HDiv k F} {f : F} : f ∈ LSp D ↔ InL D f := by
  constructor
  · intro h
    refine Submodule.span_induction (p := fun x _ => InL D x) (fun x hx => hx) ?_ ?_ ?_ h
    · intro V t _
      rw [map_zero]; exact zero_le
    · intro x y _ _ hx hy V t ht
      exact le_trans (Valuation.map_add _ _ _) (max_le (hx V t ht) (hy V t ht))
    · intro c x _ hx V t ht
      rw [Algebra.smul_def, map_mul]
      exact le_trans (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c)))
        (hx V t ht)
  · intro h; exact Submodule.subset_span h

theorem hDiv_push_inv_push (s : ConstantPreservingAut₃ k F) (D : HDiv k F) :
    HDiv.push s.inv (HDiv.push s D) = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  have e : (HPlace.push s.inv ∘ HPlace.push s) = id := funext (HPlace.inv_push s)
  rw [e, Finsupp.mapDomain_id]

theorem isDivOf_algebraMap_mul₂ {f : F} {E : HDiv k F} (hf : IsDivOf k F f E) {c : k} (hc : c ≠ 0) :
    IsDivOf k F (algebraMap k F c * f) E := fun V t ht => by
  rw [map_mul, PadicSections.K.valuation_const_eq_one₆ V hc, one_mul]; exact hf V t ht

theorem exists_eq_algebraMap_of_isDivOf_zero₄ (hL0 : Module.finrank k (LSp (0 : HDiv k F)) = 1) {f : F}
    (hf : IsDivOf k F f 0) : ∃ c : k, f = algebraMap k F c := by
  have h1 : (1 : F) ∈ LSp (0 : HDiv k F) :=
    mem_lSp_iff_inL.2 (inL_of_isDivOf_of_add_nonneg₂ (E := 0) (fun V t _ => by simp) (fun V => by simp))
  have hf' : f ∈ LSp (0 : HDiv k F) := mem_lSp_iff_inL.2 (inL_of_isDivOf_of_add_nonneg₂ hf (fun V => by simp))
  have hne : (⟨1, h1⟩ : LSp (0 : HDiv k F)) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hL0 ⟨f, hf'⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul, Algebra.smul_def, mul_one] at this
  exact this.symm

theorem exists_eq_algebraMap_mul_of_isDivOf (hL0 : Module.finrank k (LSp (0 : HDiv k F)) = 1) {f h : F} {E : HDiv k F}
    (hf0 : f ≠ 0) (hf : IsDivOf k F f E) (hh : IsDivOf k F h E) :
    ∃ c : k, h = algebraMap k F c * f := by
  have e := PadicSections.K.HyperellipticPrincipalDivisors.div_mul hh (PadicSections.K.HyperellipticPrincipalDivisors.div_inv hf)
  rw [add_neg_cancel] at e
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_isDivOf_zero₄ hL0 e
  exact ⟨c, by rw [← hc, mul_assoc, inv_mul_cancel₀ hf0, mul_one]⟩

end O
end PadicSections
