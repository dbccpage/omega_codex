import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosAndSubfield
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.IntegralClosureCentre

universe u

namespace PadicSections
namespace O
open PadicSections.B Polynomial

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

def AdjoinRegularAtZero (f : F) (W : HPlace k F) : Subring F :=
  W.1.toSubring ⊓ (algebraMap (IntermediateField.adjoin k ({f} : Set F)) F).range

theorem mem_adjoin_of_mem_adjoinRegularAtZero {f : F} {W : HPlace k F} {x : F} (ha : x ∈ AdjoinRegularAtZero f W) :
    x ∈ IntermediateField.adjoin k ({f} : Set F) := by
  obtain ⟨κ, hκ⟩ := (Subring.mem_inf.1 ha).2
  rw [← hκ]; exact κ.2

theorem adjoinRegularAtZero_le_place {f : F} (hf0 : f ≠ 0) {W V : HPlace k F} (hW : W.1.valuation f < 1)
    (hV : V.1.valuation f < 1) : AdjoinRegularAtZero f W ≤ V.1.toSubring := fun a ha =>
  mem_place_of_mem_adjoin_of_zeros hf0 W V hW hV (mem_adjoin_of_mem_adjoinRegularAtZero ha) (Subring.mem_inf.1 ha).1

theorem integralClosure_mem_place {f : F} (hf0 : f ≠ 0) {W V : HPlace k F} (hW : W.1.valuation f < 1)
    (hV : V.1.valuation f < 1) (b : integralClosure (AdjoinRegularAtZero f W) F) : (b : F) ∈ V.1 :=
  PadicSections.K.IntegralClosureLeadingCoeff.intCl_le _ V.1 (adjoinRegularAtZero_le_place hf0 hW hV) b b.2

def ZeroCentreIdeal {f : F} (hf0 : f ≠ 0) {W V : HPlace k F} (hW : W.1.valuation f < 1)
    (hV : V.1.valuation f < 1) : Ideal (integralClosure (AdjoinRegularAtZero f W) F) where
  carrier := {b | V.1.valuation (b : F) < 1}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, AddMemClass.coe_add] at *
    exact lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ha hb)
  smul_mem' := fun c b hb => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, MulMemClass.coe_mul, map_mul] at *
    have hc := (V.1.valuation_le_one_iff _).2 (integralClosure_mem_place hf0 hW hV c)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hb

theorem mem_zeroCentreIdeal {f : F} (hf0 : f ≠ 0) {W V : HPlace k F} (hW : W.1.valuation f < 1)
    (hV : V.1.valuation f < 1) (b : integralClosure (AdjoinRegularAtZero f W) F) :
    b ∈ ZeroCentreIdeal hf0 hW hV ↔ V.1.valuation (b : F) < 1 := Iff.rfl

theorem zeroCentreIdeal_isPrime {f : F} (hf0 : f ≠ 0) {W V : HPlace k F} (hW : W.1.valuation f < 1)
    (hV : V.1.valuation f < 1) : (ZeroCentreIdeal hf0 hW hV).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_zeroCentreIdeal]; simp
  · intro a b hab
    change V.1.valuation ((a * b : integralClosure _ F) : F) < 1 at hab
    change V.1.valuation (a : F) < 1 ∨ V.1.valuation (b : F) < 1
    simp only [MulMemClass.coe_mul, map_mul] at hab
    have ha := (V.1.valuation_le_one_iff _).2 (integralClosure_mem_place hf0 hW hV a)
    have hb := (V.1.valuation_le_one_iff _).2 (integralClosure_mem_place hf0 hW hV b)
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    have h1 := le_antisymm ha h.1
    have h2 := le_antisymm hb h.2
    rw [h1, h2, one_mul] at hab
    exact lt_irrefl _ hab

end
end O
end PadicSections

namespace PadicSections
namespace O
open PadicSections.B Polynomial

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem zeroCentreIdeal_isMaximal {f : F} (hf0 : f ≠ 0) {W V : HPlace k F} (hW : W.1.valuation f < 1)
    (hV : V.1.valuation f < 1) : (ZeroCentreIdeal hf0 hW hV).IsMaximal := by
  have := zeroCentreIdeal_isPrime hf0 hW hV
  apply CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := AdjoinRegularAtZero f W)
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, fun J x _ hx hxJ => ?_⟩
  · rw [Ideal.mem_comap, mem_zeroCentreIdeal]; simp
  · rw [Ideal.mem_comap, mem_zeroCentreIdeal] at hx
    have hxF : ((algebraMap (AdjoinRegularAtZero f W) (integralClosure (AdjoinRegularAtZero f W) F) x :
        integralClosure (AdjoinRegularAtZero f W) F) : F) = (x : F) := rfl
    rw [hxF, not_lt] at hx
    have hxV : (x : F) ∈ V.1 := adjoinRegularAtZero_le_place hf0 hW hV x.2
    have h1 : V.1.valuation (x : F) = 1 := le_antisymm ((V.1.valuation_le_one_iff _).2 hxV) hx
    have hx0 : (x : F) ≠ 0 := by
      intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
    have hinvV : (x : F)⁻¹ ∈ V.1 := by
      rw [← V.1.valuation_le_one_iff, map_inv₀, h1, inv_one]
    have hinvK : (x : F)⁻¹ ∈ IntermediateField.adjoin k ({f} : Set F) :=
      inv_mem (mem_adjoin_of_mem_adjoinRegularAtZero x.2)
    have hinvW : (x : F)⁻¹ ∈ W.1 := mem_place_of_mem_adjoin_of_zeros hf0 V W hV hW hinvK hinvV
    have hinvA : (x : F)⁻¹ ∈ AdjoinRegularAtZero f W :=
      Subring.mem_inf.2 ⟨hinvW, ⟨⟨_, hinvK⟩, rfl⟩⟩
    have e : (⟨(x : F)⁻¹, hinvA⟩ : AdjoinRegularAtZero f W) * x = 1 :=
      Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← e]; exact J.mul_mem_left _ hxJ

theorem mem_place_of_zeroCentreIdeal_eq {f : F} (hf0 : f ≠ 0)
    [Algebra.IsAlgebraic (IntermediateField.adjoin k ({f} : Set F)) F]
    {W X Y : HPlace k F} (hW : W.1.valuation f < 1) (hX : X.1.valuation f < 1)
    (hY : Y.1.valuation f < 1) (h : ZeroCentreIdeal hf0 hW hX = ZeroCentreIdeal hf0 hW hY) (x : F)
    (hx : x ∈ X.1) : x ∈ Y.1 := by
  refine PadicSections.K.IntegralClosureLeadingCoeff.eqW (IntermediateField.adjoin k ({f} : Set F)) (AdjoinRegularAtZero f W) X.1 Y.1
    (fun b hb => SetLike.ext_iff.1 h ⟨b, hb⟩) (fun κ hκ => ?_) x hx
  exact Subring.mem_inf.2 ⟨mem_place_of_mem_adjoin_of_zeros hf0 Y W hY hW κ.2 hκ, ⟨κ, rfl⟩⟩

theorem eq_of_zeroCentreIdeal_eq {f : F} (hf0 : f ≠ 0)
    [Algebra.IsAlgebraic (IntermediateField.adjoin k ({f} : Set F)) F]
    {W X Y : HPlace k F} (hW : W.1.valuation f < 1) (hX : X.1.valuation f < 1)
    (hY : Y.1.valuation f < 1) (h : ZeroCentreIdeal hf0 hW hX = ZeroCentreIdeal hf0 hW hY) :
    X = Y := by
  apply Subtype.ext
  apply SetLike.ext
  intro x
  exact ⟨mem_place_of_zeroCentreIdeal_eq hf0 hW hX hY h x, mem_place_of_zeroCentreIdeal_eq hf0 hW hY hX h.symm x⟩

end
end O
end PadicSections
