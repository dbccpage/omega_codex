import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Statement

noncomputable section

namespace PadicSections
namespace G

def TwoPlaceDivisorOfFrobenius : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → B.IsFunField k F →
    ∀ (q : ℕ) (s : B.ConstantPreservingAut₃ k F), (∃ d : ℕ, 1 ≤ d ∧ q = ringChar k ^ d) →
      (∀ c : k, s.σ (algebraMap k F c) = algebraMap k F c ^ q) →
      (∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) →
    ∀ w w' : B.HPlace k F, w ≠ w' → ∃ f : F, f ≠ 0 ∧ w.1.valuation f < 1 ∧
      ∀ V : B.HPlace k F, V ≠ w → V ≠ w' → V.1.valuation f = 1

def FiniteExtensionHasFrobenius : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L₁ : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))),
    HE.kz p ≤ L₁ → 0 < (HE.kz p).relfinrank L₁ →
    ∀ hL : ClosureConstantField (K := RatFunc (ZMod p)) p ≤ L₁.toSubfield,
      letI := SubfieldInclusionAlgebra hL
      IsAlgClosed (ClosureConstantField (K := RatFunc (ZMod p)) p) ∧
      B.IsFunField (ClosureConstantField (K := RatFunc (ZMod p)) p) L₁.toSubfield ∧
      ∃ (q : ℕ) (s : B.ConstantPreservingAut₃ (ClosureConstantField (K := RatFunc (ZMod p)) p) L₁.toSubfield),
        (∃ d : ℕ, 1 ≤ d ∧ q = ringChar (ClosureConstantField (K := RatFunc (ZMod p)) p) ^ d) ∧
        (∀ c : ClosureConstantField (K := RatFunc (ZMod p)) p,
          s.σ (algebraMap (ClosureConstantField (K := RatFunc (ZMod p)) p) L₁.toSubfield c) =
            algebraMap (ClosureConstantField (K := RatFunc (ZMod p)) p) L₁.toSubfield c ^ q) ∧
        ∀ x : L₁.toSubfield, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite

private theorem mem_valuationSubring_of_pow_eq_self₄ {K : Type} [Field K] (A : ValuationSubring K) {x : K} {n : ℕ}
    (hn : 2 ≤ n) (h : x ^ n = x) : x ∈ A := by
  rw [← A.valuation_le_one_iff]
  by_contra hlt
  push Not at hlt
  have h1 : A.valuation x ^ 1 < A.valuation x ^ n := pow_lt_pow_right₀ hlt (by omega)
  rw [pow_one, ← map_pow, h] at h1
  exact lt_irrefl _ h1

private theorem of_mem_closureConstantField (p : ℕ) [Fact p.Prime] (c : HE.Cl (RatFunc (ZMod p)))
    (hc : c ∈ ClosureConstantField (K := RatFunc (ZMod p)) p) : c ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  rw [closureConstantField_eq_algebraicClosure (Fact.out : p.Prime)] at hc
  exact (mem_kSet_iff_isAlgebraic (Fact.out : p.Prime) c).2 (mem_algebraicClosure_iff.1 hc)

theorem two_point_divisor_function_of (hF : TwoPlaceDivisorOfFrobenius) (hS : FiniteExtensionHasFrobenius) : PicardTwoPointDivisorFunction := by
  intro p _ L₁ hkz hfin w w' hw hw' hne
  have hL : ClosureConstantField (K := RatFunc (ZMod p)) p ≤ L₁.toSubfield :=
    Subfield.closure_le.mpr fun x hx => hkz (IntermediateField.subset_adjoin _ _ hx)
  let := SubfieldInclusionAlgebra hL
  obtain ⟨hac, hfun, q, s, hq, hs, ho⟩ := hS p L₁ hkz hfin hL
  have hp2 : ∀ n : ℕ, 1 ≤ n → 2 ≤ p ^ n := fun n hn =>
    le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hkin : ∀ (V : ValuationSubring L₁.toSubfield) (x : L₁.toSubfield),
      (x : HE.Cl (RatFunc (ZMod p))) ∈ HE.kSet (K := RatFunc (ZMod p)) p → x ∈ V := by
    rintro V x ⟨n, hn, hxn⟩
    exact mem_valuationSubring_of_pow_eq_self₄ V (hp2 n hn) (Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hxn))
  have hkb : ∀ (V : ValuationSubring L₁.toSubfield) (c : ClosureConstantField (K := RatFunc (ZMod p)) p),
      algebraMap (ClosureConstantField (K := RatFunc (ZMod p)) p) L₁.toSubfield c ∈ V := fun V c =>
    hkin V _ (of_mem_closureConstantField p _ c.2)
  let toP : ∀ V : ValuationSubring L₁.toSubfield, V ≠ ⊤ →
      B.HPlace (ClosureConstantField (K := RatFunc (ZMod p)) p) L₁.toSubfield := fun V hV => ⟨V, hkb V, hV⟩
  obtain ⟨f, hf0, hfw, hfV⟩ := hF _ _ hac hfun q s hq hs ho (toP w hw) (toP w' hw')
    (fun e => hne (congrArg Subtype.val e))
  refine ⟨f, hf0, fun hk => ?_, fun V hV hVw hVw' =>
    hfV (toP V hV) (fun e => hVw (congrArg Subtype.val e)) (fun e => hVw' (congrArg Subtype.val e))⟩
  have hinv : (f⁻¹ : L₁.toSubfield) ∈ w := by
    obtain ⟨n, hn, hfn⟩ := hk
    refine hkin w _ ⟨n, hn, ?_⟩
    have : ((f⁻¹ : L₁.toSubfield) : HE.Cl (RatFunc (ZMod p))) = (f : HE.Cl (RatFunc (ZMod p)))⁻¹ := rfl
    rw [this, inv_pow, hfn]
  have h1 := (w.valuation_le_one_iff _).mpr hinv
  have hprod : w.valuation f * w.valuation f⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hf0, map_one]
  have : w.valuation f * w.valuation f⁻¹ < 1 :=
    calc w.valuation f * w.valuation f⁻¹ ≤ w.valuation f * 1 := by gcongr
      _ = w.valuation f := mul_one _
      _ < 1 := hfw
  rw [hprod] at this
  exact lt_irrefl _ this

end G
end PadicSections
