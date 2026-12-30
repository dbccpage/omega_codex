import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReducedPlace
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ConstantsToValuationRing
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
  [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]

def placeOverConstantResidueField (w : ValuationSubring κ) [Algebra (IsLocalRing.ResidueField w) L] (hw : w ≠ ⊤)
    (hk : ∀ c : k, algebraMap k κ c ∈ w) (htr : Algebra.trdeg k κ = 1)
    (hres : ∀ (c : k) (h : algebraMap k κ c ∈ w),
      algebraMap (IsLocalRing.ResidueField w) L (IsLocalRing.residue w ⟨_, h⟩) = algebraMap k L c)
    (V : B.HPlace k L) : B.HPlace (IsLocalRing.ResidueField w) L :=
  ⟨V.1, fun r => by
    obtain ⟨c, h, rfl⟩ := exists_residue_algebraMap_eq_of_trdeg_one w hw hk htr r
    rw [hres]
    exact V.2.1 c, V.2.2⟩

theorem constantReduction_redAt (hF : B.IsFunField κ F) (hL : B.IsFunField k L) (htr : Algebra.trdeg k κ = 1)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (w : ValuationSubring κ) [Algebra (IsLocalRing.ResidueField w) L] (hw : w ≠ ⊤)
    (hk : ∀ c : k, algebraMap k κ c ∈ w)
    (hres : ∀ (c : k) (h : algebraMap k κ c ∈ w),
      algebraMap (IsLocalRing.ResidueField w) L (IsLocalRing.residue w ⟨_, h⟩) = algebraMap k L c)
    (G : PadicSections.V.GoodRed κ w F L)
    (hxi : ∀ (xi : L →ₐ[k] κ) (P : B.HPlace κ F),
        (∀ a : L, P.1.valuation (algebraMap L F a - algebraMap κ F (xi a)) < 1) →
        ∀ W : B.HPlace (IsLocalRing.ResidueField w) L, W.1 = w.comap xi.toRingHom → G.RedAt P W)
    (hover : ∀ (P : B.HPlace κ F) (Q : B.HPlace (IsLocalRing.ResidueField w) L),
        P.1.comap (algebraMap L F) = Q.1 → G.RedAt P Q)
    (x : B.HPlace κ F) :
    G.RedAt x (placeOverConstantResidueField w hw hk htr hres (reducedPlace hF hL htr hcomp w hw hk x)) := by
  by_cases hA : ∀ a : L, algebraMap L F a ∈ x.1
  · let xi : L →ₐ[k] κ :=
      { toFun := fun a => vl x (algebraMap L F a)
        map_one' := by
          show vl x (algebraMap L F 1) = 1
          rw [map_one, ← map_one (algebraMap κ F), ConstantResidueValue.placeValue_algebraMap₅]
        map_mul' := fun a b => by
          show vl x (algebraMap L F (a * b)) = vl x (algebraMap L F a) * vl x (algebraMap L F b)
          rw [map_mul]; exact vl_mul_of_isFunField hF x _ _ (hA a) (hA b)
        map_zero' := by
          show vl x (algebraMap L F 0) = 0
          rw [map_zero, ← map_zero (algebraMap κ F), ConstantResidueValue.placeValue_algebraMap₅]
        map_add' := fun a b => by
          show vl x (algebraMap L F (a + b)) = vl x (algebraMap L F a) + vl x (algebraMap L F b)
          rw [map_add]; exact vl_add₂ hF x _ _ (hA a) (hA b)
        commutes' := fun c => by
          show vl x (algebraMap L F (algebraMap k L c)) = algebraMap k κ c
          rw [hcomp, ConstantResidueValue.placeValue_algebraMap₅] }
    refine hxi xi x (fun a => valuation_sub_vl_lt_one hF x _ (hA a)) _ ?_
    ext f
    show (algebraMap L F f ∈ x.1 ∧ vl x (algebraMap L F f) ∈ w) ↔ vl x (algebraMap L F f) ∈ w
    exact ⟨fun h => h.2, fun h => ⟨hA f, h⟩⟩
  · push Not at hA
    obtain ⟨a0, ha0⟩ := hA
    let y : B.HPlace k L := ⟨x.1.comap (algebraMap L F), fun c => by
      rw [ValuationSubring.mem_comap, hcomp]; exact x.2.1 _, fun h => by
      have : a0 ∈ x.1.comap (algebraMap L F) := by rw [h]; trivial
      exact ha0 this⟩
    have hyx : (reducedPlace hF hL htr hcomp w hw hk x).1 = y.1 := by
      ext f
      show (algebraMap L F f ∈ x.1 ∧ vl x (algebraMap L F f) ∈ w) ↔ algebraMap L F f ∈ x.1
      refine ⟨fun h => h.1, fun hf => ⟨hf, ?_⟩⟩
      have hfy : f ∈ y.1 := hf
      set c := vl y f
      have hc := valuation_sub_vl_lt_one hL y f hfy
      set g := f - algebraMap k L c with hg
      have hgx : x.1.valuation (algebraMap L F g) < 1 := by
        by_contra hne
        push Not at hne
        have hgy : g ∈ y.1 := (y.1.valuation_le_one_iff _).1 hc.le
        have hg0 : g ≠ 0 := by
          rintro h0
          rw [h0, map_zero, map_zero] at hne
          exact absurd hne (not_le.2 zero_lt_one)
        have hgx1 : x.1.valuation (algebraMap L F g) = 1 :=
          le_antisymm ((x.1.valuation_le_one_iff _).2 hgy) hne
        have hinv : g⁻¹ ∈ y.1 := by
          show algebraMap L F g⁻¹ ∈ x.1
          rw [← x.1.valuation_le_one_iff, map_inv₀, map_inv₀, hgx1, inv_one]
        have h2 := (y.1.valuation_le_one_iff _).2 hinv
        have h3 : y.1.valuation g * y.1.valuation g⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hg0, map_one]
        have : y.1.valuation g * y.1.valuation g⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' h2) hc
        rw [h3] at this
        exact lt_irrefl _ this
      have hv : vl x (algebraMap L F f) = algebraMap k κ c := by
        apply vl_eq_of_isFunField_of_valuation_lt_one hF
        rw [show algebraMap L F f - algebraMap κ F (algebraMap k κ c) = algebraMap L F g by
          rw [hg, map_sub, hcomp]]
        exact hgx
      rw [hv]
      exact hk c
    have := hover x (placeOverConstantResidueField w hw hk htr hres y) rfl
    convert this using 2
    exact Subtype.ext hyx

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
