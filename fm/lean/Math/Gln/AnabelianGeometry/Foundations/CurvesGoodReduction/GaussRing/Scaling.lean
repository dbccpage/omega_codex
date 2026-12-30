import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.UniqueExtensionClosedConstants
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.Main

noncomputable section

namespace PadicSections
namespace V

def ReductionInjectivePicZeroTorsionKummer : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
    ∀ (O : ValuationSubring (AlgebraicClosure L)) (Fb : Type) (_ : Field Fb)
      (_ : Algebra (IsLocalRing.ResidueField O) Fb) (G : GoodRed (AlgebraicClosure L) O F Fb),
      TowRes_GoodAt2 (FL := FL) j G →
    ∀ (f : F) (D : B.HDiv (AlgebraicClosure L) F), f ∈ G.A → G.A.valuation f = 1 →
      B.IsDivOf (AlgebraicClosure L) F f (p • D) →
      ∀ u ∈ G.A, G.A.valuation (f - u ^ p) < 1 → D ∈ B.Prin (AlgebraicClosure L) F

theorem isDivOf_const_mul₂ {k F : Type} [Field k] [Field F] [Algebra k F] {h : F} {D : B.HDiv k F}
    (hD : B.IsDivOf k F h D) {c : k} (hc : c ≠ 0) : B.IsDivOf k F (algebraMap k F c * h) D := by
  intro V t ht
  have hv1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have hv2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at hv2
  have hne : V.1.valuation (algebraMap k F c) ≠ 0 := by simp [hc]
  have h1 : V.1.valuation (algebraMap k F c) = 1 :=
    le_antisymm hv1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 hv2)
  rw [map_mul, h1, one_mul]
  exact hD V t ht

theorem geometricKummerRootScaling_of_reductionInjective (hR : ReductionInjectivePicZeroTorsionKummer) : GeometricKummerRootScaling := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hT p hp hp2 q hq j hqp O Fb _ _ G hG h D w hh0 hD hw hmove
  obtain ⟨σ, hσ⟩ := hmove
  obtain ⟨c0, hc0⟩ := G.val_surj h
  have hc00 : c0 ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc0
    exact hh0 ((Valuation.zero_iff _).1 hc0)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq c0⁻¹ hp.pos
  have hcp0 : c ^ p ≠ 0 := by rw [hc]; exact inv_ne_zero hc00
  have hc0' : c ≠ 0 := fun e => hcp0 (by rw [e, zero_pow hp.ne_zero])
  set f := algebraMap (AlgebraicClosure L) F (c ^ p) * h with hfdef
  have hvc : G.A.valuation (algebraMap (AlgebraicClosure L) F c0) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (AlgebraicClosure L) F).injective]
    exact hc00
  have hf1 : G.A.valuation f = 1 := by
    rw [hfdef, map_mul, hc, map_inv₀, map_inv₀, hc0]
    exact inv_mul_cancel₀ hvc
  have hf0 : f ≠ 0 := by
    intro e
    rw [e, map_zero] at hf1
    exact zero_ne_one hf1
  have hfA : f ∈ G.A := (G.A.valuation_le_one_iff _).1 hf1.le
  have hfD : B.IsDivOf (AlgebraicClosure L) F f (p • D) := isDivOf_const_mul₂ hD hcp0
  refine ⟨c, fun u hu => ?_⟩
  by_contra hne
  have hle : G.A.valuation (f - u ^ p) ≤ 1 :=
    (G.A.valuation_le_one_iff _).2 (G.A.sub_mem hfA (G.A.pow_mem hu p))
  have hlt : G.A.valuation (f - u ^ p) < 1 := lt_of_le_of_ne hle hne
  have hP := hR L FL F E hT p hp hp2 q hq j hqp O Fb _ _ G hG f D hfA hf1 hfD u hu hlt
  let cM : TowerField₂ L F E p := algebraMap F (TowerField₂ L F E p) (algebraMap (AlgebraicClosure L) F c)
  have hcM0 : cM ≠ 0 := by
    intro e
    apply hc0'
    have e1 : algebraMap (AlgebraicClosure L) F c = 0 :=
      (map_eq_zero_iff _ (algebraMap F (TowerField₂ L F E p)).injective).1 e
    exact (map_eq_zero_iff _ (algebraMap (AlgebraicClosure L) F).injective).1 e1
  have hw' : (cM * w) ^ p = algebraMap F (TowerField₂ L F E p) f := by
    rw [mul_pow, hw, hfdef, map_mul, map_pow, map_pow]
  have hfix := (kummerRootFixedIffPrincipal_holds L FL F E hT p hp 1 f D (cM * w) hf0 (by rwa [pow_one])
    (by rwa [pow_one])).2 hP
  apply hσ
  have e := hfix σ
  rw [map_mul, AlgEquiv.commutes] at e
  exact mul_left_cancel₀ hcM0 e

end V
end PadicSections
