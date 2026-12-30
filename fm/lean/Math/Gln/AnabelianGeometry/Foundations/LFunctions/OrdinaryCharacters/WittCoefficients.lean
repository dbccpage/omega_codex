import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrdinaryCharacters.NewtonRecursion
import Gln.AnabelianGeometry.Foundations.LFunctions.OrdinaryCharacters.EulerSum

noncomputable section

namespace PadicSections
namespace G

open B

def PointCountEqPowerSum : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k F : Type) [Field k] [Finite k] [Field F] [Algebra k F], B.IsFunField k F →
  ∀ (om : KummerReductionSourceData.TeichmullerMapData k p) (S : Set (ValuationSubring F)) (b : F),
    ∃ X : HPlace k F → PadicAlgCl p, (∀ v, X v ∈ KummerReductionSourceData.TeichmullerWittSubring k om (Nat.card k)) ∧
      ∀ m, 1 ≤ m → KummerReductionSourceData.sm (K := F) k om S (Nat.card k) m b = PlacePowerSum X ∅ m

namespace EulerSumCoefficientsWitt

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem a_zero {R : Type} [CommRing R] (X : HPlace k F → R) (hdeg : ∀ v : HPlace k F, 1 ≤ v.deg) :
    EffectiveDivisorCharSum X ∅ 0 = 1 := by
  classical
  unfold EffectiveDivisorCharSum
  rw [finsum_eq_single _ (0 : HDiv k F)]
  · rw [finsum_eq_if, if_pos ⟨le_refl _, by simp [HDiv.deg], by simp⟩]
    simp
  · intro D hD
    rw [finsum_eq_if, if_neg]
    rintro ⟨h0, hd, -⟩
    apply hD
    ext v
    have hsum : D.sum (fun V n => n * (V.deg : ℤ)) = 0 := by
      simpa [HDiv.deg] using hd
    unfold Finsupp.sum at hsum
    have hnn : ∀ w ∈ D.support, 0 ≤ D w * ((w.deg : ℕ) : ℤ) := fun w _ =>
      mul_nonneg (h0 w) (Int.natCast_nonneg _)
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum
    by_cases hv : v ∈ D.support
    · have h1 := this v hv
      have h2 : (0 : ℤ) < (v.deg : ℤ) := by exact_mod_cast hdeg v
      rcases mul_eq_zero.1 h1 with h | h
      · simpa using h
      · omega
    · simpa using hv

theorem a_mem {p : ℕ} [Fact p.Prime] (X : HPlace k F → PadicAlgCl p) (T : Subring (PadicAlgCl p))
    (hX : ∀ v, X v ∈ T) (S : Set (HPlace k F)) (i : ℕ) : EffectiveDivisorCharSum X S i ∈ T := by
  unfold EffectiveDivisorCharSum
  refine finsum_induction (· ∈ T) T.zero_mem (fun _ _ => T.add_mem) fun D => ?_
  refine finsum_induction (· ∈ T) T.zero_mem (fun _ _ => T.add_mem) fun _ => ?_
  exact T.prod_mem fun v _ => T.pow_mem (hX v) _

end EulerSumCoefficientsWitt

theorem newtonCoefficients_mem_witt_of_pointCount (hPts : PointCountEqPowerSum) : NewtonCoefficientsMemWitt := by
  intro p _ k F _ _ _ _ hF om S b c hc0 hrec
  obtain ⟨X, hXW, hX⟩ := hPts p k F hF om S b
  have hP := FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds k F hF
  have hdeg := FunctionFieldLFunctionRoots.one_le_place_deg₂ hP
  have hE := eulerSum_newton_identity k F hF (PadicAlgCl p) X ∅ Set.finite_empty
  have ha0 := EulerSumCoefficientsWitt.a_zero X hdeg
  have hca : ∀ N, c N = EffectiveDivisorCharSum X ∅ N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; rw [hc0, ha0]
      · have h1 := hrec N h
        have h2 := hE N h
        have hN : (N : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        apply mul_left_cancel₀ hN
        rw [h1, h2]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 := (Finset.mem_Icc.mp hm).1
        rw [hX m hm1, ih (N - m) (by omega)]
  intro i
  rw [hca i]
  exact EulerSumCoefficientsWitt.a_mem X _ hXW ∅ i

end G
end PadicSections
