import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.PlaceOrbits
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.NormFixedByFrobenius

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusOrbitSums

open KummerReductionSourceData ResidueValueFrobenius

private theorem mem_iter {kb F : Type} [Field kb] [Field F] [Algebra kb F]
    (s : B.ConstantPreservingAut₃ kb F) (V : B.HPlace kb F) (i : ℕ) (x : F) :
    x ∈ ((B.HPlace.push s)^[i] V).1 ↔ (⇑s.σ.symm)^[i] x ∈ V.1 := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ← ih]
    rfl

private theorem iterate_algebraMap_const_eq_pow {kb F : Type} [Field kb] [Field F] [Algebra kb F]
    (σ : F →+* F) (Q : ℕ) (h : ∀ a : kb, σ (algebraMap kb F a) = algebraMap kb F a ^ Q)
    (d : ℕ) (a : kb) : (⇑σ)^[d] (algebraMap kb F a) = algebraMap kb F (a ^ (Q ^ d)) := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, h, ← map_pow, ih, ← pow_mul, pow_succ, mul_comm Q]

private theorem effectiveSumIntegral_weight {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K]
    [Algebra k K] {F : Type} [Field F] [Algebra (AlgebraicClosure k) F]
    (om : TeichmullerMapData k p) (Q : ℕ) (hQ : 1 ≤ Q) (ι : K →+* F) (S : Set (ValuationSubring K))
    (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (b : K) (hfix : ∀ x : K, s.σ (ι x) = ι x)
    (hcon : ∀ a : AlgebraicClosure k, s.σ (algebraMap _ F a) = algebraMap _ F a ^ Q)
    (O : Orb (k := k) ι S s) : cO om Q ι S s b O ∈ SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q := by
  set V := (Quot.out O).1
  set d := dO O
  have hper : (B.HPlace.push s)^[d] V = V := Function.iterate_minimalPeriod
  set τ : F →+* F := (s.σ.toRingHom) ^ d
  have hτ : ⇑τ = (⇑s.σ)^[d] := by simp [τ, RingHom.coe_pow]
  have hV : ∀ x, τ x ∈ V.1 ↔ x ∈ V.1 := by
    intro x
    have := mem_iter s V d (τ x)
    rw [hper] at this
    rw [this, hτ, Function.LeftInverse.iterate (fun y => s.σ.symm_apply_apply y) d]
  have hf : τ (ι b) = ι b := by
    rw [hτ]; exact Function.iterate_fixed (hfix b) d
  have hy := residueValue_pow_eq_self V τ hV (ι b) hf (Q ^ d) (pow_ne_zero _ (by omega))
    (fun a => by rw [hτ]; exact iterate_algebraMap_const_eq_pow (kb := AlgebraicClosure k) s.σ.toRingHom Q hcon d a)
  exact ⟨_, pow_fix _ Q d hQ hy, rfl⟩

theorem effectiveDivisorSumIntegral_holds : EffectiveDivisorSumIntegral := by
  intro p _ k K _ _ _ _ _ S n F _ _ ι s b h om N
  obtain ⟨-, -, -, -, -, hbr, -, -⟩ := h
  obtain ⟨-, -, hfix, hcon⟩ := hbr
  have hQ : 1 ≤ Nat.card k ^ n := Nat.one_le_pow _ _ Nat.card_pos
  unfold EffectiveDivisorNewtonIdentity.effSum
  refine finsum_mem_induction _ (Subring.zero_mem _) (fun _ _ => Subring.add_mem _) ?_
  intro D _
  exact Subring.prod_mem _ fun x _ =>
    Subring.pow_mem _ (Subring.subset_closure (effectiveSumIntegral_weight om _ hQ ι S s b hfix hcon x)) _

end FrobeniusOrbitSums
end G
end PadicSections
