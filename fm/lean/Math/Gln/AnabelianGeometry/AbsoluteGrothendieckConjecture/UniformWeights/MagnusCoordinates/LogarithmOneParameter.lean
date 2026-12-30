import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MagnusCoordinates.LogarithmPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.WeightVectors
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer

namespace AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top
  AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Polynomial

theorem dif_replicate_eq_fwdDiff_iter {V A : Type} [Group V] [AddCommGroup A] (v : V) (m : ℕ) (φ : V → A) :
    dif (List.replicate m v) φ = (fwdDiff (1 : ℕ))^[m] (fun k : ℕ => φ (v ^ k)) 0 := by
  induction m generalizing φ with
  | zero => simp [dif]
  | succ m ih =>
    rw [List.replicate_succ, dif, ih, Function.iterate_succ_apply]
    have : (fun k : ℕ => φ (v * v ^ k) - φ (v ^ k)) = fwdDiff 1 fun k : ℕ => φ (v ^ k) := by
      funext k
      simp only [fwdDiff, pow_succ']
    rw [this]

section
variable {V : Type} [Group V] {R : ℕ}

def magnusPowDiff (μ : V → List (Fin R) → ℤ_[p]) (z : V) (w : List (Fin R)) (m : ℕ) : ℤ_[p] :=
  (fwdDiff (1 : ℕ))^[m] (fun k : ℕ => μ (z ^ k) w) 0

def magnusNewtonPoly (μ : V → List (Fin R) → ℤ_[p]) (z : V) (w : List (Fin R)) : ℂ_[p][X] :=
  ∑ m ∈ Finset.range (w.length + 1),
    C (padicIntToComplexPadic p (magnusPowDiff p μ z w m) / (m.factorial : ℂ_[p])) * descPochhammer ℂ_[p] m

theorem smul_magnusNewtonPoly_coeff (μ : V → List (Fin R) → ℤ_[p]) (z : V) (w : List (Fin R)) (σ : padicInertiaSubgroup p) (r : ℕ) :
    σ • (magnusNewtonPoly p μ z w).coeff r = (magnusNewtonPoly p μ z w).coeff r := by
  set φ := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ with hφ
  have hio : ∀ y : ℤ_[p], φ (padicIntToComplexPadic p y) = padicIntToComplexPadic p y := fun y => AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂.inertia_smul_padicIntToComplexPadic p σ y
  have hc : ∀ m, (descPochhammer ℂ_[p] m).coeff r = (((descPochhammer ℤ m).coeff r : ℤ) : ℂ_[p]) := by
    intro m
    rw [← descPochhammer_map (Int.castRingHom ℂ_[p]) m, coeff_map]
    rfl
  show φ _ = _
  simp only [magnusNewtonPoly, finsetSum_coeff, coeff_C_mul, hc, map_sum, map_mul, map_div₀, map_natCast,
    map_intCast, hio]

variable [TopologicalSpace V] {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}

theorem magnusPowDiff_eq_zero (hμ : IsMagnusSeries₂ p b μ) (z : V) (w : List (Fin R)) (m : ℕ) (hm : w.length < m) :
    magnusPowDiff p μ z w m = 0 := by
  have h := ((polynomialFunctionsSpan_holds p).1 V R b μ hμ).1 (List.replicate m z) w 1 (by simpa using hm)
  simp only [mul_one] at h
  rw [magnusPowDiff, ← dif_replicate_eq_fwdDiff_iter z m (fun y => μ y w), h]

theorem magnusNewtonPoly_eval_natCast (hμ : IsMagnusSeries₂ p b μ) (z : V) (w : List (Fin R)) (N : ℕ) :
    (magnusNewtonPoly p μ z w).eval (N : ℂ_[p]) = padicIntToComplexPadic p (μ (z ^ N) w) := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun k : ℕ => μ (z ^ k) w) N 0
  simp only [smul_eq_mul, mul_one, zero_add] at h
  have h1 : ∑ k ∈ Finset.range (N + 1), N.choose k • magnusPowDiff p μ z w k =
      ∑ k ∈ Finset.range (N + w.length + 1), N.choose k • magnusPowDiff p μ z w k := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk), zero_smul]
  have h2 : ∑ k ∈ Finset.range (w.length + 1), N.choose k • magnusPowDiff p μ z w k =
      ∑ k ∈ Finset.range (N + w.length + 1), N.choose k • magnusPowDiff p μ z w k := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
    rw [magnusPowDiff_eq_zero p hμ z w k (by simpa using hk), smul_zero]
  have h3 : μ (z ^ N) w = ∑ k ∈ Finset.range (w.length + 1), N.choose k • magnusPowDiff p μ z w k := by
    rw [h2, ← h1]
    exact h
  rw [h3, magnusNewtonPoly, eval_finsetSum]
  simp only [padicIntToComplexPadic, map_sum, map_nsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    nsmul_eq_mul]
  push_cast
  field_simp

theorem magnusNewtonPoly_eval_oneParameter (hμ : IsMagnusSeries₂ p b μ) (e : Multiplicative ℤ_[p] →* V) (he : Continuous e)
    (w : List (Fin R)) (c : ℤ_[p]) :
    (magnusNewtonPoly p μ (e (Multiplicative.ofAdd 1)) w).eval (padicIntToComplexPadic p c) =
      padicIntToComplexPadic p (μ (e (Multiplicative.ofAdd c)) w) := by
  have hF : Continuous fun c : ℤ_[p] => padicIntToComplexPadic p (μ (e (Multiplicative.ofAdd c)) w) :=
    (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp ((hμ.1 w).comp (he.comp continuous_ofAdd))
  have hι : Continuous fun c : ℤ_[p] => padicIntToComplexPadic p c := (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont
  have hG : Continuous fun c : ℤ_[p] =>
      (magnusNewtonPoly p μ (e (Multiplicative.ofAdd 1)) w).eval (padicIntToComplexPadic p c) :=
    (magnusNewtonPoly p μ (e (Multiplicative.ofAdd 1)) w).continuous.comp hι
  have h := PadicInt.denseRange_natCast.equalizer hG hF (funext fun n => by
    simp only [Function.comp_apply]
    have hpow : Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
      rw [← ofAdd_nsmul, nsmul_one]
    rw [hpow, map_pow, show padicIntToComplexPadic p (n : ℤ_[p]) = (n : ℂ_[p]) from map_natCast _ n, magnusNewtonPoly_eval_natCast p hμ])
  exact congrFun h c

theorem polynomial_ext_of_eval_natCast (P Q : ℂ_[p][X]) (h : ∀ N : ℕ, P.eval (N : ℂ_[p]) = Q.eval (N : ℂ_[p])) : P = Q :=
  eq_of_infinite_eval_eq P Q
    ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ_[p]))).mono
      (by rintro _ ⟨N, rfl⟩; exact h N))

theorem magnusNewtonPoly_nil_coeff_one (hμ : IsMagnusSeries₂ p b μ) (z : V) : (magnusNewtonPoly p μ z []).coeff 1 = 0 := by
  have : magnusNewtonPoly p μ z [] = C 1 := polynomial_ext_of_eval_natCast p _ _ fun N => by
    rw [magnusNewtonPoly_eval_natCast p hμ, hμ.2.1, eval_C]
    exact map_one _
  rw [this, coeff_C]
  simp

theorem magnusCoord_Q_short (hμ : IsMagnusSeries₂ p b μ) (z : V) (d : ℕ)
    (hlow : ∀ w : List (Fin R), w ≠ [] → w.length < d → μ z w = 0) (w : List (Fin R)) (hw : w ≠ [])
    (hd : w.length ≤ d) : (magnusNewtonPoly p μ z w).coeff 1 = padicIntToComplexPadic p (μ z w) := by
  have : magnusNewtonPoly p μ z w = C (padicIntToComplexPadic p (μ z w)) * X := polynomial_ext_of_eval_natCast p _ _ fun N => by
    rw [magnusNewtonPoly_eval_natCast p hμ, pow_short p hμ z d hlow N w hw hd, eval_mul, eval_C, eval_X]
    simp only [padicIntToComplexPadic, map_mul, map_natCast]
    ring
  rw [this, coeff_C_mul, coeff_X_one, mul_one]

end
end
end AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
