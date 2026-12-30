import Gln.ForMathlib.Arithmetic.ExceptionalPrimes
import Gln.ForMathlib.Field.Automorphism.Complex
import Gln.ForMathlib.Valuation.AbsoluteValue.Basic
import Gln.ForMathlib.NumberField.Approximation.IntegralScaling
import Gln.ForMathlib.NumberField.Place.ValuationRing
later_mathlib

open Module Real IsDedekindDomain

namespace AbsoluteValue

variable {K Ω : Type*} [Field K] [Field Ω] {v w : AbsoluteValue Ω ℝ} {p : ℕ}

structure IsPadic (w : AbsoluteValue Ω ℝ) (p : ℕ) : Prop where
  prime : p.Prime
  isNonarchimedean : IsNonarchimedean w
  apply_prime : w p = (p : ℝ)⁻¹

namespace IsPadic

theorem natCast_prime_ne_zero (hw : w.IsPadic p) : (p : Ω) ≠ 0 :=
  w.pos_iff.1 (by simp [hw.apply_prime, hw.prime.pos])

theorem apply_prime_lt_one (hw : w.IsPadic p) : w p < 1 := by
  rw [hw.apply_prime]
  exact inv_lt_one_of_one_lt₀ (mod_cast hw.prime.one_lt)

theorem apply_natCast_eq_one_iff (hw : w.IsPadic p) {n : ℕ} : w n = 1 ↔ ¬p ∣ n :=
  NNReal.coe_eq_one.trans <|
    (w.toValuation hw.isNonarchimedean).map_natCast_eq_one_iff hw.prime hw.apply_prime_lt_one

theorem apply_natCast (hw : w.IsPadic p) {n : ℕ} (ne : n ≠ 0) :
    w n = ((p : ℝ) ^ n.factorization p)⁻¹ := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  simp [hw.apply_prime, hw.apply_natCast_eq_one_iff.2 (Nat.not_dvd_ordCompl hw.prime ne),
    -Nat.cast_div]

theorem inv_apply_natCast_le (hw : w.IsPadic p) (q : ℕ) : (w q)⁻¹ ≤ q := by
  obtain rfl | ne := eq_or_ne q 0
  · simp
  rw [hw.apply_natCast ne, inv_inv]
  exact mod_cast Nat.ordProj_le p ne

theorem apply_two_eq_one_of_ne_two (hw : w.IsPadic p) (odd : p ≠ 2) : w 2 = 1 := by
  have not_dvd : ¬p ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq hw.prime Nat.prime_two).1 odd
  simpa using hw.apply_natCast_eq_one_iff.2 not_dvd

theorem comp (hw : w.IsPadic p) (φ : K →+* Ω) : (w.comp φ.injective).IsPadic p where
  prime := hw.prime
  isNonarchimedean := hw.isNonarchimedean.absoluteValue_comp φ
  apply_prime := (congrArg w (map_natCast φ p)).trans hw.apply_prime

theorem exists_apply_eq (hw : w.IsPadic p) (φ : Ω →+* K) :
    ∃ u : AbsoluteValue K ℝ, u.IsPadic p ∧ ∀ x, u (φ x) = w x := by
  let := φ.toAlgebra
  obtain ⟨V, comap_eq⟩ :=
    FunctionField.exists_valuation_comap_eq K (w.toValuation hw.isNonarchimedean)
  obtain ⟨u, hu, eq⟩ := V.exists_absoluteValue_eq
  have above (x) : u (φ x) = w x := (eq _).trans congr(($comap_eq x : ℝ))
  exact ⟨u, ⟨hw.prime, hu, by rw [← map_natCast φ, above, hw.apply_prime]⟩, above⟩

theorem eq_of_forall_le_one_iff (hv : v.IsPadic p) (hw : w.IsPadic p)
    (same_ball : ∀ x, v x ≤ 1 ↔ w x ≤ 1) : v = w := by
  have equiv : (v.toValuation hv.isNonarchimedean).IsEquiv (w.toValuation hw.isNonarchimedean) :=
    Valuation.isEquiv_iff_val_le_one.2 (same_ball _)
  obtain ⟨c, -, power : (v · ^ c) = w⟩ := isEquiv_iff_exists_rpow_eq.1 equiv
  obtain rfl : c = 1 :=
    (Real.rpow_right_inj (v.pos hv.natCast_prime_ne_zero) hv.apply_prime_lt_one.ne).1 <| by
      simpa [hv.apply_prime, hw.apply_prime] using congrFun power p
  simpa using power

theorem exists_algHom_apply_eq (E : Type*) [Field E] [CharZero E] [Algebra E K] [Algebra E Ω]
    [Algebra.IsAlgebraic E K] [IsAlgClosed Ω] {u : AbsoluteValue K ℝ} (hu : u.IsPadic p)
    (hv : v.IsPadic p) (agree : ∀ a, u (algebraMap E K a) = v (algebraMap E Ω a)) :
    ∃ φ : K →ₐ[E] Ω, ∀ x, v (φ x) = u x := by
  obtain ⟨φ, comap_eq⟩ : ∃ φ : K →ₐ[E] Ω, (v.valuationSubring hv.isNonarchimedean).comap
      (φ : K →+* Ω) = u.valuationSubring hu.isNonarchimedean :=
    ValuationSubring.exists_algHom_comap_eq (by simp [agree])
  exact ⟨φ, DFunLike.congr_fun
    ((hv.comp _).eq_of_forall_le_one_iff hu (SetLike.ext_iff.1 comap_eq))⟩

theorem exists_ringHom_apply_eq [CharZero K] [Algebra.IsAlgebraic ℚ K] [CharZero Ω] [IsAlgClosed Ω]
    {u : AbsoluteValue K ℝ} (hu : u.IsPadic p) (hv : v.IsPadic p) :
    ∃ φ : K →+* Ω, ∀ x, v (φ x) = u x := by
  have agree : u.comp (algebraMap ℚ K).injective = v.comp (algebraMap ℚ Ω).injective :=
    Rat.AbsoluteValue.eq_on_nat_iff_eq.1 fun n ↦ by
      obtain rfl | ne := eq_or_ne n 0
      · simp
      · rw [(hu.comp _).apply_natCast ne, (hv.comp _).apply_natCast ne]
  obtain ⟨φ, eq⟩ := hu.exists_algHom_apply_eq ℚ hv (DFunLike.congr_fun agree)
  exact ⟨φ, eq⟩

end IsPadic

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]

def Place.IsBelow (w : Place K) (v : AbsoluteValue Ω ℝ) : Prop :=
  ∀ x : K, v (algebraMap K Ω x) = w.abs x

theorem Place.IsBelow.under {k : Type*} [Field k] [NumberField k] [Algebra k K] [Algebra k Ω]
    [IsScalarTower k K Ω] {w : Place K} {v : AbsoluteValue Ω ℝ} (h : w.IsBelow v) :
    (w.under k).IsBelow v := fun x ↦ by
  rw [IsScalarTower.algebraMap_apply k K Ω, h, Place.abs_algebraMap]

theorem Place.IsBelow.unique {w w' : Place K} {v : AbsoluteValue Ω ℝ} (h : w.IsBelow v)
    (h' : w'.IsBelow v) : w = w' :=
  Place.abs_injective (AbsoluteValue.ext fun x ↦ (h x).symm.trans (h' x))

namespace Place.IsBelow

variable {l : HeightOneSpectrum (𝓞 K)} {v : AbsoluteValue Ω ℝ} (h : (Place.finite l).IsBelow v)
include h

theorem isPadic : v.IsPadic l.residueChar := by
  have apply_natCast (n : ℕ) : v n = (Place.finite l).abs n := by
    rw [← map_natCast (algebraMap K Ω), h]
  have le_one (n : ℕ) : v n ≤ 1 := by simpa [apply_natCast] using (Place.finite l).abs_natCast_le n
  let := v.toNormedField
  have : IsUltrametricDist Ω := isUltrametricDist_iff_forall_norm_natCast_le_one.mpr le_one
  exact
    { prime := l.residueChar_prime
      isNonarchimedean := IsUltrametricDist.isNonarchimedean_norm
      apply_prime := by rw [apply_natCast, abs_finite_residueChar] }

theorem isNonarchimedean : IsNonarchimedean v := h.isPadic.isNonarchimedean

theorem isNontrivial : v.IsNontrivial :=
  ⟨l.residueChar, h.isPadic.natCast_prime_ne_zero, h.isPadic.apply_prime_lt_one.ne⟩

theorem apply_le_one_iff_valuation_le_one {x : K} :
    v (algebraMap K Ω x) ≤ 1 ↔ l.valuation K x ≤ 1 := by
  rw [h, abs_finite_le_one_iff]

theorem apply_lt_one_iff_valuation_lt_one {x : K} :
    v (algebraMap K Ω x) < 1 ↔ l.valuation K x < 1 := by
  rw [h, abs_finite_lt_one_iff]

theorem comap_valuationSubring : (v.valuationSubring h.isNonarchimedean).comap (algebraMap K Ω) =
    (l.valuation K).valuationSubring :=
  ValuationSubring.ext _ _ fun _ ↦ h.apply_le_one_iff_valuation_le_one

end Place.IsBelow

theorem Place.isPadic_abs_finite (l : HeightOneSpectrum (𝓞 K)) :
    (Place.finite l).abs.IsPadic l.residueChar :=
  Place.IsBelow.isPadic (l := l) fun _ ↦ rfl

theorem _root_.AbsoluteValue.IsPadic.exists_isBelow {v : AbsoluteValue Ω ℝ} {p : ℕ}
    (hv : v.IsPadic p) (k : Type*) [Field k] [NumberField k] [Algebra k Ω] :
    ∃ l : HeightOneSpectrum (𝓞 k), l.residueChar = p ∧ (Place.finite l).IsBelow v := by
  obtain ⟨l, rfl, ball_eq⟩ := (v.valuationSubring hv.isNonarchimedean).exists_residueChar_eq
    (algebraMap k Ω) hv.prime (AbsoluteValue.valuation_lt_one_iff.2 hv.apply_prime_lt_one)
  have abs_eq : v.comp (algebraMap k Ω).injective = (Place.finite l).abs :=
    (hv.comp _).eq_of_forall_le_one_iff (Place.isPadic_abs_finite l) fun x ↦
      (SetLike.ext_iff.1 ball_eq x).trans (Place.abs_finite_le_one_iff l).symm
  exact ⟨l, rfl, DFunLike.congr_fun abs_eq⟩

theorem _root_.IntermediateField.outsideFewPrimes_isPadic_apply_le_one {ι : Type*} [Fintype ι]
    (k : IntermediateField ℚ ℂ) [NumberField k] {x : ι → ℂ} (mem : ∀ i, x i ∈ k) :
    OutsideFewPrimes (∑ i, finrank ℚ k * absLogHeight₁ (x i)) fun p ↦
      ∀ i (w : AbsoluteValue ℂ ℝ), w.IsPadic p → w (x i) ≤ 1 := .forall fun i ↦ by
  obtain ⟨n, ne, le, integral⟩ := exists_nat_le_mulHeight₁ (⟨x i, mem i⟩ : k)
  refine ⟨n, ne.bot_lt, ?_, fun p _ not_dvd w hw ↦ ?_⟩
  · grw [le, ← Height.logHeight₁_eq_log_mulHeight₁, ← finrank_mul_absLogHeight₁,
      ← absLogHeight₁_coe]
  · have le_one : w (n * x i) ≤ 1 :=
      (w.toValuation hw.isNonarchimedean).le_one_of_isIntegral (integral.algebraMap (B := ℂ))
    simpa [hw.apply_natCast_eq_one_iff.2 not_dvd] using le_one

end NumberField
