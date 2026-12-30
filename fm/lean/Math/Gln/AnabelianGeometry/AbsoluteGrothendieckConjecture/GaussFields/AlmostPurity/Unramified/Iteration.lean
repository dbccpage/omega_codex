import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Unramified.ApproximatePowers

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial Classical

theorem unramifiedStep_of_approx_poly_in_pow {N : Type*} [Field N] (p : ℕ) (hp : p.Prime)
    (v : AddValuation N (WithTop ℝ)) (K L : Subfield N) (F : N[X]) (x : N)
    (hKL : K ≤ L) (hxL : x ∈ L) (hx : 0 ≤ v x) (hp0 : 0 < v (p : N))
    (hFc : ∀ i, F.coeff i ∈ K ∧ 0 ≤ v (F.coeff i)) (hFx : F.eval x = 0)
    (hF' : v (F.derivative.eval x) = 0)
    (hgen : ∀ z ∈ L, 0 ≤ v z → ∃ f : N[X], (∀ i, f.coeff i ∈ K ∧ 0 ≤ v (f.coeff i)) ∧
      z = f.eval x)
    (δ : ℝ) (hδ : 0 < δ) (hK : integralIsPthPowerMod p v (K : Set N) δ)
    (hstart : ∃ g : N[X], (∀ i, g.coeff i ∈ K ∧ 0 ≤ v (g.coeff i)) ∧
      0 < v (x - g.eval (x ^ p))) :
    ∃ δ' : ℝ, 0 < δ' ∧ integralIsPthPowerMod p v (L : Set N) δ' := by
  obtain ⟨r, hr, hrp⟩ := exists_pos_real_le_of_pos_withTop _ hp0
  set δ0 := min δ r with hδ0
  have hdp : ((δ0 : ℝ) : WithTop ℝ) ≤ v (p : N) :=
    le_trans (WithTop.coe_le_coe.mpr (min_le_right _ _)) hrp
  have hKd : ∀ a ∈ K, 0 ≤ v a → isApproxPthPower v p L (δ0 : WithTop ℝ) a := by
    intro a ha hva
    obtain ⟨y, hyK, hy, hay⟩ := hK a ha hva
    exact ⟨y, hKL hyK, hy, le_trans (WithTop.coe_le_coe.mpr (min_le_left _ _)) hay⟩
  have hneg : isApproxPthPower v p L (δ0 : WithTop ℝ) (-1) :=
    hKd (-1) (K.neg_mem K.one_mem) (by rw [AddValuation.map_neg, AddValuation.map_one])
  set T := approxPthPowerSubring hp hdp hneg with hT
  have hKT : ∀ a ∈ K, 0 ≤ v a → a ∈ T := fun a ha hva => ⟨hKL ha, hva, hKd a ha hva⟩
  have heckePolynomialOverHeckeAlgebra : ∀ f : N[X], (∀ i, f.coeff i ∈ K ∧ 0 ≤ v (f.coeff i)) → ∀ z ∈ T, f.eval z ∈ T :=
    fun f hf z hz => eval_mem_approxPthPowerSubring (fun i => hKT _ (hf i).1 (hf i).2) hz
  have hxpT : x ^ p ∈ T :=
    ⟨L.pow_mem hxL p, Subring.pow_mem (addValuationIntegers v) hx p, isApproxPthPower_pow hxL hx⟩
  obtain ⟨g, hg, hgx⟩ := hstart
  have hx0T : g.eval (x ^ p) ∈ T := heckePolynomialOverHeckeAlgebra g hg _ hxpT
  obtain ⟨t, ht0, ht⟩ := exists_pos_real_le_of_pos_withTop _ hgx
  have hFO : ∀ i, F.coeff i ∈ addValuationIntegers v := fun i => (hFc i).2
  have hdF : ∀ i, F.derivative.coeff i ∈ K ∧ 0 ≤ v (F.derivative.coeff i) := by
    intro i
    refine ⟨?_, derivative_coeff_mem_addValuationIntegers v hFO i⟩
    rw [coeff_derivative]
    exact K.mul_mem (hFc _).1 (K.add_mem (natCast_mem K i) K.one_mem)
  have iter : ∀ k : ℕ, ∃ w ∈ T, ((2 ^ k * t : ℝ) : WithTop ℝ) ≤ v (x - w) := by
    intro k
    induction k with
    | zero => exact ⟨g.eval (x ^ p), hx0T, by simpa using ht⟩
    | succ k ih =>
      obtain ⟨w, hwT, hw⟩ := ih
      have hpos' : (0 : ℝ) < 2 ^ k * t := by positivity
      have hpos : 0 < v (x - w) := lt_of_lt_of_le (by exact_mod_cast hpos') hw
      obtain ⟨hu, hle⟩ := valuation_newton_step v hFO hx hwT.2.1 hFx hF' hpos
      refine ⟨w - F.eval w * (F.derivative.eval w)⁻¹, ?_, ?_⟩
      · exact Subring.sub_mem _ hwT (Subring.mul_mem _ (heckePolynomialOverHeckeAlgebra F hFc w hwT)
          (inv_mem_approxPthPowerSubring (heckePolynomialOverHeckeAlgebra _ hdF w hwT) hu))
      · refine le_trans ?_ hle
        rw [AddValuation.map_pow]
        have e : ((2 ^ (k + 1) * t : ℝ) : WithTop ℝ) = 2 • ((2 ^ k * t : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_nsmul]
          congr 1
          rw [nsmul_eq_mul, pow_succ]
          push_cast
          ring
        rw [e]
        exact nsmul_le_nsmul_right hw 2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (δ0 / t) one_lt_two
  obtain ⟨w, hwT, hw⟩ := iter n
  have hle : δ0 ≤ 2 ^ n * t := by
    rw [div_lt_iff₀ ht0] at hn
    linarith
  have hxw : ((δ0 : ℝ) : WithTop ℝ) ≤ v (x - w) := le_trans (WithTop.coe_le_coe.mpr hle) hw
  have hxT : x ∈ T := ⟨hxL, hx, isApproxPthPower_congr hwT.2.2 hxw⟩
  refine ⟨δ0, lt_min hδ hr, ?_⟩
  intro a ha hva
  obtain ⟨f, hf, rfl⟩ := hgen a ha hva
  exact (heckePolynomialOverHeckeAlgebra f hf x hxT).2.2

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
