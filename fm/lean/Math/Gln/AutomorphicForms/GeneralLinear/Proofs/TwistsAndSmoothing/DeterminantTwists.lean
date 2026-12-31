import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.HeightLowerBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DetTwistProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.TwistsAndSmoothing

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem mod_tw (hC : AdelicGLComponentProperties k n) (hO : OmApi k n) (hn : 0 < n) (φ : G k n → ℂ) (x : ℝ) (hM : Mod φ) :
    Mod fun g => φ g * Real.exp (-x * lnd g) := by
  intro g
  obtain ⟨C, N, hCN⟩ := hM g
  obtain ⟨c, hc, hcl⟩ := ht0_lb (k := k) hn
  set A : ℝ := Module.finrank ℚ k * Real.log n.factorial
  set B : ℝ := ((Module.finrank ℚ k * n : ℕ) : ℝ)
  set K : ℕ := ⌈|x| * B⌉₊
  refine ⟨C * (Real.exp (|x| * A) * (1 / c + 1) ^ K * Real.exp (-x * lnd g)), N + K, fun y => ?_⟩
  have h0 : 0 ≤ C * ht0 y ^ N := (norm_nonneg _).trans (hCN y)
  have hy0 := ht0_nonneg y
  have e1 : ‖φ (jE y * g) * ((Real.exp (-x * lnd (jE y * g)) : ℝ) : ℂ)‖ =
      ‖φ (jE y * g)‖ * (Real.exp (-x * lnd (jE y)) * Real.exp (-x * lnd g)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hO.lnd.2.1, mul_add,
      Real.exp_add]
  have e2 : Real.exp (-x * lnd (jE y)) ≤ Real.exp (|x| * A) * (1 + ht0 y) ^ (|x| * B) := by
    have hab := abs_lnd_jE_le hC y
    have h1 : -x * lnd (jE y) ≤ |x| * A + (|x| * B) * Real.log (1 + ht0 y) := by
      calc -x * lnd (jE y) ≤ |-x * lnd (jE y)| := le_abs_self _
        _ = |x| * |lnd (jE y)| := by rw [abs_mul, abs_neg]
        _ ≤ |x| * (A + B * Real.log (1 + ht0 y)) := mul_le_mul_of_nonneg_left hab (abs_nonneg x)
        _ = _ := by ring
    calc Real.exp (-x * lnd (jE y)) ≤ Real.exp (|x| * A + (|x| * B) * Real.log (1 + ht0 y)) :=
          Real.exp_le_exp.2 h1
      _ = _ := by
        rw [Real.exp_add, Real.rpow_def_of_pos (by linarith), mul_comm (Real.log _)]
  have e3 : (1 + ht0 y) ^ (|x| * B) ≤ (1 / c + 1) ^ K * ht0 y ^ K := by
    have hb : 1 + ht0 y ≤ (1 / c + 1) * ht0 y := by
      have : 1 ≤ ht0 y / c := by rw [le_div_iff₀ hc]; linarith [hcl y]
      calc 1 + ht0 y ≤ ht0 y / c + ht0 y := by linarith
        _ = (1 / c + 1) * ht0 y := by ring
    calc (1 + ht0 y) ^ (|x| * B) ≤ (1 + ht0 y) ^ (K : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
      _ = (1 + ht0 y) ^ K := Real.rpow_natCast _ _
      _ ≤ ((1 / c + 1) * ht0 y) ^ K := pow_le_pow_left₀ (by positivity) hb K
      _ = _ := mul_pow _ _ _
  show ‖φ (jE y * g) * ((Real.exp (-x * lnd (jE y * g)) : ℝ) : ℂ)‖ ≤ _
  rw [e1]
  calc ‖φ (jE y * g)‖ * (Real.exp (-x * lnd (jE y)) * Real.exp (-x * lnd g))
      ≤ (C * ht0 y ^ N) * ((Real.exp (|x| * A) * ((1 / c + 1) ^ K * ht0 y ^ K)) * Real.exp (-x * lnd g)) :=
        mul_le_mul (hCN y) (mul_le_mul_of_nonneg_right
          (e2.trans (mul_le_mul_of_nonneg_left e3 (Real.exp_pos _).le)) (Real.exp_pos _).le)
          (by positivity) h0
    _ = _ := by rw [pow_add]; ring

theorem cu_mul_exp_neg_mul_lnd [AdeleTopologyProperties k] (hl : IdeleLogNormProperties k) (ho : OmApi k n) (φ : G k n → ℂ) (x : ℝ) (hc : IsCuspidalFunction₂ φ) :
    IsCuspidalFunction₂ fun g => φ g * Real.exp (-x * lnd g) := by
  refine ⟨fun γ g hγ => ?_, fun i hi hin g => ?_⟩
  · simp only []
    rw [hc.1 γ g hγ, GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_rat_mul₂ ho]
  · have e : (fun y : Blk n i → Ad k => φ (uni y * g) * ((Real.exp (-x * lnd (uni y * g)) : ℝ) : ℂ)) =
        fun y => φ (uni y * g) * ((Real.exp (-x * lnd g) : ℝ) : ℂ) :=
      funext fun y => by rw [GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_uni_mul₂ hl ho]
    have h2 := hc.2 i hi hin g
    unfold avg at h2 ⊢
    rw [e, integral_mul_const, h2, zero_mul]

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 →
    DetTwistPreservesCuspForms := by
  intro hq1 hp hbas _ hcmp hln _ hom k _ _ _ n φ x
  refine ⟨cu_mul_exp_neg_mul_lnd (hln k) (hom k n) φ x, fun v a ha => ?_, fun M hM y g hy => ?_,
    fun hn hM => mod_tw (hcmp k n) (hom k n) hn φ x hM⟩
  · rw [← tw_eq φ x]
    exact GeneralLinearForms.Proofs₂.TwistsOfForms.tw_sat hp v ha
      (satake_psx hq1 hp (hbas k) (hcmp k 1) (hln k) (hom k 1) v x)
  · simp only []
    rw [hM y g hy, (hom k n).lnd.2.1, lnd_eq_zero_of_near (hbas k) (hln k) y hy, add_zero]

end GeneralLinearForms.Proofs₂.DetTwistProof
