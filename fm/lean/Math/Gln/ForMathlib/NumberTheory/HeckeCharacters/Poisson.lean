import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Gln.ForMathlib.NumberTheory.HeckeCharacters.UnitCubes

open MeasureTheory Set Complex UnitAddTorus
open scoped Real

namespace Science.HeckeCharacters

variable {ι : Type*} [Fintype ι]

theorem summable_norm_intCast_rpow {b : ℝ} (hb : (Fintype.card ι : ℝ) < b) :
    Summable fun n : ι → ℤ => ‖fun i => (n i : ℝ)‖ ^ (-b) := by
  classical
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  have hL : Module.finrank ℤ L = Fintype.card ι := by
    rw [ZLattice.rank ℝ L]
    simp
  have hm (n : ι → ℤ) : (fun i => (n i : ℝ)) ∈ L :=
    ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ _).2 fun i => ⟨n i, by simp⟩
  let j (n : ι → ℤ) : L := ⟨_, hm n⟩
  have hj : Function.Injective j := fun n m h => funext fun i =>
    Int.cast_injective (α := ℝ) (congrFun (Subtype.ext_iff.1 h) i)
  have h := (ZLattice.summable_norm_rpow L (-b) (by rw [hL]; linarith)).comp_injective hj
  exact h.congr fun n => rfl

theorem summable_one_add_norm_intCast_rpow {b : ℝ} (hb : (Fintype.card ι : ℝ) < b) :
    Summable fun n : ι → ℤ => (1 + ‖fun i => (n i : ℝ)‖) ^ (-b) := by
  have hb0 : 0 < b := (Nat.cast_nonneg _).trans_lt hb
  refine (summable_norm_intCast_rpow hb).of_norm_bounded_eventually ?_
  filter_upwards [(Set.finite_singleton (0 : ι → ℤ)).compl_mem_cofinite] with n hn
  rw [Real.norm_of_nonneg (by positivity)]
  refine Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 fun h => hn (funext fun i => ?_))
    (by linarith) (by linarith)
  simpa using congrFun h i

theorem mFourier_coe_eq_cexp (m : ι → ℤ) (x : ι → ℝ) :
    mFourier m (fun i => (x i : UnitAddCircle)) = cexp (2 * π * I * ∑ i, (m i : ℂ) * x i) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem continuous_periodisation {f : (ι → ℝ) → ℂ} (hf : Continuous f) {C b : ℝ}
    (hb : (Fintype.card ι : ℝ) < b) (hC : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-b)) :
    Continuous fun x : ι → ℝ => ∑' n : ι → ℤ, f (x + fun i => (n i : ℝ)) := by
  have hb0 : 0 < b := (Nat.cast_nonneg _).trans_lt hb
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  rw [continuous_iff_continuousAt]
  intro x₀
  set R := ‖x₀‖ + 1
  have hR : 0 < R := by positivity
  refine ContinuousOn.continuousAt (s := Metric.ball 0 R) ?_
    (Metric.isOpen_ball.mem_nhds (by simp [R]))
  refine continuousOn_tsum (fun n => (hf.comp (by fun_prop)).continuousOn)
    ((summable_one_add_norm_intCast_rpow hb).mul_left (C * (1 + R) ^ b)) fun n x hx => ?_
  refine (hC _).trans ?_
  rw [mul_assoc]
  gcongr
  rw [mem_ball_zero_iff] at hx
  set y : ι → ℝ := fun i => (n i : ℝ)
  have h1 : ‖y‖ ≤ ‖x + y‖ + ‖x‖ := by simpa using norm_sub_le (x + y) x
  have h2 : (1 + ‖y‖) / (1 + R) ≤ 1 + ‖x + y‖ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (x + y)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (x := 1 + R) (by positivity),
    div_inv_eq_mul, mul_comm]

theorem tsum_eq_tsum_fourier_pi {f : (ι → ℝ) → ℂ} (hf : Continuous f) {C b : ℝ}
    (hb : (Fintype.card ι : ℝ) < b) (hC : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-b))
    (hs : Summable fun m : ι → ℤ => ∫ y, cexp (-(2 * π * I * ∑ i, (m i : ℂ) * y i)) * f y)
    (x : ι → ℝ) :
    ∑' n : ι → ℤ, f (x + fun i => (n i : ℝ)) =
      ∑' m : ι → ℤ, (∫ y, cexp (-(2 * π * I * ∑ i, (m i : ℂ) * y i)) * f y) *
        cexp (2 * π * I * ∑ i, (m i : ℂ) * x i) := by
  let G (x : ι → ℝ) : ℂ := ∑' n : ι → ℤ, f (x + fun i => (n i : ℝ))
  have hG : Continuous G := continuous_periodisation hf hb hC
  let p (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)
  have hp : IsOpenQuotientMap p :=
    IsOpenQuotientMap.piMap fun _ : ι => QuotientAddGroup.isOpenQuotientMap_mk
  let F₀ (y : UnitAddTorus ι) : ℂ := G (Function.surjInv hp.surjective y)
  have hF (x : ι → ℝ) : F₀ (p x) = G x := by
    have h := Function.surjInv_eq hp.surjective (p x)
    set x' := Function.surjInv hp.surjective (p x)
    have (i : ι) : ∃ k : ℤ, x' i = x i + k := by
      obtain ⟨k, hk⟩ := QuotientAddGroup.eq_iff_sub_mem.1 (congrFun h i)
      exact ⟨k, by simp at hk; linarith⟩
    choose k hk using this
    change G x' = G x
    simp only [G]
    rw [← (Equiv.addLeft k).tsum_eq fun n : ι → ℤ => f (x + fun i => (n i : ℝ))]
    refine tsum_congr fun n => congrArg f (funext fun i => ?_)
    simp [hk, add_assoc]
  let F : C(UnitAddTorus ι, ℂ) :=
    ⟨F₀, hp.isQuotientMap.continuous_iff.2 (by rwa [show F₀ ∘ p = G from funext hF])⟩
  have hi : Integrable f := by
    refine ((integrable_one_add_norm (E := ι → ℝ) (μ := volume) (r := b)
      (by simpa using hb)).const_mul C).mono' hf.aestronglyMeasurable (.of_forall hC)
  have hcoef (m : ι → ℤ) : mFourierCoeff F m =
      ∫ y, cexp (-(2 * π * I * ∑ i, (m i : ℂ) * y i)) * f y := by
    let e (y : ι → ℝ) : ℂ := mFourier (-m) (p y)
    have he (y : ι → ℝ) : e y = cexp (-(2 * π * I * ∑ i, (m i : ℂ) * y i)) := by
      simp [e, p, mFourier_coe_eq_cexp]
    have hn (y : ι → ℝ) : ‖e y‖ = 1 := by simp [e, mFourier, Circle.norm_coe]
    have hadd (y : ι → ℝ) (n : ι → ℤ) : e (y + fun i => (n i : ℝ)) = e y := by
      simp only [e]
      congr 1
      funext i
      simp [p]
    have hec : Continuous e := (mFourier (-m)).continuous.comp hp.continuous
    have hie : Integrable fun y => e y * f y :=
      hi.norm.mono' (hec.mul hf).aestronglyMeasurable (.of_forall fun y => by simp [hn])
    have h1 := hasSum_integral_cube hie
    have h2 := hasSum_integral_of_summable_integral_norm
      (μ := volume.restrict {x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1})
      (F := fun (n : ι → ℤ) y => e (y + fun i => (n i : ℝ)) * f (y + fun i => (n i : ℝ)))
      (fun n => (hie.comp_add_right _).integrableOn) (hasSum_integral_cube hie.norm).summable
    rw [← funext fun y => congrArg (· * f y) (he y), h1.unique h2,
      mFourierCoeff_eq_integral _ _ 0]
    simp only [Pi.zero_apply, zero_add, hadd, tsum_mul_left, smul_eq_mul]
    congr 1 with y
    exact congrArg _ (hF y)
  have := hasSum_mFourier_series_apply_of_summable (f := F) (by rwa [funext hcoef]) (p x)
  change G x = _
  rw [← hF x]
  refine this.tsum_eq.symm.trans (tsum_congr fun m => ?_)
  rw [hcoef, smul_eq_mul, mFourier_coe_eq_cexp]

end Science.HeckeCharacters
