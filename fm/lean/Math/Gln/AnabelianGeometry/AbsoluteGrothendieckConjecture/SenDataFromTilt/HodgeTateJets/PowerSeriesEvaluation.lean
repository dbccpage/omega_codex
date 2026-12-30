import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.ActionIsometry
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.TaylorCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.PointLimits

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.SenOperatorRankOne.Stmt
  Finsupp

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Ev

variable {r : ℝ} {x : ℂ_[p]}

theorem summable_coeff_mul_pow_of_mem_tateAlgebra (hx : ‖x‖ ≤ r) {f : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    Summable (fun k : ℕ => coeff (Finsupp.single 0 k) f * x ^ k) :=
  seriesEvalInVariable_summable 0 hx hf

theorem seriesEvalCp_add (hx : ‖x‖ ≤ r) {f h : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) (hh : h ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    seriesEvalCp x (f + h) = seriesEvalCp x f + seriesEvalCp x h :=
  seriesEvalInVariable_add 0 hx hf hh

theorem seriesEvalCp_sub (hx : ‖x‖ ≤ r) {f h : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) (hh : h ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    seriesEvalCp x (f - h) = seriesEvalCp x f - seriesEvalCp x h :=
  seriesEvalInVariable_sub 0 hx hf hh

theorem seriesEvalCp_C_mul (x c : ℂ_[p]) (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    seriesEvalCp x (C c * f) = c * seriesEvalCp x f :=
  seriesEvalInVariable_C_mul 0 x c f

theorem seriesEvalCp_one (x : ℂ_[p]) : seriesEvalCp x (1 : MvPowerSeries (Fin 1) ℂ_[p]) = 1 :=
  seriesEvalInVariable_one 0 x

theorem seriesEvalCp_C (x c : ℂ_[p]) : seriesEvalCp x (C c : MvPowerSeries (Fin 1) ℂ_[p]) = c := by
  have := seriesEvalCp_C_mul x c 1
  rwa [mul_one, seriesEvalCp_one, mul_one] at this

theorem seriesEvalCp_X (x : ℂ_[p]) : seriesEvalCp x (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) = x := by
  unfold seriesEvalCp
  rw [tsum_eq_single 1]
  · rw [coeff_X, if_pos rfl, one_mul, pow_one]
  · intro k hk
    rw [coeff_X, if_neg, zero_mul]
    intro h
    exact hk ((Finsupp.single_injective (0 : Fin 1)) h)

theorem seriesEvalCp_zero_eq_constantCoeff (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    seriesEvalCp (0 : ℂ_[p]) f = constantCoeff f := by
  unfold seriesEvalCp
  rw [tsum_eq_single 0]
  · rw [pow_zero, mul_one, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply]
  · intro k hk
    rw [zero_pow hk, mul_zero]

theorem seriesEvalCp_mul (hx : ‖x‖ ≤ r) {f h : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) (hh : h ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    seriesEvalCp x (f * h) = seriesEvalCp x f * seriesEvalCp x h := by
  have sf := summable_coeff_mul_pow_of_mem_tateAlgebra hx hf
  have sh := summable_coeff_mul_pow_of_mem_tateAlgebra hx hh
  set F : ℕ → ℂ_[p] := fun k => coeff (Finsupp.single 0 k) f * x ^ k with hF
  set G : ℕ → ℂ_[p] := fun k => coeff (Finsupp.single 0 k) h * x ^ k with hG
  have t1 : Tendsto F cofinite (𝓝 0) := sf.tendsto_cofinite_zero
  have t2 : Tendsto G cofinite (𝓝 0) := sh.tendsto_cofinite_zero
  have t3 : Tendsto (fun ij : ℕ × ℕ => F ij.1 * G ij.2) cofinite (𝓝 0) :=
    tendsto_mul_cofinite_nhds_zero t1 t2
  have hfg : Summable fun ij : ℕ × ℕ => F ij.1 * G ij.2 :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero t3
  show ∑' k : ℕ, coeff (Finsupp.single 0 k) (f * h) * x ^ k = (∑' k, F k) * ∑' k, G k
  rw [Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal sf sh hfg]
  congr 1
  funext n
  rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.coeff_single_mul_eq_sum_antidiagonal, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [← hij, pow_add, hF, hG]
  ring

theorem seriesEvalCp_pow (hx : ‖x‖ ≤ r) {f : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) (k : ℕ) : seriesEvalCp x (f ^ k) = seriesEvalCp x f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, seriesEvalCp_one]
  | succ k ih => rw [pow_succ, seriesEvalCp_mul hx (Subring.pow_mem _ hf k) hf, ih, pow_succ]

theorem seriesEvalCp_sum (hx : ‖x‖ ≤ r) {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries (Fin 1) ℂ_[p])
    (hF : ∀ j ∈ s, F j ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    seriesEvalCp x (∑ j ∈ s, F j) = ∑ j ∈ s, seriesEvalCp x (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have := seriesEvalCp_C x 0
    rwa [map_zero] at this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      seriesEvalCp_add hx (hF a (Finset.mem_insert_self a s))
        (Subring.sum_mem _ fun j hj => hF j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hF j (Finset.mem_insert_of_mem hj)]

theorem norm_seriesEvalCp_le_polyradiusGaussNorm (hx : ‖x‖ ≤ r) {f : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) : ‖seriesEvalCp x f‖ ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f :=
  seriesEvalInVariable_le 0 hx hf

theorem pderiv_c (f : MvPowerSeries (Fin 1) ℂ_[p]) (k : ℕ) :
    oneVarMvSeriesCoeff (pderiv (R := ℂ_[p]) 0 f) k = oneVarMvSeriesCoeff f (k + 1) * ((k : ℂ_[p]) + 1) := by
  unfold oneVarMvSeriesCoeff
  rw [coeff_pderiv, ← Finsupp.single_add, Finsupp.single_eq_same]

theorem hodgeTateJet_pderiv_mem (hr : 0 < r) {f : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    pderiv (R := ℂ_[p]) 0 f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (pderiv (R := ℂ_[p]) 0 f) ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f / r := by
  have hle : ∀ n : ℕ, ‖oneVarMvSeriesCoeff (pderiv (R := ℂ_[p]) 0 f) n‖ * r ^ n ≤ ‖oneVarMvSeriesCoeff f (n + 1)‖ * r ^ (n + 1) / r := by
    intro n
    have h1 : ‖((n : ℂ_[p]) + 1)‖ ≤ 1 := by
      have := ultrametric_norm_natCast_le_one₂ (Cp := ℂ_[p]) (n + 1)
      rwa [Nat.cast_succ] at this
    rw [pderiv_c, norm_mul, pow_succ, mul_div_assoc, mul_div_cancel_right₀ _ hr.ne']
    calc ‖oneVarMvSeriesCoeff f (n + 1)‖ * ‖((n : ℂ_[p]) + 1)‖ * r ^ n ≤ ‖oneVarMvSeriesCoeff f (n + 1)‖ * 1 * r ^ n := by
          gcongr
      _ = ‖oneVarMvSeriesCoeff f (n + 1)‖ * r ^ n := by rw [mul_one]
  refine ⟨?_, ?_⟩
  · rw [mem_tateAlgebraEqualRadius_iff_tendsto]
    have ht := ((mem_tateAlgebraEqualRadius_iff_tendsto r f).1 hf).comp (tendsto_add_atTop_nat 1)
    have ht2 := ht.div_const r
    rw [zero_div] at ht2
    exact squeeze_zero (fun n => by positivity) hle ht2
  · exact discGaussNorm_le_of_forall_coeff r _ (div_nonneg (discGaussNorm_nonneg r f) hr.le) _ fun n =>
      (hle n).trans (div_le_div_of_nonneg_right (norm_oneVarCoeff_mul_pow_le_gaussNorm r f hf (n + 1)) hr.le)

theorem seriesEvalCp_map_toRingHom_eq_smul (hx : ‖x‖ ≤ r) (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) (hσx : σ • x = x)
    {f : MvPowerSeries (Fin 1) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    seriesEvalCp x (map (MulSemiringAction.toRingHom (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) ℂ_[p] σ) f) =
      σ • seriesEvalCp x f := by
  have hc : Continuous (MulSemiringAction.toRingHom (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) ℂ_[p] σ) := by
    refine AddMonoidHomClass.continuous_of_bound _ 1 fun a => ?_
    rw [one_mul]
    exact ((rankOneBaseCp p).isom σ a).le
  have key := (summable_coeff_mul_pow_of_mem_tateAlgebra hx hf).map_tsum (MulSemiringAction.toRingHom (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) ℂ_[p] σ) hc
  unfold seriesEvalCp
  rw [show σ • (∑' k : ℕ, coeff (Finsupp.single 0 k) f * x ^ k) =
    MulSemiringAction.toRingHom (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) ℂ_[p] σ
      (∑' k : ℕ, coeff (Finsupp.single 0 k) f * x ^ k) from rfl, key]
  congr 1
  funext k
  rw [coeff_map, map_mul, map_pow]
  congr 2
  exact hσx.symm

end Ev

end

end AbsoluteGrothendieck.SenDataFromTilt.J
