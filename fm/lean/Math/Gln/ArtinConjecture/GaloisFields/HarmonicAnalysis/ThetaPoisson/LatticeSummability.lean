import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.MaximalCoordinate
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix Complex MeasureTheory
open scoped Nat
noncomputable section
namespace ArtinGaloisProofs.ThetaPoissonAsymptotics
variable {J : Type} [Fintype J] [DecidableEq J] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma continuous_monomial_gaussian (d : J →₀ ℕ) (H : J → J → ℂ) (r : ℝ) : Continuous (ga d H r) := by
  unfold ga mo
  simp only [ArtinSoluble.Z.K.herm, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  fun_prop

lemma f_bound (d : J →₀ ℕ) (H : J → J → ℂ) (x w : J → ℂ) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (T : ℕ) (K : ℝ)
    (hK : ∀ v : J → ℂ, ‖Phi d H 1 v w 0‖ * (1 + ‖v‖) ^ T ≤ K) (l : J → ℂ) :
    ‖ga d H r (x + l)‖ ≤ (Real.sqrt r ^ (∑ j ∈ d.support, d j))⁻¹ * K * (1 / (1 + ‖Real.sqrt r • (x + l)‖) ^ T) := by
  have := iter_bound d H x w 0 r hr0 hr1 (by norm_num) 0 T K (fun v ζ hζ => by
    have : ζ = 0 := by simpa using hζ
    subst this; exact hK v) l
  simp only [Function.iterate_zero, id, pow_zero, one_mul] at this
  calc _ ≤ _ := this
    _ = _ := by ring

lemma f_int (d : J →₀ ℕ) (H : J → J → ℂ) (x w : J → ℂ) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (T : ℕ)
    (hT : Module.finrank ℝ (J → ℂ) < T) (K : ℝ)
    (hK : ∀ v : J → ℂ, ‖Phi d H 1 v w 0‖ * (1 + ‖v‖) ^ T ≤ K) :
    Integrable (fun l => ga d H r (x + l)) :=
  Integrable.mono' ((int_major x _ (Real.sqrt_pos.2 hr0) T hT).1.const_mul _)
    ((continuous_monomial_gaussian d H r).comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun l => f_bound d H x w r hr0 hr1 T K hK l)

lemma fourierCoeff_bound (b : Module.Basis ι ℝ (J → ℂ)) (d : J →₀ ℕ) (H : J → J → ℂ) (x : J → ℂ) (r : ℝ) (hr0 : 0 < r)
    (hr1 : r ≤ 1) (k : ι → ℤ) (i : ι) (hk : k i ≠ 0) (N T : ℕ) (hT : Module.finrank ℝ (J → ℂ) < T) (K : ℝ)
    (hK : ∀ v : J → ℂ, ∀ ζ : ℂ, ‖ζ‖ ≤ 2 * N → ‖Phi d H 1 v (b i) ζ‖ * (1 + ‖v‖) ^ T ≤ K) :
    ‖cf b volume k (fun l => ga d H r (x + l))‖ ≤ (1 / (2 * |(k i : ℝ)|)) ^ N * Real.sqrt r ^ N *
      ((Real.sqrt r ^ (∑ j ∈ d.support, d j))⁻¹ * K) *
      ((Real.sqrt r ^ Module.finrank ℝ (J → ℂ))⁻¹ * ∫ l : J → ℂ, 1 / (1 + ‖l‖) ^ T) / 2 ^ N := by
  set s := Real.sqrt r with hs
  have s0 : 0 < s := Real.sqrt_pos.2 hr0
  have hmaj := int_major x s s0 T hT
  have hf := f_int d H x (b i) r hr0 hr1 T hT K fun v => hK v 0 (by simp)
  obtain ⟨_, hcf⟩ := fourierCoeff_iterate_translateDifference b volume k i hk hf N
  have ki : (1 : ℝ) ≤ |(k i : ℝ)| := by
    have : (1 : ℝ) ≤ |(k i : ℤ)| := by exact_mod_cast Int.one_le_abs hk
    simpa using this
  have hh : |(1 / (2 * (k i : ℝ)))| = 1 / (2 * |(k i : ℝ)|) := by rw [abs_div, abs_one, abs_mul, abs_two]
  have hh2 : |(1 / (2 * (k i : ℝ)))| ≤ 1 / 2 := by
    rw [hh]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have bound : ‖cf b volume k ((TranslateDifference ((1 / (2 * k i) : ℝ) • b i))^[N] fun l => ga d H r (x + l))‖ ≤
      (|(1 / (2 * (k i : ℝ)))| * s) ^ N * ((s ^ (∑ j ∈ d.support, d j))⁻¹ * K) *
        ((s ^ Module.finrank ℝ (J → ℂ))⁻¹ * ∫ l : J → ℂ, 1 / (1 + ‖l‖) ^ T) := by
    unfold cf
    refine (norm_integral_le_of_norm_le (hmaj.1.const_mul ((|(1 / (2 * (k i : ℝ)))| * s) ^ N *
      ((s ^ (∑ j ∈ d.support, d j))⁻¹ * K))) (ae_of_all _ fun l => ?_)).trans (le_of_eq ?_)
    · rw [norm_mul, ClassFieldsTheory.Th.norm_torusChar, mul_one]
      have := iter_bound d H x (b i) (1 / (2 * (k i : ℝ))) r hr0 hr1 hh2 N T K hK l
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [integral_const_mul, hmaj.2]
  have e : cf b volume k (fun l => ga d H r (x + l)) =
      cf b volume k ((TranslateDifference ((1 / (2 * k i) : ℝ) • b i))^[N] fun l => ga d H r (x + l)) / 2 ^ N := by
    rw [hcf]; field_simp
  rw [e, norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp]
  calc _ ≤ _ / 2 ^ N := div_le_div_of_nonneg_right bound (by positivity)
    _ = _ := by rw [hh, mul_pow]

lemma ofZLatticeBasis_equivFun_symm_intCast {Λ : Submodule ℤ (J → ℂ)} [DiscreteTopology Λ] [IsZLattice ℝ Λ] (b₀ : Module.Basis ι ℤ Λ) (k : ι → ℤ) :
    (b₀.ofZLatticeBasis ℝ Λ).equivFun.symm (fun i => (k i : ℝ)) = ((b₀.equivFun.symm k : Λ) : J → ℂ) := by
  simp only [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul, Module.Basis.ofZLatticeBasis_apply]
  exact Finset.sum_congr rfl fun i _ => Int.cast_smul_eq_zsmul ℝ (k i) _

lemma lat_sum {Λ : Submodule ℤ (J → ℂ)} [DiscreteTopology Λ] [IsZLattice ℝ Λ] (b₀ : Module.Basis ι ℤ Λ) (T : ℕ)
    (hT : Module.finrank ℤ Λ < T) :
    Summable fun k : ι → ℤ => 1 / (1 + ‖(b₀.ofZLatticeBasis ℝ Λ).equivFun.symm (fun i => (k i : ℝ))‖) ^ T := by
  simp only [ofZLatticeBasis_equivFun_symm_intCast]
  have hs : Summable fun y : Λ => 1 / (1 + ‖(y : J → ℂ)‖) ^ T := by
    refine Summable.of_norm_bounded_eventually (ZLattice.summable_norm_sub_zpow Λ (-(T : ℤ)) (by omega) 0) ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : Λ)).subset fun z hz => ?_
    simp only [Set.mem_ofPred_eq, not_le] at hz
    simp only [Set.mem_singleton_iff]
    by_contra hne
    have t0 : 0 < ‖(z : J → ℂ)‖ := norm_pos_iff.2 fun h => hne (Subtype.ext h)
    rw [sub_zero, _root_.zpow_neg, zpow_natCast, Real.norm_of_nonneg (by positivity)] at hz
    have : 1 / (1 + ‖(z : J → ℂ)‖) ^ T ≤ (‖(z : J → ℂ)‖ ^ T)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ t0.le (by linarith) T)
    linarith
  exact (b₀.equivFun.symm.toEquiv.summable_iff (f := fun y : Λ => 1 / (1 + ‖(y : J → ℂ)‖) ^ T)).2 hs

end ArtinGaloisProofs.ThetaPoissonAsymptotics
