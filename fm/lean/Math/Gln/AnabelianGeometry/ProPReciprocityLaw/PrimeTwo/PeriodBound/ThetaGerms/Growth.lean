import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ThetaGerms.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SiegelChart.Existence

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

open Filter Topology MvPowerSeries MumfordTateTateForms.LG ProP.Family
open ProP.Count (Mat)
open Two.Comparison (heatOperator heisenberg)
open Complex (I)
open scoped NNReal

variable (ι : ℂ ≃+* ℂ_[2]) {σ τ J : Type} {g : ℕ}

namespace Germs

theorem nnnorm_two : ‖(2 : ℂ_[2])‖₊ = 2⁻¹ := NNReal.eq <| by
  simpa [map_ofNat] using (norm_algebraMap' ℂ_[2] ((2 : ℕ) : ℚ_[2])).trans Padic.norm_p

theorem nnnorm_odd {N : ℕ} (h : Odd N) : ‖(N : ℂ_[2])‖₊ = 1 := NNReal.eq <| by
  simpa using (norm_algebraMap' ℂ_[2] (N : ℚ_[2])).trans (Padic.norm_natCast_eq_one_iff.2 h.coprime_two_left)

theorem nnnorm_factorial_inv_le (j : ℕ) : ‖ι (j.factorial : ℂ)⁻¹‖₊ ≤ 2 ^ j := by
  simpa [← NNReal.coe_le_coe] using Two.Comparison.norm_factorial_inv_le_prime_pow (K := ℂ_[2]) 2 j

def Grows (D M : ℝ≥0) (f : MvPowerSeries σ ℂ) : Prop := ∀ d, ‖ι (coeff d f)‖₊ ≤ M * D ^ d.degree

variable {D D' M M' e : ℝ≥0} {f f' : MvPowerSeries σ ℂ}

theorem grows_monomial {d : σ →₀ ℕ} {a : ℂ} (h : ‖ι a‖₊ ≤ M * D ^ d.degree) : Grows ι D M (monomial d a) := by
  intro d'
  obtain rfl | ne := eq_or_ne d' d
  · simpa
  · simp [coeff_monomial_ne ne]

theorem grows_one : Grows ι D 1 (1 : MvPowerSeries σ ℂ) := grows_monomial ι (d := 0) (a := 1) (by simp)

theorem grows_exp : Grows ι 2 1 (PowerSeries.exp ℂ) := fun d => by
  rw [← PowerSeries.coeff_def rfl]
  simpa [Finsupp.degree_eq_sum] using nnnorm_factorial_inv_le ι (d ())

namespace Grows
variable {ι}

theorem mono (h : Grows ι D M f) (hD : D ≤ D') (hM : M ≤ M') : Grows ι D' M' f :=
  fun d => (h d).trans (by gcongr)

theorem add (h : Grows ι D M f) (h' : Grows ι D M f') : Grows ι D M (f + f') := fun d => by
  rw [map_add, map_add]
  exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (h d) (h' d))

theorem sum {s : Finset J} {f : J → MvPowerSeries σ ℂ} (h : ∀ j, Grows ι D M (f j)) :
    Grows ι D M (∑ j ∈ s, f j) :=
  Finset.sum_induction _ _ (fun _ _ => add) (by simp [Grows]) fun j _ => h j

theorem smul (h : Grows ι D M f) {a : ℂ} (ha : ‖ι a‖₊ ≤ e) : Grows ι D (e * M) (a • f) := fun d => by
  rw [coeff_smul, map_mul, nnnorm_mul, mul_assoc]
  exact mul_le_mul' ha (h d)

theorem mul (h : Grows ι D M f) (h' : Grows ι D M' f') : Grows ι D (M * M') (f * f') := fun d => by
  classical
  rw [coeff_mul, map_sum]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun x hx => ?_
  rw [map_mul, nnnorm_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, map_add, pow_add, mul_mul_mul_comm]
  exact mul_le_mul' (h _) (h' _)

theorem prod (s : Finset J) {M : J → ℝ≥0} {f : J → MvPowerSeries σ ℂ} (h : ∀ j, Grows ι D (M j) (f j)) :
    Grows ι D (∏ j ∈ s, M j) (∏ j ∈ s, f j) :=
  Finset.prod_hom_rel (r := Grows ι D) (grows_one ι) fun j _ _ => (h j).mul

theorem pow (h : Grows ι D M f) (k : ℕ) : Grows ι D (M ^ k) (f ^ k) := by
  simpa using prod (.range k) fun _ => h

theorem subst (h : Grows ι D M f) {a : σ → MvPowerSeries τ ℂ} (ha : HasSubst a)
    (small : ∀ i, Grows ι D' e (a i)) (le : D * e ≤ 1) : Grows ι D' M (subst a f) := fun d => by
  rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha f d), map_sum]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun α _ => ?_
  refine ((prod α.support fun i => (small i).pow (α i)).smul (h α)).mono le_rfl ?_ d
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, mul_assoc, ← mul_pow]
  exact mul_le_of_le_one_right' (pow_le_one' le _)

theorem pderiv (h : Grows ι D M f) (j : σ) : Grows ι D (D * M) (pderiv j f) := fun d => by
  rw [coeff_pderiv, map_mul, nnnorm_mul, ← Nat.cast_succ, map_natCast]
  refine (mul_le_mul' (h _) (IsUltrametricDist.nnnorm_natCast_le_one ..)).trans_eq ?_
  rw [map_add, Finsupp.degree_single]
  ring

end Grows

theorem eventually_grows_rowForm (T : Mat (g + g) ℂ) (he : 0 < e) :
    ∀ᶠ D in atTop, ∀ i, Grows ι D e (rowForm T i) := by
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop (‖ι (T i j)‖₊ / e)]
    with D hD i
  refine .sum fun j => ?_
  rw [← smul_eq_C_mul, X, ← map_smul]
  exact grows_monomial ι (by simpa using (div_le_iff₀' he).1 (hD i j))

theorem eventually_grows_frameJet (T : Mat (g + g) ℂ) (hD : 0 < D) :
    ∀ᶠ D' in atTop, ∀ M f, Grows ι D M f → Grows ι D' M (frameJet T f) := by
  filter_upwards [eventually_grows_rowForm ι T (inv_pos.2 hD), eventually_grows_rowForm ι T (inv_pos.2 two_pos)]
    with D' small half M f h
  have form : Grows ι D' (2 * (2⁻¹ * 2⁻¹)) (gaussForm T) := by
    rw [gaussForm, ← smul_eq_C_mul]
    exact (Grows.sum fun _ => (half _).mul (half _)).smul (by simp [map_ofNat, nnnorm_two])
  exact one_mul M ▸ ((grows_exp ι).subst (hasSubst_gaussForm T) (fun _ => form) (by simp)).mul
    (h.subst (hasSubst_rowForm T) (fun _ => small _) mul_inv_le_one)

theorem eventually_grows_heatOperator (g : ℕ) : ∀ᶠ D in atTop, ∃ K : ℝ≥0, ∀ (S : Mat g ℂ) e M f,
    (∀ i j, ‖ι (S i j)‖₊ ≤ e) → Grows ι D M f → ∀ j, Grows ι D ((e * K) ^ j * M) ((heatOperator S ^ j) f) := by
  filter_upwards [eventually_grows_rowForm ι (heisenberg g) one_pos, eventually_ge_atTop 1] with D row one
  have weyl {M f} (h : Grows ι D M f) (j) : Grows ι D (D * M) (Two.Comparison.weyl (heisenberg g) j f) := by
    simp only [Two.Comparison.weyl_apply, Two.Comparison.act_apply, smul_eq_C_mul]
    exact (h.pderiv j).add (((row j).mono le_rfl one).mul h)
  refine ⟨‖ι (4 * Real.pi * I)⁻¹‖₊ * D ^ 2, fun S e M f hS h j => ?_⟩
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ' (heatOperator S), Module.End.mul_apply]
    generalize (heatOperator S ^ j) f = f' at ih
    simp only [heatOperator, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
    refine .sum fun a => .sum fun b => ((weyl (weyl ih _) _).smul le_rfl).mono le_rfl ?_
    grw [div_eq_mul_inv, map_mul, nnnorm_mul, hS]
    exact le_of_eq (by ring)

theorem exists_grows_chartTheta_jets (bounded : DerivativesAreBounded) {K₀ n l} {Φ : Raw K₀ n g}
    (std : MumfordTateTateForms.LG.Std Φ K₀ l) (w : Φ.T) : ∃ c : ℕ, ∀ N, Odd N → ∀ m i,
      Grows ι (2 * 2 ^ c) (2 ^ c) (MumfordTateTateForms.tc (Φ.Ψ i (MumfordTateTateForms.rq N (8 • m)) w)) := by
  let O := (NormedField.valuation (K := ℂ_[2])).integer
  let φ : BaseFunction Φ →+* ℂ_[2] := ι.toRingHom.comp (Pi.evalRingHom _ w)
  have mem (f) : f ∈ O.comap φ ↔ ‖ι (f w)‖₊ ≤ 1 := .rfl
  have scaled (k : ℕ) (f) : 2 ^ k * f ∈ O.comap φ ↔ ‖ι (f w)‖₊ ≤ 2 ^ k := by
    rw [mem]
    simp [map_ofNat, nnnorm_two, inv_mul_le_iff₀]
  obtain ⟨c, hc⟩ := bounded _ _ _ _ Φ std (O.comap φ) fun f _ =>
    (pow_unbounded_of_one_lt ‖ι (f w)‖₊ one_lt_two).imp fun k hk => (scaled k f).2 hk.le
  refine ⟨c, fun N hN m i α => ?_⟩
  have int := hc.jets N hN ((mem _).2 (by simp [cst, nnnorm_odd hN])) m i α 0
  rw [coordDeriv_index_zero std.fam, map_zero, add_zero] at int
  have le := (scaled _ _).1 ((Valuation.integer.integers _).mem_of_integral
    (int.map_of_comp_eq (φ.restrict (O.comap φ) O fun _ => id) φ rfl))
  rw [coeff_taylorSeries_chartTheta w.2, map_mul, nnnorm_mul, Nat.cast_prod, ← Finset.prod_inv_distrib, map_prod, nnnorm_prod]
  refine (mul_le_mul' (Finset.prod_le_prod' fun k _ => nnnorm_factorial_inv_le ι (α k)) le).trans_eq ?_
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  ring

end Germs

open Germs

theorem jetsAreBounded (bounded : DerivativesAreBounded) : JetsAreBounded ι := by
  intro g Ω hg h
  obtain ⟨K₀, n, Φ, Z, hS, -, hF, w, hw, rfl⟩ := exists_chart (l := 3) (by decide) hg h
  obtain ⟨β, ν, -, jets⟩ := jetsInChart hS hF
  obtain ⟨hν, -, jets⟩ := jets w hw
  obtain ⟨c, hc⟩ := exists_grows_chartTheta_jets ι bounded ⟨hF, le_rfl, hS.fin⟩ ⟨w, hw⟩
  obtain ⟨D, hD, le⟩ := ((eventually_grows_frameJet ι (D := 2 * 2 ^ c) ((2 * Real.pi * I : ℂ) • Φ.per w * 1)
    (by positivity)).and (eventually_ge_atTop (‖ι (ν w)⁻¹‖₊ * 2 ^ c))).exists
  refine ⟨D, fun N hN m => β.surjective.forall.2 fun i d => ?_⟩
  have := ((hD _ _ (hc N hN m i)).smul le_rfl).mono le_rfl le d
  rwa [← jets, inv_smul_smul₀ hν, ← pow_succ'] at this

theorem transportsAreNear (bounded : JetsAreBounded ι) : TransportsAreNear ι := by
  intro g Ω hg h
  obtain ⟨B, hB⟩ := bounded g Ω hg h
  lift B to ℝ≥0 using by simpa using (norm_nonneg _).trans (hB 1 odd_one 0 0 0)
  obtain ⟨D, ⟨K, heat⟩, le⟩ := ((eventually_grows_heatOperator ι g).and (eventually_ge_atTop B)).exists
  refine ⟨D, fun δ hδ => ?_⟩
  lift δ to ℝ≥0 using hδ.le
  have small (a b : ℝ≥0) (hb : 0 < b) : ∀ᶠ e in 𝓝 0, 2 * (e * K) * a ≤ b :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const hb
  obtain ⟨e, he, one, near⟩ := ((small 1 1 one_pos).and (small B δ hδ)).exists_gt
  refine ⟨e, he, fun Ω' t N hN m β d => ?_⟩
  have jet : Grows ι B B (thetaJet Ω 1 N m β) := fun d => pow_succ' B _ ▸ hB N hN m β d
  have sum := (hasSum_nat_add_iff' 1).2 (t.jets N hN m β d)
  simp only [Two.Comparison.iteratedDeriv_thetaJet h, Finset.sum_range_one, pow_zero, Module.End.one_apply,
    Nat.factorial_zero, Nat.cast_one, div_one] at sum
  rw [map_sub, ← sum.tsum_eq]
  refine IsUltrametricDist.nnnorm_tsum_le_of_forall_le (C := δ * D ^ d.degree) fun j => ?_
  rw [div_eq_inv_mul, ← coeff_smul]
  refine ((heat t.step e _ _ t.small (jet.mono le le_rfl) _).smul (nnnorm_factorial_inv_le ι _)).mono le_rfl ?_ d
  rw [← mul_assoc, ← mul_pow, pow_succ, mul_assoc]
  exact mul_le_of_le_one_of_le (pow_le_one' (by simpa using one) _) near

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
