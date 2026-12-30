import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Evaluation.Limit
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.CompleteDiscreteValuationRing
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness

noncomputable section
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
open Filter Topology IsUltrametricDist
open MvPowerSeries (coeff pderiv rescale X coeff_rescale)
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

variable (p d) in
abbrev PS : Type := MvPowerSeries (Fin d) ℂ_[p]

@[elab_as_elim] theorem ind_succ {P : (Fin d →₀ ℕ) → Prop} (zero : P 0) (succ : ∀ m σ, P m → P (m + .single σ 1)) (m) : P m := by
  refine m.induction₂ zero fun σ n m _ _ h => n.rec (by simpa) fun n ih => ?_
  simpa [add_assoc] using succ _ σ ih

theorem norm_fact (k : ℕ) : ‖(p : ℂ_[p])‖ ^ k ≤ ‖(k ! : ℂ_[p])‖ := by
  rw [norm_nat, norm_nat, ← norm_pow, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation (by simp [k.factorial_ne_zero]),
    Padic.valuation_natCast]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by have := padicValNat_factorial_le p k; omega)

theorem norm_add_le_of_le₄ {a b : ℂ_[p]} {C} (h : ‖a‖ ≤ C) (k : ‖b‖ ≤ C) : ‖a + b‖ ≤ C := (norm_add_le_max _ _).trans (max_le h k)

theorem norm_sub_le_of_ultrametric {a b c : ℂ_[p]} {C} (h : ‖a - b‖ ≤ C) (k : ‖b - c‖ ≤ C) : ‖a - c‖ ≤ C := by simpa using norm_add_le_of_le₄ h k

variable {x y : Fin d → ℂ_[p]} {f g : PS p d} {C C' : ℝ}

def tc (m : Fin d →₀ ℕ) : PS p d →ₗ[ℂ_[p]] ℂ_[p] := (∏ σ, ((m σ)! : ℂ_[p])) • coeff m

def pd (σ : Fin d) : Module.End ℂ_[p] (PS p d) := (CompatibilityTheory.MvPowerSeries.pderiv ℂ_[p] σ).toLinearMap

theorem coeff_partialDeriv (m σ) : coeff m (pd σ f) = coeff (m + .single σ 1) f * (m σ + 1) := MvPowerSeries.coeff_pderiv ..

theorem partialDeriv_mul₂ (σ) : pd σ (f * g) = pd σ f * g + f * pd σ g := by simp [pd]; ring

theorem taylorCoeff_zero₂ : tc 0 f = coeff 0 f := by simp [tc]

theorem tc_add_single_eq_tc_partialDeriv (m σ) : tc (m + .single σ 1) f = tc m (pd σ f) := by
  have (τ : Fin d) : (((m + .single σ 1 : Fin d →₀ ℕ) τ)! : ℂ_[p]) = (if σ = τ then (m σ + 1 : ℂ_[p]) else 1) * (m τ)! := by
    split_ifs with e <;> simp [e, Nat.factorial_succ]
  simp only [tc, this, Finset.prod_mul_distrib]; simp [coeff_partialDeriv]; ring

def TwistedPartialDeriv (x : Fin d → ℂ_[p]) (σ : Fin d) : Module.End ℂ_[p] (PS p d) := (p : ℂ_[p])⁻¹ • (pd σ - x σ • 1)

theorem partialDeriv_eq_twistedPartialDeriv (x : Fin d → ℂ_[p]) (σ) : pd σ = (p : ℂ_[p]) • TwistedPartialDeriv x σ + x σ • 1 := by rw [TwistedPartialDeriv, smul_inv_smul₀ p_ne, sub_add_cancel]

inductive IsTwistedCoeffFunctional (x : Fin d → ℂ_[p]) : (PS p d →ₗ[ℂ_[p]] ℂ_[p]) → Prop
  | zero : IsTwistedCoeffFunctional x (coeff 0)
  | succ (σ) (L) : IsTwistedCoeffFunctional x L → IsTwistedCoeffFunctional x (L ∘ₗ TwistedPartialDeriv x σ)

def Bd (x : Fin d → ℂ_[p]) (C : ℝ) (f : PS p d) : Prop := ∀ L, IsTwistedCoeffFunctional x L → ‖L f‖ ≤ C

theorem Bd.dp (h : Bd x C f) (σ) : Bd x C (TwistedPartialDeriv x σ f) := fun L k => h _ (.succ σ L k)

theorem Bd.mul (h : Bd 0 C f) (k : Bd x C' g) : Bd x (C * C') (f * g) := by
  intro L l
  induction l generalizing f g with
  | zero => simpa using norm_mul_le_of_le (h _ .zero) (k _ .zero)
  | succ σ L _ ih =>
    have : TwistedPartialDeriv x σ (f * g) = TwistedPartialDeriv 0 σ f * g + f * TwistedPartialDeriv x σ g := by simp [TwistedPartialDeriv, partialDeriv_mul₂, mul_sub]; module
    rw [LinearMap.comp_apply, this, map_add]; exact norm_add_le_of_le₄ (ih (h.dp σ) k) (ih h (k.dp σ))

def ExponentialSeriesSpace (x : Fin d → ℂ_[p]) : Submodule ℂ_[p] (PS p d) where
  carrier := {f | ∃ C, Bd x C f}
  zero_mem' := ⟨0, fun _ _ => by simp⟩
  add_mem' := fun ⟨C, h⟩ ⟨C', k⟩ => ⟨C + C', fun L l => by rw [map_add]; exact norm_add_le_of_le (h L l) (k L l)⟩
  smul_mem' c _ := fun ⟨C, h⟩ => ⟨‖c‖ * C, fun L l => by rw [map_smul]; exact norm_mul_le_of_le le_rfl (h L l)⟩

theorem mul_mem_exponentialSeriesSpace : f ∈ ExponentialSeriesSpace 0 → g ∈ ExponentialSeriesSpace x → f * g ∈ ExponentialSeriesSpace x := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩

theorem bd_iff : Bd 0 C f ↔ ∀ m, ‖tc m f / (p : ℂ_[p]) ^ m.degree‖ ≤ C := by
  have e (f : PS p d) (m σ) : tc m (TwistedPartialDeriv 0 σ f) / (p : ℂ_[p]) ^ m.degree = tc (m + .single σ 1) f / (p : ℂ_[p]) ^ (m + .single σ 1).degree := by
    simp [tc_add_single_eq_tc_partialDeriv, TwistedPartialDeriv]; ring
  refine ⟨fun h m => ?_, fun h L l => ?_⟩
  · induction m using ind_succ generalizing f with
    | zero => simpa [taylorCoeff_zero₂] using h _ .zero
    | succ m σ ih => rw [← e]; exact ih (h.dp σ)
  · induction l generalizing f with
    | zero => simpa [taylorCoeff_zero₂] using h 0
    | succ σ L _ ih => exact ih (f := TwistedPartialDeriv 0 σ f) fun m => by rw [e]; exact h _

theorem rescale_mem_exponentialSeriesSpace (u : ∀ σ, ‖x σ‖ = 1) : f ∈ ExponentialSeriesSpace 0 → rescale x f ∈ ExponentialSeriesSpace 0 :=
  .imp fun _ h => bd_iff.2 fun m => by simpa [tc, u] using bd_iff.1 h m

section
variable (h : Bd x C f) (u : ∀ σ, ‖x σ‖ = 1)
include h u

theorem Bd.norm_taylorCoeff_le₂ (m) : ‖tc m f‖ ≤ C := by
  induction m using ind_succ generalizing f with
  | zero => rw [taylorCoeff_zero₂]; exact h _ .zero
  | succ m σ ih =>
    simpa [tc_add_single_eq_tc_partialDeriv, partialDeriv_eq_twistedPartialDeriv x] using norm_add_le_of_le₄ (norm_mul_le_of_le norm_p_lt.le (ih (h.dp σ))) (norm_mul_le_of_le (u σ).le (ih h))

theorem Bd.shift (m σ) (n : ℕ) : ‖tc (m + .single σ n) f - x σ ^ n * tc m f‖ ≤ ‖(n : ℂ_[p])‖ * C := by
  have (f : PS p d) : tc (m + .single σ n) f = tc m ((pd σ ^ n) f) := by
    induction n generalizing f with
    | zero => simp
    | succ n ih => rw [Finsupp.single_add, ← add_assoc, tc_add_single_eq_tc_partialDeriv, ih]; rfl
  have : tc (m + .single σ n) f = ∑ k ∈ .range (n + 1), (n.choose k * (p : ℂ_[p]) ^ k * x σ ^ (n - k)) * tc m ((TwistedPartialDeriv x σ ^ k) f) := by
    rw [this, partialDeriv_eq_twistedPartialDeriv x, ((Commute.one_right _).smul_right _).add_pow, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_pow, one_pow, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, LinearMap.smul_apply, map_smul,
      Module.End.one_apply, smul_eq_mul]
    ring
  rw [this, Finset.sum_range_succ', add_sub_assoc, sub_eq_zero.2 (by simp), add_zero]
  refine norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (h _ .zero))) fun k _ =>
    norm_mul_le_of_le ?_ (Bd.norm_taylorCoeff_le₂ (Nat.rec (motive := fun k => Bd x C ((TwistedPartialDeriv x σ ^ k) f)) h (fun k ih => by rw [pow_succ']; exact ih.dp σ) (k + 1)) u m)
  rw [norm_mul, norm_pow, u, one_pow, mul_one, norm_mul, norm_pow]
  grw [norm_fact]
  rw [← norm_mul, ← Nat.cast_mul]
  refine norm_dvd ?_
  cases n
  · simp
  · rw [Nat.factorial_succ, ← mul_assoc, ← Nat.add_one_mul_choose_eq, mul_assoc]; exact dvd_mul_right _ _

theorem Bd.kummer {n : ℕ} {δ : ℝ} (a : ‖(n : ℂ_[p])‖ ≤ δ) (b : ∀ σ, ‖x σ ^ n - 1‖ ≤ δ) {m m' : Fin d →₀ ℕ} (e : ∀ σ, m σ ≡ m' σ [MOD n]) :
    ‖tc m f - tc m' f‖ ≤ δ * C := by
  have C0 := (norm_nonneg _).trans (h _ .zero)
  have (m k : Fin d →₀ ℕ) : ‖tc (m + n • k) f - tc m f‖ ≤ δ * C := by
    induction k using ind_succ with
    | zero => simpa using mul_nonneg ((norm_nonneg _).trans a) C0
    | succ k σ ih =>
      rw [smul_add, ← add_assoc, Finsupp.smul_single_one]
      exact norm_sub_le_of_ultrametric ((h.shift u _ σ n).trans (by gcongr)) (norm_sub_le_of_ultrametric (by rw [← sub_one_mul]; exact norm_mul_le_of_le (b σ) (h.norm_taylorCoeff_le₂ u _)) ih)
  have (m : Fin d →₀ ℕ) : ‖tc m f - tc (m.mapRange (· % n) n.zero_mod) f‖ ≤ δ * C := by
    convert this _ (m.mapRange (· / n) (by simp)); ext; simp [Nat.mod_add_div]
  refine norm_sub_le_of_ultrametric (this m) ?_
  rw [norm_sub_rev, show m.mapRange (· % n) n.zero_mod = m'.mapRange (· % n) n.zero_mod from Finsupp.ext e]; exact this m'

theorem Bd.unif {ε : ℝ} (pos : 0 < ε) : ∃ n > 0, ∀ m m' : Fin d →₀ ℕ, (∀ σ, m σ ≡ m' σ [MOD n]) → dist (tc m f) (tc m' f) < ε := by
  obtain ⟨δ, d0, lt⟩ := exists_pos_mul_lt pos C
  obtain ⟨j, a, b⟩ := (((fact_zero (p := p)).eventually (eventually_norm_sub_lt _ d0)).and
    (eventually_all.2 fun σ => (Rec.LF.tendsto_pow_factorial (u σ)).eventually (eventually_norm_sub_lt _ d0))).exists
  exact ⟨j !, j.factorial_pos, fun m m' e => by
    rw [dist_eq_norm]; exact (h.kummer u (by simpa using a.le) (fun σ => (b σ).le) e).trans_lt (by rwa [mul_comm])⟩

omit h u in
theorem wt_mod {n j : ℕ} (n0 : 0 < n) (l : n ≤ j) (a : Fin d → ℕ) (σ) : wt a j σ + 1 ≡ 0 [MOD n] := by
  rw [wt_succ]; exact ((Nat.dvd_factorial n0 l).mul_left _).modEq_zero_nat

theorem Bd.exists_lim (k) : ∃ P, Lim (fun m => tc (m + k) f) P := by
  have (ε : ℝ) (pos : 0 < ε) : ∃ n, ∀ a b, ∀ i ≥ n, ∀ j ≥ n, dist (tc (wt a i + k) f) (tc (wt b j + k) f) < ε :=
    (h.unif u pos).imp fun n H a b i l j l' => H.2 _ _ fun σ =>
      (((wt_mod H.1 l a σ).trans (wt_mod H.1 l' b σ).symm).add_right_cancel' 1).add_right _
  obtain ⟨P, t⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε pos => (this ε pos).imp fun _ H => H 0 0)
  exact ⟨P, fun a => t.congr_dist (Metric.tendsto_atTop.2 fun ε pos => (this ε pos).imp fun _ H j l => by simpa using H 0 a j l j l)⟩

theorem Bd.lim_eq {k r : Fin d →₀ ℕ} (e : ∀ σ, k σ = 1 + r σ) : Lim (fun m => tc (m + k) f) (tc r f) := fun a =>
  Metric.tendsto_atTop.2 fun _ pos => (h.unif u pos).imp fun _ H j l => H.2 _ _ fun σ => by
    simpa [e, add_assoc] using (wt_mod H.1 l a σ).add_right (r σ)
end

theorem eventually_radical {t : Fin d → PS p d} (h : ∀ j, t j ∈ ExponentialSeriesSpace 0) (c : Fin d → ℂ_[p])
    (lin : ∀ j m, m.degree < 2 → c j * coeff m (t j) = coeff m (X j : PS p d)) :
    ∀ᶠ b : ℂ_[p] in 𝓝 0, b ≠ 0 → ∀ (n : ℕ) σ, ∃ (r : ℕ) (a : Fin d → PS p d), (∀ j, a j ∈ ExponentialSeriesSpace 0) ∧
      ∑ j, a j * rescale (fun _ => b) (t j) ^ n = X σ ^ r := by
  have p0 := p_ne (p := p)
  have (j : Fin d) : ∃ C, ∀ m, ‖c j * coeff m (t j)‖ ≤ C := ((ExponentialSeriesSpace 0).smul_mem (c j) (h j)).imp fun C k m => by
    refine le_trans ?_ (bd_iff.1 k m)
    rw [norm_div, le_div_iff₀' (norm_pos_iff.2 (pow_ne_zero _ p0)), tc, LinearMap.smul_apply, norm_smul, map_smul, norm_pow, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, norm_prod, smul_eq_mul]
    gcongr; exact norm_fact _
  choose C hC using this
  have ev {F : ℂ_[p] → ℝ} (c : Continuous F) (z : F 0 = 0) : ∀ᶠ b in 𝓝 0, F b ≤ 1 := (c.tendsto' _ _ z).eventually_le_const one_pos
  filter_upwards [ev (F := fun b => ‖b / p‖) (by fun_prop) (by simp),
    eventually_all.2 fun j => ev (F := fun b => ‖b / p ^ 2‖ * 1 * C j) (by fun_prop) (by simp)] with b b1 b2 b0 n σ
  let O := (NormedField.valuation (K := ℂ_[p])).valuationSubring
  have rs (b : ℂ_[p]) (m) (f : PS p d) : coeff m (rescale (fun _ => b) f) = b ^ m.degree * coeff m f := by
    simp [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MvPowerSeries (Fin d) O →+* PS p d, ∀ m f, coeff m (ψ f) = (p : ℂ_[p]) ^ m.degree * (coeff m f).1 :=
    ⟨(rescale fun _ => (p : ℂ_[p])).comp (MvPowerSeries.map O.subtype), fun _ _ => rs ..⟩
  have mem (f) : ψ f ∈ ExponentialSeriesSpace 0 := ⟨1 * 1, bd_iff.2 fun m => by
    rw [tc, LinearMap.smul_apply, hψ, smul_eq_mul, mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero _ p0), ← Nat.cast_prod]
    exact norm_mul_le_of_le (norm_natCast_le_one _ _) (coeff m f).2⟩
  have ψX (j) : ψ (X j) = (p : ℂ_[p]) • X j := by ext m; simp only [hψ, map_smul, MvPowerSeries.coeff_X]; split_ifs with e <;> simp [e]
  have (j : Fin d) : ∃ u : MvPowerSeries (Fin d) O, ∀ m, (coeff m u).1 =
      if m.degree < 2 then 0 else b / p ^ 2 * (b / p) ^ (m.degree - 2) * (c j * coeff m (t j)) := by
    refine ⟨fun m => ⟨_, ?_⟩, fun _ => rfl⟩
    show ite (m.degree < 2) 0 (b / p ^ 2 * (b / p) ^ (m.degree - 2) * (c j * coeff m (t j))) ∈ O
    split_ifs
    exacts [zero_mem _, (norm_mul_le_of_le (norm_mul_le_of_le le_rfl ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) b1)))
      (hC j m)).trans (b2 j)]
  choose u hu using this
  let F (j) := X j + MvPowerSeries.C (p : O) * u j
  have ψF (j) : ψ (F j) = (p / b * c j) • rescale (fun _ => b) (t j) := by
    ext m
    rw [map_smul, rs, smul_eq_mul, mul_mul_mul_comm, map_add, ψX, map_add, hψ, MvPowerSeries.coeff_C_mul, MulMemClass.coe_mul, hu, map_smul]
    split_ifs with l
    · rw [lin j m l, MvPowerSeries.coeff_X]; split_ifs with e <;> simp [e, b0]
    · obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le' (not_lt.1 l)
      rw [MvPowerSeries.coeff_X, if_neg (by rintro rfl; simp at l), e]
      simp [div_pow, pow_add]; field_simp
  have le : Ideal.span (Set.range X) ≤ Ideal.span (Set.range F) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (Submodule.fg_span (Set.finite_range _)) (IsLocalRing.maximalIdeal_le_jacobson _)
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_))
    rw [show X j = F j - _ from (add_sub_cancel_right _ _).symm]
    refine Submodule.sub_mem_sup (Ideal.subset_span ⟨j, rfl⟩) (Ideal.mul_mem_mul (fun k => ?_) ?_)
    · exact (norm_p_lt (p := p)).ne (congrArg NNReal.toReal ((Valuation.valuationSubring.integers _).one_of_isUnit
        (show IsUnit (p : O) by simpa using k.map MvPowerSeries.constantCoeff)))
    · rw [← CA.ker_constantCoeff]; exact Subtype.ext ((hu j 0).trans (by simp))
  obtain ⟨r, m⟩ : X σ ∈ (Ideal.span (Set.range (F · ^ n))).radical :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun j => by exact ⟨n, Ideal.subset_span ⟨j, rfl⟩⟩) (le (Ideal.subset_span ⟨σ, rfl⟩))
  obtain ⟨a, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  refine ⟨r, fun j => ((p : ℂ_[p]) ^ r)⁻¹ • (p / b * c j) ^ n • ψ (a j), fun j => (ExponentialSeriesSpace 0).smul_mem _ ((ExponentialSeriesSpace 0).smul_mem _ (mem _)), ?_⟩
  simp only [smul_mul_assoc, ← Finset.smul_sum, inv_smul_eq_iff₀ (pow_ne_zero r p0)]
  simpa only [map_sum, map_mul, map_pow, ψF, ψX, smul_pow, mul_smul_comm] using congrArg ψ e

end ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
