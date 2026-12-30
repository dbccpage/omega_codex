import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Ordinary.AtkinOperatorLattices
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Ordinary
open Matrix Filter Topology Submodule

theorem hasSum_prod_pow {α : Type} {f : α → ℂ} {s : ℂ} (h : HasSum f s) (w : ℕ) :
    HasSum (fun m : Fin w → α => ∏ a, f (m a)) (s ^ w) := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hs := summable_mul_of_summable_norm h.summable.norm ih.summable.norm
    have := h.mul ih hs
    rw [← (Fin.consEquiv _).hasSum_iff, pow_succ']
    simpa [Function.comp_def, Fin.prod_univ_succ] using this

theorem exists_combination_eq_limit {f : ℕ → ℕ → ℂ} {l : ℕ → ℂ} [FiniteDimensional ℂ (span ℂ (.range f))]
    (h : ∀ k, Tendsto (f k) atTop (𝓝 (l k))) :
    ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ k, ∑ i ∈ s, c i * f k i = l k := by
  have (x : span ℂ (.range f)) : ∃ a, Tendsto x.1 atTop (𝓝 a) := by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 x.2
    exact ⟨_, (tendsto_finsetSum c.support fun k _ => (h k).const_mul (c k)).congr
      fun i => by simp [← hc, Finsupp.sum]⟩
  choose a ha using this
  let ev (i : ℕ) : span ℂ (.range f) →ₗ[ℂ] ℂ := LinearMap.proj i ∘ₗ Submodule.subtype _
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 <|
    FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := ev)
      (K := linearMapOfTendsto a ev (tendsto_pi_nhds.2 ha)) fun x hx => by
        obtain rfl : x = 0 := Subtype.ext (funext ((Submodule.mem_iInf _).1 hx))
        exact zero_mem _
  refine ⟨c.support, c, fun k => ?_⟩
  rw [tendsto_nhds_unique (h k) (ha ⟨f k, subset_span ⟨k, rfl⟩⟩)]
  simpa [Finsupp.sum, ev] using LinearMap.congr_fun hc ⟨f k, subset_span ⟨k, rfl⟩⟩

private theorem prod_e {α : Type} [Fintype α] (z : α → ℂ) : ∏ a, e (z a) = e (∑ a, z a) := by
  simp [e, Finset.mul_sum, Complex.exp_sum]

private theorem pow_e (z : ℂ) (k : ℕ) : e z ^ k = e (k * z) := by simpa using prod_e fun _ : Fin k => z

open scoped Classical in
theorem sum_e_mul {Q : ℕ} {x : ℝ} (h : Q * x ∈ (⊥ : Subring ℝ)) :
    ∑ m : Fin Q, e ((m : ℕ) * x) = if x ∈ (⊥ : Subring ℝ) then (Q : ℂ) else 0 := by
  have key {x : ℝ} : e x = 1 ↔ x ∈ (⊥ : Subring ℝ) := by
    simp only [e, Complex.exp_eq_one_iff, Subring.mem_bot, mul_comm _ (x : ℂ),
      mul_left_inj' Complex.two_pi_I_ne_zero]
    exact exists_congr fun k => mod_cast eq_comm
  simp only [← pow_e]
  split_ifs with hx
  · simp [key.2 hx]
  rw [Fin.sum_univ_eq_sum_range (e x ^ ·), geom_sum_eq (key.not.2 hx), pow_e,
    show e (Q * x) = 1 from mod_cast key.2 h, sub_self, zero_div]

variable {n : Type} [Fintype n] {w : ℕ} {τ : Matrix n n ℂ}

def thetaZero (τ : Matrix n n ℂ) : ℂ :=
  ∑' m : n → ℤ, e ((fun i => (m i : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (m i : ℂ)) / 2)

def gramWeight (τ : Matrix n n ℂ) (X : n → Fin w → ℝ) : ℂ := e (∑ i, ∑ j, τ i j * (X i ⬝ᵥ X j : ℝ) / 2)

theorem gramWeight_eq (τ : Matrix n n ℂ) (X : n → Fin w → ℝ) :
    gramWeight τ X = e (∑ a, (fun i => (X i a : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (X i a : ℂ)) / 2) := by
  simp only [gramWeight, dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    Finset.sum_div]
  rw [Finset.sum_comm_cycle]
  congr! 4
  ring

theorem norm_gramWeight_lt_one (hτ : τ ∈ upperHalfSpace n) {X : n → Fin w → ℝ} (hX : X ≠ 0) :
    ‖gramWeight τ X‖ < 1 := by
  obtain ⟨i, a, h⟩ : ∃ i a, X i a ≠ 0 := by simpa [funext_iff] using hX
  have : 0 < ∑ a, star (X · a) ⬝ᵥ τ.map Complex.im *ᵥ (X · a) :=
    Finset.sum_pos' (fun a _ => hτ.2.posSemidef.dotProduct_mulVec_nonneg _)
      ⟨a, by simp, hτ.2.dotProduct_mulVec_pos fun h0 => h (congrFun h0 i)⟩
  simpa [gramWeight_eq, e, Complex.norm_exp, ← Finset.sum_div, dotProduct, mulVec, Real.pi_pos] using this

theorem gramWeight_add (M : Matrix n n ℤ) (X : n → Fin w → ℝ) :
    gramWeight (τ + (M + Mᵀ).map (↑)) X = gramWeight τ X * ∏ i, ∏ j, e (M i j * (X i ⬝ᵥ X j : ℝ)) := by
  have : ∑ i, ∑ j, (M j i : ℂ) * (X i ⬝ᵥ X j : ℝ) = ∑ i, ∑ j, (M i j : ℂ) * (X i ⬝ᵥ X j : ℝ) := by
    rw [Finset.sum_comm]
    simp only [dotProduct_comm]
  simp only [gramWeight, prod_e, ← e_add, ← Finset.sum_div, Matrix.add_apply, map_apply, transpose_apply,
    Int.cast_add, add_mul, Finset.sum_add_distrib, this]
  congr 1
  ring

omit [Fintype n] in
theorem add_mem_upperHalfSpace (hτ : τ ∈ upperHalfSpace n) (M : Matrix n n ℤ) :
    τ + (M + Mᵀ).map (↑) ∈ upperHalfSpace n :=
  ⟨hτ.1.add ((isSymm_add_transpose_self M).map _), by convert hτ.2 using 1; ext; simp⟩

omit [Fintype n] in
theorem real_smul_mem (hτ : τ ∈ upperHalfSpace n) {c : ℝ} (hc : 0 < c) : (c : ℂ) • τ ∈ upperHalfSpace n :=
  ⟨hτ.1.smul _, by convert hτ.2.smul hc using 1; ext; simp⟩

omit [Fintype n] in
theorem pow_smul_mem (hτ : τ ∈ upperHalfSpace n) {p : ℕ} (hp : p ≠ 0) (i : ℕ) :
    ((p : ℂ) ^ 2) ^ i • τ ∈ upperHalfSpace n := by
  have := real_smul_mem hτ (c := (p ^ 2) ^ i) (by positivity)
  rwa [Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_natCast] at this

theorem hasSum_withDenominator (hτ : τ ∈ upperHalfSpace n) {N : ℝ} (hN : N ≠ 0) :
    HasSum ((withDenominator N).indicator (gramWeight (w := w) τ)) (thetaZero (((N : ℂ) ^ 2)⁻¹ • τ) ^ w) := by
  classical
  have h := (summable_gaussian (real_smul_mem hτ (c := (N ^ 2)⁻¹) (by positivity)) 0).of_norm.hasSum
  simp only [Pi.zero_apply, Complex.ofReal_zero, add_zero, Complex.ofReal_inv, Complex.ofReal_pow] at h
  let f (m : Fin w → n → ℤ) (i a) : ℝ := N⁻¹ * m a i
  have hf : f.Injective := fun m m' h => funext₂ fun a i => by simpa [f, hN] using congrFun₂ h i a
  refine (hf.hasSum_iff fun X hX => Set.indicator_of_notMem (fun h => hX ?_) _).1
    ((hasSum_prod_pow h w).congr_fun fun m => ?_)
  · choose m hm using fun a i => Subring.mem_bot.1 (h i a)
    exact ⟨m, by simp [f, hm, hN]⟩
  rw [Function.comp_apply, Set.indicator_of_mem (by simp [withDenominator, f, hN]), gramWeight_eq, prod_e]
  simp only [dotProduct, mulVec, Finset.mul_sum, f, Matrix.smul_apply, smul_eq_mul, Finset.sum_div]
  congr! 4
  push_cast
  ring

theorem tendsto_tsum_gramWeight (hτ : τ ∈ upperHalfSpace n) {S : Set (n → Fin w → ℝ)} (h0 : 0 ∈ S)
    (hS : Summable (S.indicator (gramWeight τ))) :
    Tendsto (fun t : ℕ => ∑' X, S.indicator (gramWeight ((t : ℂ) • τ)) X) atTop (𝓝 1) := by
  classical
  have hpow (t : ℕ) (X : n → Fin w → ℝ) : gramWeight ((t : ℂ) • τ) X = gramWeight τ X ^ t := by
    simp [gramWeight, pow_e, Finset.mul_sum, mul_assoc, mul_div_assoc]
  rw [← (hasSum_ite_eq (0 : n → Fin w → ℝ) (1 : ℂ)).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence hS.norm (fun X => ?_)
    ((eventually_ne_atTop 0).mono fun t ht X => ?_) <;> obtain rfl | hX := eq_or_ne X 0
  · simp [h0, gramWeight]
  · by_cases h : X ∈ S <;>
      simp [h, hX, hpow, tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_gramWeight_lt_one hτ hX)]
  · simp [h0, gramWeight]
  · by_cases h : X ∈ S <;>
      simp [h, hpow, pow_le_of_le_one (norm_nonneg _) (norm_gramWeight_lt_one hτ hX).le ht]

variable (w) in
theorem exists_finite_thetaSeries {τ : ℕ → Matrix n n ℂ} (hτ : ∀ i, τ i ∈ upperHalfSpace n) {q : ℕ}
    (hq : q ≠ 0) : ∃ F : Set (ℕ → ℂ), F.Finite ∧ ∀ φ ∈ levelSpan (Fin w) n q, ∃ f ∈ span ℂ F,
      ∀ i, HasSum (fun X => φ X * gramWeight (τ i) X) (f i) := by
  classical
  obtain ⟨F, fin, hF⟩ := hermite (Fin w) hq
  refine ⟨_, fin.image fun A t => ∑' X : n → Fin w → ℝ, (tuples A.2).indicator 1 X *
    e (∑ i, ∑ j, τ t i j * (X i ⬝ᵥ A.1 *ᵥ X j : ℝ) / 2), fun φ hφ => ?_⟩
  induction hφ using span_induction with
  | mem φ h =>
    obtain ⟨L, h, rfl⟩ := h
    obtain ⟨A, hA, f, hf, hL⟩ := hF L h
    obtain ⟨N, h0, hN⟩ := h.rational
    refine ⟨_, subset_span ⟨A, hA, rfl⟩, fun t => (Summable.hasSum_iff ?_).2 ?_⟩
    · refine ((hasSum_withDenominator (hτ t) (Int.cast_ne_zero.2 h0)).summable.indicator (tuples L)).congr
        fun X => ?_
      by_cases hX : X ∈ tuples L
      · simp [hX, show X ∈ withDenominator N from fun i => hN _ (hX i)]
      · simp [hX]
    · rw [← (Equiv.piCongrRight fun _ => f.toEquiv).tsum_eq]
      simp [gramWeight, Set.indicator_apply, tuples, hf, hL]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨⟨f, hf, h⟩, f', hf', h'⟩ := And.intro h h'
    exact ⟨_, add_mem hf hf', fun i => by simpa [add_mul] using (h i).add (h' i)⟩
  | smul c _ _ h =>
    obtain ⟨f, hf, h⟩ := h
    exact ⟨_, Submodule.smul_mem _ c hf, fun i => by simpa [mul_assoc] using (h i).mul_left c⟩

variable [DecidableEq n]

def heckeAverage (w Q : ℕ) (τ : Matrix n n ℂ) : ℂ :=
  (∑ m : n → n → Fin Q, letI M : Matrix n n ℤ := of fun i j => (m i j : ℕ)
    thetaZero ((Q : ℂ)⁻¹ • (τ + (M + Mᵀ).map (↑))) ^ w) / Q ^ (Fintype.card n * Fintype.card n)

theorem hasSum_heckeAverage (hτ : τ ∈ upperHalfSpace n) {N : ℕ} (hN : N ≠ 0) :
    HasSum ((integralGram ∩ withDenominator N).indicator (gramWeight (w := w) τ))
      (heckeAverage w (N ^ 2) τ) := by
  classical
  rw [heckeAverage, Nat.cast_pow]
  refine ((hasSum_sum fun m _ => hasSum_withDenominator (add_mem_upperHalfSpace hτ _) (N := N)
    (Nat.cast_ne_zero.2 hN)).div_const _).congr_fun fun X => ?_
  by_cases hX : X ∈ withDenominator N
  swap
  · simp [hX]
  have h (i j) : (N ^ 2 : ℕ) * X i ⬝ᵥ X j ∈ (⊥ : Subring ℝ) := by
    rw [dotProduct, Finset.mul_sum]
    exact sum_mem fun a _ => by simpa [sq, mul_mul_mul_comm (N : ℝ) N] using mul_mem (hX i a) (hX j a)
  have : ∑ m : n → n → Fin (N ^ 2), ∏ i, ∏ j, e ((m i j : ℕ) * (X i ⬝ᵥ X j : ℝ)) =
      ∏ i, ∏ j, ∑ m : Fin (N ^ 2), e ((m : ℕ) * (X i ⬝ᵥ X j : ℝ)) := by simp only [Fintype.prod_sum]
  simp only [Set.indicator_of_mem hX, gramWeight_add, ← Finset.mul_sum, of_apply, Int.cast_natCast, this,
    sum_e_mul (h _ _), Fintype.prod_ite_zero]
  split_ifs with hG
  · simp [hX, show X ∈ integralGram from hG, pow_mul, hN]
  · simp [show X ∉ integralGram from hG]

variable (w) in
theorem exists_sum_heckeAverage_eq_one (hτ : τ ∈ upperHalfSpace n) {p : ℕ} (hp : 1 < p) :
    ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ k : ℕ,
      ∑ i ∈ s, c i * heckeAverage w ((p ^ k) ^ 2) (((p : ℂ) ^ 2) ^ i • τ) = 1 := by
  classical
  have h0 : p ≠ 0 := by omega
  let f (k i : ℕ) := heckeAverage w ((p ^ k) ^ 2) (((p : ℂ) ^ 2) ^ i • τ)
  have hs (k i) := hasSum_heckeAverage (w := w) (pow_smul_mem hτ h0 i) (pow_ne_zero k h0)
  obtain ⟨F, fin, hF⟩ := exists_finite_thetaSeries w (pow_smul_mem hτ h0) (pow_ne_zero 2 h0)
  have := FiniteDimensional.span_of_finite ℂ fin
  have : FiniteDimensional ℂ (span ℂ (.range f)) := by
    refine finiteDimensional_of_le (S₂ := span ℂ F) (span_le.2 (Set.range_subset_iff.2 fun k => ?_))
    obtain ⟨g, hg, h⟩ := hF _ (indicator_mem_levelSpan h0 k)
    rwa [show f k = g from funext fun i =>
      (hs k i).unique ((h i).congr_fun fun X => by simp [Set.indicator_apply])]
  refine exists_combination_eq_limit (f := f) fun k => ?_
  refine ((tendsto_tsum_gramWeight hτ (by simp [integralGram, withDenominator])
    (hasSum_heckeAverage (w := w) hτ (pow_ne_zero k h0)).summable).comp
      (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_pow two_ne_zero hp))).congr fun i => ?_
  simpa using (hs k i).tsum_eq

end MainClauses.AnabelianReciprocity.Forms.Siegel.Ordinary
