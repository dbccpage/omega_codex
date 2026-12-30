import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.ExponentialSeries

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type}

def powDivFactorial (x : Cp) (m : ℕ) : Cp := x ^ m / (m.factorial : Cp)

def expSumCoeff (s : Finset ι) (a : ι → Cp) (lam : ι → σ → Cp) (M : σ → ℕ) : Cp :=
  ∑ i ∈ s, a i * ∏ j, powDivFactorial (lam i j) (M j)

def expSumGaussNorm (ρ : σ → ℝ) (s : Finset ι) (a : ι → Cp) (lam : ι → σ → Cp) : ℝ :=
  ⨆ M : σ → ℕ, ‖expSumCoeff s a lam M‖ * ∏ j, ρ j ^ M j

theorem powDivFactorial_le (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {x : Cp} {r : ℝ} (hr : 0 ≤ r)
    (hx : ‖x‖ * r < expConvergenceRadius p) (m : ℕ) : ‖powDivFactorial x m‖ * r ^ m ≤ 1 := by
  have hom := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.componentDecomposition_lemma1 (p := p)
  calc ‖powDivFactorial x m‖ * r ^ m ≤ (‖x‖ / expConvergenceRadius p) ^ m * r ^ m :=
        mul_le_mul_of_nonneg_right (norm_pow_div_factorial_le_div_radius_pow hpC x m) (pow_nonneg hr _)
    _ = (‖x‖ * r / expConvergenceRadius p) ^ m := by rw [← mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (div_nonneg (mul_nonneg (norm_nonneg _) hr) hom.le)
        (by rw [div_le_one hom]; exact hx.le)

theorem expSumCoeff_le (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {ρ : σ → ℝ} (hρ : ∀ j, 0 < ρ j)
    {s : Finset ι} {a : ι → Cp} {lam : ι → σ → Cp}
    (hsm : ∀ i ∈ s, ∀ j, ‖lam i j‖ * ρ j < expConvergenceRadius p) (M : σ → ℕ) :
    ‖expSumCoeff s a lam M‖ * ∏ j, ρ j ^ M j ≤ ∑ i ∈ s, ‖a i‖ := by
  have hP : 0 ≤ ∏ j, ρ j ^ M j := prod_nonneg fun j _ => pow_nonneg (hρ j).le _
  unfold expSumCoeff
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hP).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul, norm_prod, mul_assoc, ← prod_mul_distrib]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact prod_le_one₀ (fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg (hρ j).le _))
    fun j _ => powDivFactorial_le hpC (hρ j).le (hsm i hi j) _

theorem expSumGaussNorm_bdd (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {ρ : σ → ℝ} (hρ : ∀ j, 0 < ρ j)
    {s : Finset ι} {a : ι → Cp} {lam : ι → σ → Cp}
    (hsm : ∀ i ∈ s, ∀ j, ‖lam i j‖ * ρ j < expConvergenceRadius p) :
    BddAbove (Set.range fun M : σ → ℕ => ‖expSumCoeff s a lam M‖ * ∏ j, ρ j ^ M j) := by
  refine ⟨∑ i ∈ s, ‖a i‖, ?_⟩
  rintro _ ⟨M, rfl⟩
  exact expSumCoeff_le hpC hρ hsm M

theorem expSumGaussNorm_nonneg {ρ : σ → ℝ} (hρ : ∀ j, 0 < ρ j) (s : Finset ι) (a : ι → Cp)
    (lam : ι → σ → Cp) : 0 ≤ expSumGaussNorm ρ s a lam :=
  Real.iSup_nonneg fun M => mul_nonneg (norm_nonneg _)
    (prod_nonneg fun j _ => pow_nonneg (hρ j).le _)

theorem expSumGaussNorm_congr (ρ : σ → ℝ) {s : Finset ι} {a a' : ι → Cp} (lam : ι → σ → Cp)
    (h : ∀ i ∈ s, a i = a' i) : expSumGaussNorm ρ s a lam = expSumGaussNorm ρ s a' lam := by
  unfold expSumGaussNorm expSumCoeff
  congr 1
  funext M
  rw [sum_congr rfl fun i hi => by rw [h i hi]]

theorem powDivFactorial_shift (x d : Cp) (m n : ℕ) :
    powDivFactorial (x * d) n * powDivFactorial x m =
      d ^ n * ((m + n).choose n : Cp) * powDivFactorial x (m + n) := by
  unfold powDivFactorial
  have hk : (m + n).factorial = (m + n).choose n * (m.factorial * n.factorial) := by
    rw [← mul_assoc]; exact (Nat.add_choose_mul_factorial_mul_factorial m n).symm
  have key : ((m + n).factorial : Cp) =
      ((m + n).choose n : Cp) * ((m.factorial : Cp) * (n.factorial : Cp)) := by
    rw [hk]; push_cast; ring
  have h1 : ((m + n).choose n : Cp) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  have h2 : (m.factorial : Cp) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have h3 : (n.factorial : Cp) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [key]
  field_simp
  ring

theorem expSumGaussNorm_translate_single_le (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {ρ : σ → ℝ} (hρ : ∀ j, 0 < ρ j)
    {s : Finset ι} {a : ι → Cp} {lam : ι → σ → Cp}
    (hsm : ∀ i ∈ s, ∀ j, ‖lam i j‖ * ρ j < expConvergenceRadius p) (j0 : σ) {d : Cp} (hd : ‖d‖ ≤ ρ j0) :
    expSumGaussNorm ρ s (fun i => a i * normedFieldExpSeries (lam i j0 * d)) lam ≤ expSumGaussNorm ρ s a lam := by
  have hg0 := expSumGaussNorm_nonneg hρ s a lam
  have hbdd := expSumGaussNorm_bdd hpC hρ (a := a) hsm
  refine Real.iSup_le (fun M => ?_) hg0
  have hP : 0 < ∏ j, ρ j ^ M j := prod_pos fun j _ => pow_pos (hρ j) _
  rw [← le_div_iff₀ hP]
  have hx : ∀ i ∈ s, ‖lam i j0 * d‖ < expConvergenceRadius p := fun i hi =>
    lt_of_le_of_lt (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hd (norm_nonneg _))
      (hsm i hi j0)
  have hsum : expSumCoeff s (fun i => a i * normedFieldExpSeries (lam i j0 * d)) lam M =
      ∑' n, ∑ i ∈ s, a i * powDivFactorial (lam i j0 * d) n * ∏ j, powDivFactorial (lam i j) (M j) := by
    rw [Summable.tsum_finsetSum (fun i hi => ?_)]
    · unfold expSumCoeff
      refine sum_congr rfl fun i hi => ?_
      rw [tsum_mul_right, tsum_mul_left]
      rfl
    · exact ((summable_pow_div_factorial_of_lt_radius hpC (hx i hi)).mul_left (a i)).mul_right _
  have hsumm : Summable fun n =>
      ∑ i ∈ s, a i * powDivFactorial (lam i j0 * d) n * ∏ j, powDivFactorial (lam i j) (M j) :=
    summable_sum fun i hi => ((summable_pow_div_factorial_of_lt_radius hpC (hx i hi)).mul_left (a i)).mul_right _
  rw [hsum]
  refine ultrametric_norm_tsum_le_of_forall_le hsumm (div_nonneg hg0 hP.le) fun n => ?_
  set M' : σ → ℕ := Function.update M j0 (M j0 + n) with hM'
  have hprod : ∀ (F : σ → ℕ → ℝ), ∏ j, F j (M' j) = F j0 (M j0 + n) * ∏ j ∈ univ.erase j0, F j (M j) := by
    intro F
    rw [← mul_prod_erase univ (fun j => F j (M' j)) (mem_univ j0)]
    congr 1
    · simp [hM']
    · exact prod_congr rfl fun j hj => by rw [hM', Function.update_of_ne (ne_of_mem_erase hj)]
  have hprodC : ∀ (F : σ → ℕ → Cp), ∏ j, F j (M' j) = F j0 (M j0 + n) * ∏ j ∈ univ.erase j0, F j (M j) := by
    intro F
    rw [← mul_prod_erase univ (fun j => F j (M' j)) (mem_univ j0)]
    congr 1
    · simp [hM']
    · exact prod_congr rfl fun j hj => by rw [hM', Function.update_of_ne (ne_of_mem_erase hj)]
  have hterm : ∑ i ∈ s, a i * powDivFactorial (lam i j0 * d) n * ∏ j, powDivFactorial (lam i j) (M j) =
      d ^ n * ((M j0 + n).choose n : Cp) * expSumCoeff s a lam M' := by
    unfold expSumCoeff
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hprodC (fun j m => powDivFactorial (lam i j) m),
      ← mul_prod_erase univ (fun j => powDivFactorial (lam i j) (M j)) (mem_univ j0)]
    have := powDivFactorial_shift (lam i j0) d (M j0) n
    calc a i * powDivFactorial (lam i j0 * d) n *
          (powDivFactorial (lam i j0) (M j0) * ∏ j ∈ univ.erase j0, powDivFactorial (lam i j) (M j))
        = a i * (powDivFactorial (lam i j0 * d) n * powDivFactorial (lam i j0) (M j0)) *
          ∏ j ∈ univ.erase j0, powDivFactorial (lam i j) (M j) := by ring
      _ = _ := by rw [this]; ring
  have hPM' : ∏ j, ρ j ^ M' j = ρ j0 ^ n * ∏ j, ρ j ^ M j := by
    rw [hprod (fun j m => ρ j ^ m), ← mul_prod_erase univ (fun j => ρ j ^ M j) (mem_univ j0),
      pow_add]
    ring
  have hle := le_ciSup (expSumGaussNorm_bdd hpC hρ (a := a) hsm) M'
  change ‖expSumCoeff s a lam M'‖ * ∏ j, ρ j ^ M' j ≤ expSumGaussNorm ρ s a lam at hle
  rw [hterm, le_div_iff₀ hP, norm_mul, norm_mul, norm_pow]
  have hc : ‖((M j0 + n).choose n : Cp)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one Cp _
  calc ‖d‖ ^ n * ‖((M j0 + n).choose n : Cp)‖ * ‖expSumCoeff s a lam M'‖ * ∏ j, ρ j ^ M j
      ≤ ρ j0 ^ n * 1 * ‖expSumCoeff s a lam M'‖ * ∏ j, ρ j ^ M j := by
        have := (hρ j0).le
        gcongr
    _ = ‖expSumCoeff s a lam M'‖ * ∏ j, ρ j ^ M' j := by rw [hPM']; ring
    _ ≤ _ := hle

theorem expSumGaussNorm_translate_le (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {ρ : σ → ℝ} (hρ : ∀ j, 0 < ρ j)
    {s : Finset ι} {a : ι → Cp} {lam : ι → σ → Cp}
    (hsm : ∀ i ∈ s, ∀ j, ‖lam i j‖ * ρ j < expConvergenceRadius p) {δ : σ → Cp} (hδ : ∀ j, ‖δ j‖ ≤ ρ j)
    (u : Finset σ) :
    expSumGaussNorm ρ s (fun i => a i * ∏ j ∈ u, normedFieldExpSeries (lam i j * δ j)) lam ≤
      expSumGaussNorm ρ s a lam := by
  induction u using Finset.induction_on with
  | empty => simp only [prod_empty, mul_one]; exact le_rfl
  | insert j u hj ih =>
    have h1 := expSumGaussNorm_translate_single_le hpC hρ (a := fun i => a i * ∏ j ∈ u, normedFieldExpSeries (lam i j * δ j))
      hsm j (hδ j)
    refine le_trans (le_of_eq ?_) (h1.trans ih)
    congr 1
    funext i
    rw [prod_insert hj]
    ring

theorem expSumGaussNorm_translate_eq (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {ρ : σ → ℝ} (hρ : ∀ j, 0 < ρ j)
    {s : Finset ι} {a : ι → Cp} {lam : ι → σ → Cp}
    (hsm : ∀ i ∈ s, ∀ j, ‖lam i j‖ * ρ j < expConvergenceRadius p) {δ : σ → Cp} (hδ : ∀ j, ‖δ j‖ ≤ ρ j) :
    expSumGaussNorm ρ s (fun i => a i * ∏ j, normedFieldExpSeries (lam i j * δ j)) lam =
      expSumGaussNorm ρ s a lam := by
  refine le_antisymm (expSumGaussNorm_translate_le hpC hρ hsm hδ univ) ?_
  have h := expSumGaussNorm_translate_le hpC hρ (a := fun i => a i * ∏ j, normedFieldExpSeries (lam i j * δ j)) hsm
    (δ := fun j => -δ j) (fun j => by rw [norm_neg]; exact hδ j) univ
  refine le_trans (le_of_eq ?_) h
  apply expSumGaussNorm_congr
  intro i hi
  rw [mul_assoc, ← prod_mul_distrib, prod_eq_one (fun j _ => ?_), mul_one]
  have hx : ‖lam i j * δ j‖ < expConvergenceRadius p := lt_of_le_of_lt
    (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hδ j) (norm_nonneg _)) (hsm i hi j)
  rw [mul_neg]
  exact normedFieldExpSeries_mul_neg hpC hx

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation
