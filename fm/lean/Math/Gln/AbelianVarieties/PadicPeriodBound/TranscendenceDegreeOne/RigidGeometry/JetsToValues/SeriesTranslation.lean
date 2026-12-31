import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.SubstitutionNorm
import Gln.AbelianVarieties.MumfordTate.TateForms.FormalGeometry.SeriesSummation.Basic

open Filter Topology Finset
noncomputable section
namespace TranscendenceDegreeOne.E.Lg
open MumfordTateTateForms.AW MumfordTateTateForms.LG MvPolynomial
open MumfordTateTateForms.AS (hd)
section
variable {R : Type} [CommRing R] {d : ℕ → AddSubgroup R}
theorem fil_aeval [Algebra ℤ R] (f : MumfordTateTateForms.AW.Fil d) {τ : Type} (g : MvPolynomial τ ℤ) {u : τ → R} (h : ∀ i, u i ∈ d 1) : aeval u g ∈ d g.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun m hm => f.1 ?_ (f.2.2 0 _ _ (by simpa using zsmul_mem f.2.1 (g.coeff m)) _ (f.prod m.support (a := fun i => m i * 1) fun i _ => f.pow (h i) _))
  rw [zero_add, ← Finset.sum_mul, mul_one]
  exact le_totalDegree hm
theorem aeval_hasseDeriv_mem_filtration [Algebra ℤ R] (f : MumfordTateTateForms.AW.Fil d) {τ : Type} (g : MvPolynomial τ ℤ) {y : τ → R} (h : ∀ i, y i ∈ d 1) (α) : aeval y (hd α g) ∈ d g.totalDegree := by
  have := fil_aeval (isFiltration_coeffFiltrationSubgroup τ f) g (u := fun i => C (y i) + X i) (fun i => add_mem (monomial_mem_coeffFiltrationSubgroup (h i) 0) (monomial_mem_coeffFiltrationSubgroup (f.1 zero_le_one f.2.1) _)) α
  rw [aeval_def, eval_hasseDeriv_eq_coeff_taylor]
  exact this
theorem aeval_hasseDerivative_congr [Algebra ℤ R] {τ : Type} {g : MvPolynomial τ ℤ} {y y' : τ → R} (h : ∀ i, g.degreeOf i ≠ 0 → y i = y' i) (α) : aeval y (hd α g) = aeval y' (hd α g) := by
  rw [aeval_def, aeval_def, eval_hasseDeriv_eq_coeff_taylor, eval_hasseDeriv_eq_coeff_taylor, eval₂Hom_congr' rfl (fun i a _ => ?_) rfl]
  obtain ⟨s, a, b⟩ := (mem_vars i).1 a
  rw [h i fun z => Finsupp.mem_support_iff.1 b (Nat.le_zero.1 (z ▸ monomial_le_degreeOf i a))]
variable {n : ℕ}
def sh (y : Fin n → R) : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R := aeval fun i => C (y i) + X i
def ev (y : Fin n → R) : MvPolynomial (Fin n) R →ₐ[R] MvPowerSeries (Fin n) R := aeval fun i => .C (y i) + .X i
theorem ev_coe (y : Fin n → R) (P) : ev y P = sh y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ev, sh]; rfl
  | add _ _ a b => simp [a, b]
  | mul_X _ i a => rw [map_mul, map_mul, a]; simp [ev, sh]
theorem ev_sh (t y : Fin n → R) (P) : ev t (sh y P) = ev (y + t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ev, sh]
  | add _ _ a b => simp [a, b]
  | mul_X _ i a => rw [map_mul, map_mul, map_mul, a]; simp [ev, sh, add_assoc]; exact congrArg _ rfl
theorem sh_mem (f : MumfordTateTateForms.AW.Fil d) {y : Fin n → R} (h : ∀ i, y i ∈ d 0) {m P} (a : P ∈ coeffFiltrationSubgroup (Fin n) d m) : sh y P ∈ coeffFiltrationSubgroup (Fin n) d m := by
  rw [sh, aeval_def, eval₂_eq]
  refine sum_mem fun s _ => ?_
  exact (isFiltration_coeffFiltrationSubgroup _ f).1 (by simp) ((isFiltration_coeffFiltrationSubgroup _ f).2.2 _ _ _ (monomial_mem_coeffFiltrationSubgroup (a s) 0) _ ((isFiltration_coeffFiltrationSubgroup _ f).prod s.support (a := fun i => s i * 0) fun i _ =>
    (isFiltration_coeffFiltrationSubgroup _ f).pow (add_mem (monomial_mem_coeffFiltrationSubgroup (h i) 0) (monomial_mem_coeffFiltrationSubgroup f.2.1 (.single i 1))) _))
def ch (t : Fin n → R) (a β : Fin n →₀ ℕ) : R := ∏ i, ((a i).choose (β i) * t i ^ (a i - β i) : R)
theorem coeff_tr (x : Fin n → R) (a β : Fin n →₀ ℕ) :
    MvPowerSeries.coeff β (∏ i, (.C (x i) + .X i : MvPowerSeries (Fin n) R) ^ a i) = ch x a β := by
  have h : ∀ i, (.C (x i) + .X i : MvPowerSeries (Fin n) R) ^ a i = ∑ k ∈ Finset.range (a i + 1), .monomial (.single i k) ((a i).choose k * x i ^ (a i - k)) := fun i => by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPowerSeries.X_pow_eq, ← map_pow, ← map_natCast (MvPowerSeries.C (σ := Fin n) (R := R)), mul_assoc, ← map_mul, ← MvPowerSeries.monomial_zero_eq_C_apply,
      MvPowerSeries.monomial_mul_monomial, add_zero, one_mul, mul_comm]
  have s : ∀ k : Fin n → ℕ, β = ∑ i, Finsupp.single i (k i) ↔ k = β := fun k => ⟨fun h => _root_.funext fun i => by simp [h, Finsupp.finset_sum_apply, Finsupp.single_apply],
    fun h => by rw [h, Finsupp.univ_sum_single]⟩
  simp only [h, Finset.prod_univ_sum, MvPowerSeries.prod_monomial, map_sum, MvPowerSeries.coeff_monomial, s, Finset.sum_ite_eq']
  split_ifs with l
  · rfl
  · obtain ⟨i, l⟩ := not_forall.1 (mt Fintype.mem_piFinset.2 l)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt (by simpa using l)]; simp)).symm
theorem coeff_ev (t : Fin n → R) (P β) : MvPowerSeries.coeff β (ev t P) = ∑ a ∈ P.support, P.coeff a * ch t a β := by
  rw [ev, aeval_def, eval₂_eq', map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← coeff_tr, ← MvPowerSeries.coeff_C_mul]; rfl
end
variable {p n : ℕ} [Fact p.Prime] {t : Fin n → ℂ_[p]} {ρ M : ℝ}
def nb (p : ℕ) [Fact p.Prime] (N m : ℕ) : AddSubgroup ℂ_[p] where
  carrier := {x | ‖x‖ ≤ (p : ℝ) ^ (N * m)}
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  zero_mem' := by simp
  neg_mem' a := by simpa using a
theorem one_p : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
theorem filtration_normBall (N) : MumfordTateTateForms.AW.Fil (nb p N) := ⟨fun _ _ h _ a => le_trans a (pow_le_pow_right₀ one_p (Nat.mul_le_mul_left _ h)), by simp [nb],
  fun _ _ _ a _ b => (norm_mul _ _).trans_le (by rw [mul_add, pow_add]; exact mul_le_mul a b (norm_nonneg _) (by positivity))⟩
theorem deg_eq (a : Fin n →₀ ℕ) : a.degree = ∑ i, a i := Finsupp.degree_eq_sum a
theorem norm_translation_coeff_mul_le (z : 0 < ρ) (h : ∀ i, ‖t i‖ ≤ ρ ^ 2) (a β) : ‖ch t a β‖ * ρ ^ (2 * β.degree) ≤ ρ ^ (2 * a.degree) := by
  rw [ch, norm_prod, pow_mul, pow_mul, deg_eq, deg_eq, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rcases lt_or_ge (a i) (β i) with l | l
  · rw [Nat.choose_eq_zero_of_lt l]; simp; positivity
  · rw [norm_mul, norm_pow]
    calc _ ≤ 1 * (ρ ^ 2) ^ (a i - β i) * (ρ ^ 2) ^ β i := by gcongr; exacts [IsUltrametricDist.norm_natCast_le_one _ _, h i]
      _ = _ := by rw [one_mul, ← pow_add, Nat.sub_add_cancel l]
theorem tail (z : 0 < ρ) (o : ρ ≤ 1) (h : ∀ i, ‖t i‖ ≤ ρ ^ 2) {P : MvPolynomial (Fin n) ℂ_[p]} {H : (Fin n →₀ ℕ) → ℂ_[p]} {m : ℕ} {β s}
    (e : ∀ a, a.degree ≤ m → P.coeff a = H a) (b : ∀ a, ‖P.coeff a‖ ≤ M ∧ ‖H a‖ * ρ ^ a.degree ≤ M) (S : HasSum (fun a => H a * ch t a β) s) :
    ‖MvPowerSeries.coeff β (ev t P) - s‖ ≤ M * ρ ^ m / ρ ^ (2 * β.degree) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (b 0).1
  have S' : HasSum (fun a => P.coeff a * ch t a β) _ := coeff_ev t P β ▸ hasSum_sum_of_ne_finset_zero fun a l => by rw [notMem_support_iff.1 l, zero_mul]
  rw [← (S'.sub S).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun a => ?_
  rw [← sub_mul]
  rcases le_or_gt a.degree m with l | l
  · rw [e a l, sub_self, zero_mul, norm_zero]; positivity
  have u : ‖P.coeff a - H a‖ * ρ ^ a.degree ≤ M := by
    rw [← le_div_iff₀ (by positivity), sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((b a).1.trans (le_div_self M0 (by positivity) (pow_le_one₀ z.le o)))
      (by rw [norm_neg, le_div_iff₀ (by positivity)]; exact (b a).2))
  rw [le_div_iff₀ (by positivity), norm_mul, mul_assoc]
  calc _ ≤ ‖P.coeff a - H a‖ * ρ ^ (2 * a.degree) := by gcongr; exact norm_translation_coeff_mul_le z h a β
    _ = ‖P.coeff a - H a‖ * ρ ^ a.degree * ρ ^ a.degree := by ring
    _ ≤ _ := mul_le_mul u (pow_le_pow_of_le_one z.le o l.le) (by positivity) M0
variable {f g : MvPowerSeries (Fin n) ℂ_[p]}
theorem geo (G : HasPolynomialGrowthCoeff f) (z : 0 < ρ) (o : ρ < 1) (k : ℕ) : ∃ N : ℕ, ∀ a γ : Fin n →₀ ℕ, γ.degree ≤ k → ‖MvPowerSeries.coeff (a + γ) f‖ * ρ ^ a.degree ≤ (p : ℝ) ^ N := by
  obtain ⟨B, C, h⟩ := G
  obtain ⟨D, d⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one C (r := ρ) (by rwa [abs_of_pos z])).bddAbove_range
  obtain ⟨N, l⟩ := pow_unbounded_of_one_lt (|B| * D / ρ ^ (k + 2)) (show (1 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)
  refine ⟨N, fun a γ u => le_trans ?_ l.le⟩
  rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
  calc _ ≤ |B| * ((a.degree + (k + 2) : ℕ) : ℝ) ^ C * ρ ^ (a.degree + (k + 2)) := by
        gcongr; refine (h _).trans ?_
        gcongr; exacts [le_abs_self _, by rw [map_add]; exact_mod_cast (by omega)]
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact d ⟨_, rfl⟩
theorem has (G : HasPolynomialGrowthCoeff f) (h : ∀ i, ‖t i‖ < 1) (β γ : Fin n →₀ ℕ)
    (e : ∀ d, (∏ i, (d i).factorial : ℕ) * MvPowerSeries.coeff d g = (∏ i, ((d + (β + γ)) i).factorial : ℕ) * MvPowerSeries.coeff (d + (β + γ)) f) :
    HasSum (fun a => (∏ i, (a i + γ i).choose (γ i) : ℕ) * MvPowerSeries.coeff (a + γ) f * ch t a β)
      ((∏ i, (β i + γ i).choose (γ i) : ℕ) * (sm t g / (∏ i, ((β + γ) i).factorial : ℕ))) := by
  obtain ⟨B, C, b⟩ := G
  let F : MvPowerSeries (Fin n) ℂ_[p] := fun d => (∏ i, (d i + β i + γ i).choose (γ i) * (d i + β i).choose (β i) : ℕ) * MvPowerSeries.coeff (d + (β + γ)) f
  have S := HasPolynomialGrowthCoeff.summable (f := F) h ⟨|B| * ((β + γ).degree + 1) ^ C, C, fun d => by
    refine (norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans ((b _).trans ?_))
    rw [mul_assoc, ← mul_pow, map_add]
    gcongr; exacts [le_abs_self _, by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d.degree, Nat.cast_nonneg (α := ℝ) (β + γ).degree]]⟩
  have N : ∀ a : Fin n →₀ ℕ, ((∏ i, (a i).factorial : ℕ) : ℂ_[p]) ≠ 0 := fun a => Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _)
  refine ((add_left_injective β).hasSum_iff fun a l => ?_).1 ?_
  · obtain ⟨i, l⟩ := not_forall.1 (mt (fun u : β ≤ a => (⟨a - β, tsub_add_cancel_of_le u⟩ : a ∈ Set.range (· + β))) l)
    rw [show ch t a β = 0 from prod_eq_zero (mem_univ i) (by rw [Nat.choose_eq_zero_of_lt (not_le.1 l)]; simp), mul_zero]
  convert S.hasSum using 1
  · funext d
    rw [show MvPowerSeries.coeff d F = F d from rfl]
    simp only [Function.comp, ch, Finsupp.add_apply, add_tsub_cancel_right, prod_mul_distrib, add_assoc d, F, Nat.cast_mul, Nat.cast_prod]
    ring
  rw [sm, div_eq_inv_mul, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun d => ?_
  have k : ((∏ i, (d i + β i + γ i).choose (γ i) * (d i + β i).choose (β i) : ℕ) : ℂ_[p]) * (∏ i, ((β + γ) i).factorial : ℕ) * (∏ i, (d i).factorial : ℕ) =
      (∏ i, (β i + γ i).choose (γ i) : ℕ) * (∏ i, ((d + (β + γ)) i).factorial : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    simp only [Finsupp.add_apply, ← add_assoc]
    rw [← Nat.add_choose_mul_factorial_mul_factorial (d i + β i), ← Nat.add_choose_mul_factorial_mul_factorial (d i), ← Nat.add_choose_mul_factorial_mul_factorial (β i)]; ring
  rw [← mul_assoc, show MvPowerSeries.coeff d F = F d from rfl]
  refine congrArg (· * _) (mul_left_cancel₀ (mul_ne_zero (N (β + γ)) (N d)) ?_)
  have := mul_inv_cancel₀ (N (β + γ))
  simp only [F]
  linear_combination (-MvPowerSeries.coeff (d + (β + γ)) f) * k + ((∏ i, (β i + γ i).choose (γ i) : ℕ) : ℂ_[p]) * e d +
    ((∏ i, (β i + γ i).choose (γ i) : ℕ) : ℂ_[p]) * (∏ i, (d i).factorial : ℕ) * MvPowerSeries.coeff d g * this

end TranscendenceDegreeOne.E.Lg
