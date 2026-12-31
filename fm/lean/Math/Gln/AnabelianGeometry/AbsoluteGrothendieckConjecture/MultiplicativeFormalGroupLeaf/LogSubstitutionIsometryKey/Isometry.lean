import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.Part01

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℝ}

def scaledMonomialSum (π : K) (q : ℕ) (h : Fin q → MvPowerSeries (Fin 1) K) : MvPowerSeries (Fin 1) K :=
  ∑ i : Fin q, monomial (Finsupp.single 0 (i : ℕ)) (π⁻¹ ^ (i : ℕ)) * h i

theorem scaledMonomialSubstSum_eq (a : MvPowerSeries (Fin 1) K) (π : K) (q : ℕ)
    (f : Fin q → MvPowerSeries (Fin 1) K) :
    scaledMonomialSubstSum a π q f = scaledMonomialSum π q (fun i => subst (fun _ : Fin 1 => a) (f i)) := rfl

theorem hasGauss_of_term {g : MvPowerSeries (Fin 1) K} {B : ℝ}
    (h : ∀ m : ℕ, ‖coeff (Finsupp.single (0 : Fin 1) m) g‖ * r ^ m ≤ B) :
    HasGaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r) g := by
  refine ⟨B, ?_⟩
  rintro _ ⟨t, rfl⟩
  beta_reduce
  rw [finsupp_fin_one_prod_const_pow]
  have := h (t 0)
  rwa [← finsupp_fin_one_eq_single₅ t] at this

theorem gauss_le_of_term {g : MvPowerSeries (Fin 1) K} {B : ℝ}
    (h : ∀ m : ℕ, ‖coeff (Finsupp.single (0 : Fin 1) m) g‖ * r ^ m ≤ B) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) g ≤ B := by
  unfold polyradiusGaussNorm gaussNorm
  apply ciSup_le
  intro t
  beta_reduce
  rw [finsupp_fin_one_prod_const_pow]
  have := h (t 0)
  rwa [← finsupp_fin_one_eq_single₅ t] at this

theorem norm_coeff_single_mul_pow_le_gaussNorm {g : MvPowerSeries (Fin 1) K}
    (hg : HasGaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r) g) (m : ℕ) :
    ‖coeff (Finsupp.single (0 : Fin 1) m) g‖ * r ^ m ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) g := by
  have := le_gaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r) g hg (Finsupp.single 0 m)
  rw [finsupp_fin_one_prod_const_pow] at this
  simpa [polyradiusGaussNorm] using this

theorem subst_sub_term (hr : 0 ≤ r) {a b : MvPowerSeries (Fin 1) K}
    (ha : a ∈ tateAlgebraEqualRadius K 1 r) (hb : b ∈ tateAlgebraEqualRadius K 1 r)
    (ha0 : constantCoeff a = 0) (hb0 : constantCoeff b = 0)
    (ha1 : polyradiusGaussNorm (fun _ : Fin 1 => r) a ≤ 1) (hb1 : polyradiusGaussNorm (fun _ : Fin 1 => r) b ≤ 1)
    (f : MvPowerSeries (Fin 1) K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ d, ‖coeff d f‖ ≤ M)
    (e : Fin 1 →₀ ℕ) :
    ‖coeff e (subst (fun _ : Fin 1 => a) f - subst (fun _ : Fin 1 => b) f)‖ * r ^ e 0
      ≤ M * polyradiusGaussNorm (fun _ : Fin 1 => r) (a - b) := by
  rw [map_sub, coeff_subst_fin_one_eq_finsum ha0, coeff_subst_fin_one_eq_finsum hb0,
    ← finsum_sub_distrib (subst_finite ha0 f e) (subst_finite hb0 f e)]
  have hfin : (Function.support fun d : Fin 1 →₀ ℕ =>
      coeff d f • coeff e (a ^ d 0) - coeff d f • coeff e (b ^ d 0)).Finite :=
    ((subst_finite ha0 f e).union (subst_finite hb0 f e)).subset
      (Function.support_sub _ _)
  rw [finsum_eq_sum _ hfin]
  have hre : 0 ≤ r ^ e 0 := pow_nonneg hr _
  have hG := oneVarGaussNorm_nonneg (r := r) (a - b)
  rcases hre.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact mul_nonneg hM hG
  · have hterm : ∀ d ∈ hfin.toFinset,
        ‖coeff d f • coeff e (a ^ d 0) - coeff d f • coeff e (b ^ d 0)‖ ≤
          M * (polyradiusGaussNorm (fun _ : Fin 1 => r) (a - b) / r ^ e 0) := by
      intro d _
      rw [← smul_sub, ← map_sub, norm_smul]
      have hc := norm_coeff_mul_pow_le_oneVarGaussNorm (sub_mem (pow_mem ha (d 0)) (pow_mem hb (d 0))) e
      have hp := gauss_pow_sub hr ha hb ha1 hb1 (d 0)
      have h2 : ‖coeff e (a ^ d 0 - b ^ d 0)‖ ≤
          polyradiusGaussNorm (fun _ : Fin 1 => r) (a - b) / r ^ e 0 := by
        rw [le_div_iff₀ hpos]; linarith
      exact mul_le_mul (hf d) h2 (norm_nonneg _) hM
    have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hM (div_nonneg hG hre)) hterm
    calc _ ≤ M * (polyradiusGaussNorm (fun _ : Fin 1 => r) (a - b) / r ^ e 0) * r ^ e 0 :=
          mul_le_mul_of_nonneg_right hsum hre
      _ = M * polyradiusGaussNorm (fun _ : Fin 1 => r) (a - b) := by field_simp

theorem coeff_sum_inv_pow_X_pow_mul (π : K) (q : ℕ) (h : Fin q → MvPowerSeries (Fin 1) K) (m : ℕ) :
    coeff (Finsupp.single (0 : Fin 1) m) (scaledMonomialSum π q h) =
      ∑ i : Fin q, if (i : ℕ) ≤ m then
        π⁻¹ ^ (i : ℕ) * coeff (Finsupp.single (0 : Fin 1) (m - i)) (h i) else 0 := by
  unfold scaledMonomialSum
  rw [map_sum]
  simp_rw [coeff_monomial_mul, Finsupp.single_le_iff, Finsupp.single_eq_same,
    ← Finsupp.single_tsub]

theorem scaledMonomialSum_term (hr : 0 < r) {π : K} (hπ : ‖π‖ = r) (q : ℕ)
    (h : Fin q → MvPowerSeries (Fin 1) K) {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ i m, ‖coeff (Finsupp.single (0 : Fin 1) m) (h i)‖ * r ^ m ≤ B) (m : ℕ) :
    ‖coeff (Finsupp.single (0 : Fin 1) m) (scaledMonomialSum π q h)‖ * r ^ m ≤ B := by
  rw [coeff_sum_inv_pow_X_pow_mul]
  have hrm : 0 < r ^ m := pow_pos hr m
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin q)),
      ‖(if (i : ℕ) ≤ m then
        π⁻¹ ^ (i : ℕ) * coeff (Finsupp.single (0 : Fin 1) (m - i)) (h i) else 0)‖ ≤ B / r ^ m := by
    intro i _
    split_ifs with him
    · rw [norm_mul, norm_pow, norm_inv, hπ]
      have h1 := hh i (m - i)
      have hrmi : 0 < r ^ (m - i) := pow_pos hr _
      have h2 : ‖coeff (Finsupp.single (0 : Fin 1) (m - i)) (h i)‖ ≤ B / r ^ (m - i) := by
        rw [le_div_iff₀ hrmi]; exact h1
      have hsplit : r ^ m = r ^ (i : ℕ) * r ^ (m - i) := by rw [← pow_add, Nat.add_sub_cancel' him]
      calc r⁻¹ ^ (i : ℕ) * ‖coeff (Finsupp.single (0 : Fin 1) (m - i)) (h i)‖
          ≤ r⁻¹ ^ (i : ℕ) * (B / r ^ (m - i)) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (inv_nonneg.2 hr.le) _)
        _ = B / r ^ m := by rw [hsplit, inv_pow]; field_simp
    · rw [norm_zero]; exact div_nonneg hB hrm.le
  have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hB hrm.le) hterm
  calc _ ≤ B / r ^ m * r ^ m := mul_le_mul_of_nonneg_right hsum hrm.le
    _ = B := by field_simp

theorem ph0_norm' {q : ℕ} (hq : 1 ≤ q) {c π : K} (hr : 0 < r) (hπ : ‖π‖ = r)
    (hc : ‖c‖ * r ^ q = 1) (f : Fin q → MvPowerSeries (Fin 1) K) (i : Fin q) (j : ℕ) :
    ‖coeff (Finsupp.single (0 : Fin 1) (i + q * j))
        (scaledMonomialSubstSum (monomial (Finsupp.single 0 q) c) π q f)‖ * r ^ ((i : ℕ) + q * j) =
      ‖coeff (Finsupp.single (0 : Fin 1) j) (f i)‖ := by
  have h := ph0_norm hq hr hπ hc f ((i : ℕ) + q * j)
  have e1 : ((i : ℕ) + q * j) % q = i := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  have e2 : ((i : ℕ) + q * j) / q = j := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt i.2, zero_add]
  have key : (⟨((i : ℕ) + q * j) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = i := Fin.ext e1
  rw [key, e2] at h
  exact h

theorem gaussNorm_scaledLog_substSum_eq_iSup {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ)
    {π : K} (hπ : ‖π‖ = levelRadius p n) (f : Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) K)
    (hf : ∀ i, f i ∈ tateAlgebraEqualRadius K 1 1) :
    polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (scaledMonomialSubstSum (scaledLogSeries K p n) π (p ^ (n + 1)) f) =
      ⨆ i, polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i) := by
  have hq1 : 1 ≤ p ^ (n + 1) := Nat.one_le_pow _ _ hp.pos
  have hr0 : 0 < levelRadius p n := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have : Nonempty (Fin (p ^ (n + 1))) := ⟨⟨0, hq1⟩⟩
  have hbddM : BddAbove (Set.range fun i => polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i)) :=
    (Set.finite_range _).bddAbove
  set M := ⨆ i, polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i) with hMdef
  have hfi : ∀ i, polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i) ≤ M := fun i => le_ciSup hbddM i
  have hfM : ∀ i d, ‖coeff d (f i)‖ ≤ M := by
    intro i d
    have := norm_coeff_mul_pow_le_oneVarGaussNorm (r := 1) (hf i) d
    rw [one_pow, mul_one] at this
    exact this.trans (hfi i)
  have hM0 : 0 ≤ M := (oneVarGaussNorm_nonneg (r := 1) (f ⟨0, hq1⟩)).trans (hfi _)
  have hth := contractionBound_lt_one hp
  have hth0 := contractionBound_nonneg p
  set c : K := (-1 : K) ^ (p ^ (n + 1) + 1) * (p : K) ^ n / ((p ^ (n + 1) : ℕ) : K) with hcdef
  have hc : ‖c‖ * levelRadius p n ^ (p ^ (n + 1)) = 1 := by
    rw [hcdef, mul_div_assoc, norm_neg_one_pow_mul]; exact scaledLogSeries_norm_q hp hpK n
  have hlead := scaledLogLeadingTerm_eq (K := K) p n
  rw [← hcdef] at hlead
  set P0 := scaledMonomialSubstSum (scaledLogLeadingTerm K p n) π (p ^ (n + 1)) f with hP0
  have hP0term : ∀ m, ‖coeff (Finsupp.single (0 : Fin 1) m) P0‖ * levelRadius p n ^ m ≤ M := by
    intro m
    rw [hP0, hlead, ph0_norm hq1 hr0 hπ hc]
    exact hfM _ _
  have hyp238 := hasGauss_of_term hP0term
  have hP0ge : M ≤ polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) P0 := by
    apply ciSup_le
    intro i
    apply gauss_le_of_term
    intro j
    rw [one_pow, mul_one]
    have h2 : ‖coeff (Finsupp.single (0 : Fin 1) j) (f i)‖ =
        ‖coeff (Finsupp.single (0 : Fin 1) ((i : ℕ) + p ^ (n + 1) * j)) P0‖ *
          levelRadius p n ^ ((i : ℕ) + p ^ (n + 1) * j) := by
      rw [hP0, hlead, ph0_norm' hq1 hr0 hπ hc f i j]
    rw [h2]
    exact norm_coeff_single_mul_pow_le_gaussNorm hyp238 _
  set D := scaledMonomialSum π (p ^ (n + 1)) (fun i => subst (fun _ : Fin 1 => scaledLogSeries K p n) (f i) -
    subst (fun _ : Fin 1 => scaledLogLeadingTerm K p n) (f i)) with hDdef
  have hsplit : scaledMonomialSubstSum (scaledLogSeries K p n) π (p ^ (n + 1)) f = P0 + D := by
    rw [hP0, hDdef, scaledMonomialSubstSum_eq, scaledMonomialSubstSum_eq]
    unfold scaledMonomialSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hNorm_shift_J_mul_le : ∀ m, ‖coeff (Finsupp.single (0 : Fin 1) m) D‖ * levelRadius p n ^ m ≤ M * contractionBound p := by
    apply scaledMonomialSum_term hr0 hπ _ _ (mul_nonneg hM0 hth0)
    intro i m
    have h1 := subst_sub_term hr0.le (scaledLogSeries_tate hp hpK n) (scaledLogLeadingTerm_tate p n _)
      (scaledLogSeries_const p n) (scaledLogLeadingTerm_const hp n) (scaledLogSeries_gauss_le_one hp hp3 hpK n)
      (gauss_lead hp hpK n).le (f i) hM0 (hfM i) (Finsupp.single 0 m)
    rw [Finsupp.single_eq_same] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (gauss_err hp hp3 hpK n) hM0)
  have hDbdd := hasGauss_of_term hNorm_shift_J_mul_le
  have hnDterm : ∀ m, ‖coeff (Finsupp.single (0 : Fin 1) m) (-D)‖ * levelRadius p n ^ m ≤
      M * contractionBound p := by
    intro m; rw [map_neg, norm_neg]; exact hNorm_shift_J_mul_le m
  have hnDbdd := hasGauss_of_term hnDterm
  have hPterm : ∀ m, ‖coeff (Finsupp.single (0 : Fin 1) m) (P0 + D)‖ * levelRadius p n ^ m ≤ M := by
    intro m
    rw [map_add]
    have h1 := IsUltrametricDist.norm_add_le_max (coeff (Finsupp.single (0 : Fin 1) m) P0)
      (coeff (Finsupp.single (0 : Fin 1) m) D)
    have hrm : 0 ≤ levelRadius p n ^ m := pow_nonneg hr0.le _
    have h2 := hP0term m
    have h3 := hNorm_shift_J_mul_le m
    have h4 : M * contractionBound p ≤ M := by nlinarith
    calc _ ≤ max ‖coeff (Finsupp.single (0 : Fin 1) m) P0‖
          ‖coeff (Finsupp.single (0 : Fin 1) m) D‖ * levelRadius p n ^ m :=
          mul_le_mul_of_nonneg_right h1 hrm
      _ = max (‖coeff (Finsupp.single (0 : Fin 1) m) P0‖ * levelRadius p n ^ m)
          (‖coeff (Finsupp.single (0 : Fin 1) m) D‖ * levelRadius p n ^ m) := max_mul_of_nonneg _ _ hrm
      _ ≤ M := max_le h2 (h3.trans h4)
  have hPbdd := hasGauss_of_term hPterm
  rw [hsplit]
  apply le_antisymm (gauss_le_of_term hPterm)
  have hP0eq : P0 = (P0 + D) + -D := by ring
  have h1 : polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) P0 ≤
      max (polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (P0 + D))
        (polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (-D)) := by
    conv_lhs => rw [hP0eq]
    exact gaussNorm_add_le_max _ _ _ _ (fun _ => hr0.le) (fun _ => norm_nonneg _) isNonarchimedean_norm_fun
      hPbdd hnDbdd
  have h2 := gauss_le_of_term hnDterm
  have hG := oneVarGaussNorm_nonneg (r := levelRadius p n) (P0 + D)
  rcases le_max_iff.1 (hP0ge.trans h1) with h | h
  · exact h
  · nlinarith

theorem scaledMonomialSubstSum_sub {a : MvPowerSeries (Fin 1) K} (ha0 : constantCoeff a = 0) (π : K) (q : ℕ)
    (f g : Fin q → MvPowerSeries (Fin 1) K) :
    scaledMonomialSubstSum a π q (f - g) = scaledMonomialSubstSum a π q f - scaledMonomialSubstSum a π q g := by
  unfold scaledMonomialSubstSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, subst_sub (hasSubst_fin_one_of_constantCoeff_zero ha0), mul_sub]

theorem scaledLog_substSum_injective {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ)
    {π : K} (hπ : ‖π‖ = levelRadius p n) (f g : Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) K)
    (hf : ∀ i, f i ∈ tateAlgebraEqualRadius K 1 1) (hg : ∀ i, g i ∈ tateAlgebraEqualRadius K 1 1)
    (h : scaledMonomialSubstSum (scaledLogSeries K p n) π (p ^ (n + 1)) f = scaledMonomialSubstSum (scaledLogSeries K p n) π (p ^ (n + 1)) g) :
    f = g := by
  have hfg : ∀ i, (f - g) i ∈ tateAlgebraEqualRadius K 1 1 := fun i => sub_mem (hf i) (hg i)
  have h0 := gaussNorm_scaledLog_substSum_eq_iSup hp hp3 hpK n hπ (f - g) hfg
  have hz0 : polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (0 : MvPowerSeries (Fin 1) K) = 0 :=
    gaussNorm_zero _ _ norm_zero
  rw [scaledMonomialSubstSum_sub (scaledLogSeries_const p n), h, sub_self, hz0] at h0
  funext i
  have hle : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) ((f - g) i) ≤ 0 := by
    refine le_trans ?_ h0.symm.le
    exact le_ciSup (f := fun j => polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) ((f - g) j))
      (Set.finite_range _).bddAbove i
  have hz : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) ((f - g) i) = 0 :=
    le_antisymm hle (oneVarGaussNorm_nonneg _)
  have := (gaussNorm_eq_zero_iff (fun a : K => ‖a‖) (fun _ : Fin 1 => (1 : ℝ)) ((f - g) i)
    norm_zero (fun _ => norm_nonneg _)
    (fun x hx => norm_eq_zero.1 hx) (fun _ => one_pos) (hasGaussNorm_of_mem_oneVarTateAlgebra (hfg i))).1 hz
  exact sub_eq_zero.1 this

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
