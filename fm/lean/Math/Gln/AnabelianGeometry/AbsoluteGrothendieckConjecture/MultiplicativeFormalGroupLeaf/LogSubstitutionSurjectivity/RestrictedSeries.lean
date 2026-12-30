import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.Isometry

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Surj

open MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem tate_of_approx {ρ : ℝ} (hρ : 0 ≤ ρ) {f : MvPowerSeries (Fin 1) K}
    (h : ∀ ε > 0, ∃ g ∈ tateAlgebraEqualRadius K 1 ρ,
      ∀ m : ℕ, ‖coeff (Finsupp.single (0 : Fin 1) m) (f - g)‖ * ρ ^ m ≤ ε) :
    f ∈ tateAlgebraEqualRadius K 1 ρ := by
  show Filter.Tendsto _ _ _
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h (ε / 2) (half_pos hε)
  have hg' : Filter.Tendsto
      (fun t : Fin 1 →₀ ℕ => ‖coeff t g‖ * t.prod (fun (i : Fin 1) (k : ℕ) =>
        (fun _ : Fin 1 => ρ) i ^ k)) Filter.cofinite (𝓝 0) := hg
  rw [NormedAddGroup.tendsto_nhds_zero] at hg'
  filter_upwards [hg' (ε / 2) (half_pos hε)] with t ht
  rw [finsupp_fin_one_prod_const_pow] at ht ⊢
  have hw : 0 ≤ ρ ^ t 0 := pow_nonneg hρ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hw)] at ht ⊢
  have h1 := hfg (t 0)
  rw [← finsupp_fin_one_eq_single₅ t, map_sub] at h1
  have h2 : coeff t f = (coeff t f - coeff t g) + coeff t g := by ring
  have h3 := IsUltrametricDist.norm_add_le_max (coeff t f - coeff t g) (coeff t g)
  rw [← h2] at h3
  calc ‖coeff t f‖ * ρ ^ t 0 ≤ max ‖coeff t f - coeff t g‖ ‖coeff t g‖ * ρ ^ t 0 :=
        mul_le_mul_of_nonneg_right h3 hw
    _ = max (‖coeff t f - coeff t g‖ * ρ ^ t 0) (‖coeff t g‖ * ρ ^ t 0) :=
        max_mul_of_nonneg _ _ hw
    _ < ε := max_lt (by linarith) (by linarith)

theorem subst_term' {r : ℝ} (hr : 0 ≤ r) {a : MvPowerSeries (Fin 1) K}
    (ha : a ∈ tateAlgebraEqualRadius K 1 r) (ha0 : constantCoeff a = 0)
    (ha1 : polyradiusGaussNorm (fun _ : Fin 1 => r) a ≤ 1)
    (f : MvPowerSeries (Fin 1) K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ d, ‖coeff d f‖ ≤ M)
    (e : Fin 1 →₀ ℕ) :
    ‖coeff e (subst (fun _ : Fin 1 => a) f)‖ * r ^ e 0 ≤ M := by
  rw [coeff_subst_fin_one_eq_finsum ha0, finsum_eq_sum _ (subst_finite ha0 f e)]
  have hre : 0 ≤ r ^ e 0 := pow_nonneg hr _
  rcases hre.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact hM
  · have hterm : ∀ d ∈ (subst_finite ha0 f e).toFinset,
        ‖coeff d f • coeff e (a ^ d 0)‖ ≤ M * (1 / r ^ e 0) := by
      intro d _
      rw [norm_smul]
      have hc := norm_coeff_mul_pow_le_oneVarGaussNorm (pow_mem ha (d 0)) e
      have hp := gauss_pow_le_one hr ha ha1 (d 0)
      have h2 : ‖coeff e (a ^ d 0)‖ ≤ 1 / r ^ e 0 := by
        rw [le_div_iff₀ hpos]; linarith
      exact mul_le_mul (hf d) h2 (norm_nonneg _) hM
    have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hM (div_nonneg zero_le_one hre)) hterm
    calc _ ≤ M * (1 / r ^ e 0) * r ^ e 0 := mul_le_mul_of_nonneg_right hsum hre
      _ = _ := by field_simp

theorem norm_coeff_subst_mul_pow_le₂ {r : ℝ} (hr : 0 ≤ r) {a : MvPowerSeries (Fin 1) K}
    (ha : a ∈ tateAlgebraEqualRadius K 1 r) (ha0 : constantCoeff a = 0)
    (ha1 : polyradiusGaussNorm (fun _ : Fin 1 => r) a ≤ 1)
    (f : MvPowerSeries (Fin 1) K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ d, ‖coeff d f‖ ≤ M) (m : ℕ) :
    ‖coeff (Finsupp.single (0 : Fin 1) m) (subst (fun _ : Fin 1 => a) f)‖ * r ^ m ≤ M := by
  have h := subst_term' hr ha ha0 ha1 f hM hf (Finsupp.single 0 m)
  rwa [Finsupp.single_eq_same] at h

theorem subst_restricted_mem_tateAlgebraEqualRadius {r : ℝ} (hr : 0 ≤ r) {a : MvPowerSeries (Fin 1) K}
    (ha : a ∈ tateAlgebraEqualRadius K 1 r) (ha0 : constantCoeff a = 0)
    (ha1 : polyradiusGaussNorm (fun _ : Fin 1 => r) a ≤ 1)
    {f : MvPowerSeries (Fin 1) K} (hf : f ∈ tateAlgebraEqualRadius K 1 1) :
    subst (fun _ : Fin 1 => a) f ∈ tateAlgebraEqualRadius K 1 r := by
  classical
  apply tate_of_approx hr
  intro ε hε
  have hf' : Filter.Tendsto
      (fun t : Fin 1 →₀ ℕ => ‖coeff t f‖ * t.prod (fun (i : Fin 1) (k : ℕ) =>
        (fun _ : Fin 1 => (1 : ℝ)) i ^ k)) Filter.cofinite (𝓝 0) := hf
  rw [NormedAddGroup.tendsto_nhds_zero] at hf'
  have hfin := Filter.eventually_cofinite.1 (hf' ε hε)
  set S := hfin.toFinset with hS
  set P : MvPowerSeries (Fin 1) K := ∑ t ∈ S, monomial t (coeff t f) with hP
  have hsub := hasSubst_fin_one_of_constantCoeff_zero ha0
  refine ⟨subst (fun _ : Fin 1 => a) P, ?_, ?_⟩
  · rw [hP, ← substAlgHom_apply hsub, map_sum]
    refine Subring.sum_mem _ fun t _ => ?_
    rw [substAlgHom_apply, subst_monomial hsub, finsupp_fin_one_prod_series_pow]
    refine Subring.mul_mem _ ?_ (Subring.pow_mem _ ha _)
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact isRestricted_C _ _
  · intro m
    rw [← subst_sub hsub]
    apply norm_coeff_subst_mul_pow_le₂ hr ha ha0 ha1 _ hε.le
    intro d
    rw [map_sub, hP, map_sum]
    simp_rw [coeff_monomial]
    rw [Finset.sum_ite_eq]
    split_ifs with hd
    · rw [sub_self, norm_zero]; exact hε.le
    · rw [sub_zero]
      have hd' : d ∉ {t | ¬ ‖‖coeff t f‖ * t.prod (fun (i : Fin 1) (k : ℕ) =>
          (fun _ : Fin 1 => (1 : ℝ)) i ^ k)‖ < ε} := by
        intro h; exact hd (hfin.mem_toFinset.2 h)
      simp only [Set.mem_ofPred_eq, not_not] at hd'
      rw [finsupp_fin_one_prod_const_pow, one_pow, mul_one, norm_norm] at hd'
      exact hd'.le

theorem scaledMonomialSubstSum_mem_tateAlgebraEqualRadius {r : ℝ} (hr : 0 ≤ r) {a : MvPowerSeries (Fin 1) K}
    (ha : a ∈ tateAlgebraEqualRadius K 1 r) (ha0 : constantCoeff a = 0)
    (ha1 : polyradiusGaussNorm (fun _ : Fin 1 => r) a ≤ 1) (π : K) (q : ℕ)
    {f : Fin q → MvPowerSeries (Fin 1) K} (hf : ∀ i, f i ∈ tateAlgebraEqualRadius K 1 1) :
    scaledMonomialSubstSum a π q f ∈ tateAlgebraEqualRadius K 1 r := by
  unfold scaledMonomialSubstSum
  refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ (isRestricted_monomial _ _ _) ?_
  exact subst_restricted_mem_tateAlgebraEqualRadius hr ha ha0 ha1 (hf i)

def residueClassReindex (π c : K) (q : ℕ) (g : MvPowerSeries (Fin 1) K) : Fin q → MvPowerSeries (Fin 1) K :=
  fun i t => π ^ (i : ℕ) * c⁻¹ ^ (t 0) * coeff (Finsupp.single 0 ((i : ℕ) + q * t 0)) g

theorem residueClassReindex_coeff (π c : K) (q : ℕ) (g : MvPowerSeries (Fin 1) K) (i : Fin q) (j : ℕ) :
    coeff (Finsupp.single (0 : Fin 1) j) (residueClassReindex π c q g i) =
      π ^ (i : ℕ) * c⁻¹ ^ j * coeff (Finsupp.single 0 ((i : ℕ) + q * j)) g := by
  show π ^ (i : ℕ) * c⁻¹ ^ ((Finsupp.single (0 : Fin 1) j) 0) *
      coeff (Finsupp.single 0 ((i : ℕ) + q * (Finsupp.single (0 : Fin 1) j) 0)) g = _
  rw [Finsupp.single_eq_same]

theorem residueClassReindex_sub (π c : K) (q : ℕ) (g h : MvPowerSeries (Fin 1) K) :
    residueClassReindex π c q (g - h) = residueClassReindex π c q g - residueClassReindex π c q h := by
  funext i
  refine MvPowerSeries.ext fun t => ?_
  obtain ⟨j, rfl⟩ : ∃ j, t = Finsupp.single 0 j := ⟨t 0, finsupp_fin_one_eq_single₅ t⟩
  rw [Pi.sub_apply, map_sub, residueClassReindex_coeff, residueClassReindex_coeff, residueClassReindex_coeff, map_sub]
  ring

theorem ph0_inv {q : ℕ} (hq : 1 ≤ q) {π c : K} (hπ : π ≠ 0) (hc : c ≠ 0)
    (g : MvPowerSeries (Fin 1) K) :
    scaledMonomialSubstSum (monomial (Finsupp.single 0 q) c) π q (residueClassReindex π c q g) = g := by
  refine MvPowerSeries.ext fun t => ?_
  obtain ⟨m, rfl⟩ : ∃ m, t = Finsupp.single 0 m := ⟨t 0, finsupp_fin_one_eq_single₅ t⟩
  rw [ph0_coeff hq, residueClassReindex_coeff]
  simp only
  rw [Nat.mod_add_div m q]
  rw [inv_pow, inv_pow]
  field_simp

theorem residueClassReindex_norm {q : ℕ} {π c : K} {r : ℝ} (hπ : ‖π‖ = r) (hc : ‖c‖ * r ^ q = 1)
    (g : MvPowerSeries (Fin 1) K) (i : Fin q) (j : ℕ) :
    ‖coeff (Finsupp.single (0 : Fin 1) j) (residueClassReindex π c q g i)‖ =
      ‖coeff (Finsupp.single (0 : Fin 1) ((i : ℕ) + q * j)) g‖ * r ^ ((i : ℕ) + q * j) := by
  rw [residueClassReindex_coeff, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, hπ,
    inv_eq_of_mul_eq_one_right hc, pow_add, pow_mul]
  ring

theorem residueClassReindex_tate {q : ℕ} (hq : 1 ≤ q) {π c : K} {r : ℝ} (hπ : ‖π‖ = r)
    (hc : ‖c‖ * r ^ q = 1) {g : MvPowerSeries (Fin 1) K} (hg : g ∈ tateAlgebraEqualRadius K 1 r)
    (i : Fin q) : residueClassReindex π c q g i ∈ tateAlgebraEqualRadius K 1 1 := by
  have hg' : Filter.Tendsto
      (fun t : Fin 1 →₀ ℕ => ‖coeff t g‖ * t.prod (fun (i : Fin 1) (k : ℕ) =>
        (fun _ : Fin 1 => r) i ^ k)) Filter.cofinite (𝓝 0) := hg
  set φ : (Fin 1 →₀ ℕ) → (Fin 1 →₀ ℕ) := fun t => Finsupp.single 0 ((i : ℕ) + q * t 0) with hφ
  have hinj : Function.Injective φ := by
    intro t₁ t₂ h
    have h1 := Finsupp.single_injective (0 : Fin 1) h
    have h2 : t₁ 0 = t₂ 0 := by
      have : q * t₁ 0 = q * t₂ 0 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    rw [finsupp_fin_one_eq_single₅ t₁, finsupp_fin_one_eq_single₅ t₂, h2]
  have hcomp := hg'.comp hinj.tendsto_cofinite
  show Filter.Tendsto _ _ _
  refine hcomp.congr fun t => ?_
  simp only [Function.comp_apply, hφ]
  rw [finsupp_fin_one_prod_const_pow, finsupp_fin_one_prod_const_pow, one_pow, mul_one, Finsupp.single_eq_same]
  conv_rhs => rw [finsupp_fin_one_eq_single₅ t]
  rw [residueClassReindex_norm hπ hc]

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Surj
