import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.TateAlgebra
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open MvPowerSeries

noncomputable section

variable {K K' : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField K'] [IsUltrametricDist K'] [CompleteSpace K']
  {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {r : σ → ℝ} [posPolyradius r] {r' : τ → ℝ} [posPolyradius r']

def polyradiusTateAlgebra₂.X (i : σ) : polyradiusTateAlgebra₂ K σ r :=
  polyradiusTateAlgebra₂.mk (MvPowerSeries.X i) (by
    rw [MvPowerSeries.X_def]
    exact MvPowerSeries.isRestricted_monomial r _ _)

@[simp] theorem polyradiusTateAlgebra₂.val_X (i : σ) : (polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r).val = MvPowerSeries.X i := rfl


theorem radPow_add (s t : σ →₀ ℕ) :
    (s + t).prod (r · ^ ·) = s.prod (r · ^ ·) * t.prod (r · ^ ·) :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem radPow_single (i : σ) : (Finsupp.single i 1).prod (r · ^ ·) = r i := by
  rw [Finsupp.prod_single_index (h := fun (x1 : σ) (x2 : ℕ) => r x1 ^ x2) (pow_zero _), pow_one]

theorem mvPowerSeries_coeff_X_mul (i : σ) (φ : MvPowerSeries σ K) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.X i * φ) =
      if Finsupp.single i 1 ≤ m then MvPowerSeries.coeff (m - Finsupp.single i 1) φ else 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]

theorem polyradiusTateAlgebra_norm_X_mul (i : σ) (g : polyradiusTateAlgebra₂ K σ r) :
    ‖(polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r) * g‖ = r i * ‖g‖ := by
  have hpos : ∀ k, 0 < r k := posPolyradius.pos
  have hri : 0 < r i := hpos i
  apply le_antisymm
  · rw [polyradiusTateAlgebra₂.norm_def]
    refine (mvPowerSeriesGaussNorm_le_iff hpos _ _ (mul_nonneg hri.le (norm_nonneg g))).2 fun m => ?_
    rw [polyradiusTateAlgebra₂.val_mul, polyradiusTateAlgebra₂.val_X, mvPowerSeries_coeff_X_mul]
    split_ifs with hm
    · have hm' : m = Finsupp.single i 1 + (m - Finsupp.single i 1) := (add_tsub_cancel_of_le hm).symm
      have hP : m.prod (r · ^ ·) = r i * (m - Finsupp.single i 1).prod (r · ^ ·) := by
        conv_lhs => rw [hm']
        rw [radPow_add, radPow_single]
      rw [hP]
      calc ‖MvPowerSeries.coeff (m - Finsupp.single i 1) g.val‖ *
            (r i * (m - Finsupp.single i 1).prod (r · ^ ·))
          = r i * (‖MvPowerSeries.coeff (m - Finsupp.single i 1) g.val‖ *
            (m - Finsupp.single i 1).prod (r · ^ ·)) := by ring
        _ ≤ r i * ‖g‖ := mul_le_mul_of_nonneg_left (mvPowerSeriesGaussNorm_coeff_le hpos g _) hri.le
    · rw [norm_zero, zero_mul]
      exact mul_nonneg hri.le (norm_nonneg g)
  · rw [← le_div_iff₀' hri, polyradiusTateAlgebra₂.norm_def g]
    refine (mvPowerSeriesGaussNorm_le_iff hpos g _ (div_nonneg (norm_nonneg _) hri.le)).2 fun m => ?_
    rw [le_div_iff₀ hri]
    have h1 : ‖MvPowerSeries.coeff (m + Finsupp.single i 1) ((polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r) * g).val‖ *
        (m + Finsupp.single i 1).prod (r · ^ ·) ≤ ‖(polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r) * g‖ :=
      mvPowerSeriesGaussNorm_coeff_le hpos _ _
    rw [polyradiusTateAlgebra₂.val_mul, polyradiusTateAlgebra₂.val_X, mvPowerSeries_coeff_X_mul, if_pos le_add_self,
      add_tsub_cancel_right, radPow_add, radPow_single] at h1
    rw [mul_assoc]
    exact h1

theorem polyradiusTateAlgebra₂.norm_X (i : σ) : ‖(polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r)‖ = r i := by
  have h := polyradiusTateAlgebra_norm_X_mul (K := K) i (1 : polyradiusTateAlgebra₂ K σ r)
  rwa [mul_one, norm_one, mul_one] at h


theorem polyradiusTateAlgebra_coeff_tsum {ι : Type*} {u : ι → polyradiusTateAlgebra₂ K σ r} (hu : Summable u) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (∑' k, u k).val = ∑' k, MvPowerSeries.coeff m (u k).val := by
  have hpos : ∀ k, 0 < r k := posPolyradius.pos
  let L : polyradiusTateAlgebra₂ K σ r →+ K :=
    (MvPowerSeries.coeff (R := K) m).toAddMonoidHom.comp
      (polyradiusTateAlgebra₂.valHom (K := K) (σ := σ) (r := r)).toAddMonoidHom
  have hL : Continuous L := by
    refine AddMonoidHomClass.continuous_of_bound L (m.prod (r · ^ ·))⁻¹ fun x => ?_
    show ‖MvPowerSeries.coeff m x.val‖ ≤ (m.prod (r · ^ ·))⁻¹ * ‖x‖
    rw [← div_eq_inv_mul, le_div_iff₀ (tt_radPow_pos m)]
    exact mvPowerSeriesGaussNorm_coeff_le hpos x m
  exact ((hu.hasSum.map L hL).tsum_eq).symm

theorem polyradiusTateAlgebra_val_pow (x : polyradiusTateAlgebra₂ K σ r) (n : ℕ) : (x ^ n).val = x.val ^ n :=
  map_pow polyradiusTateAlgebra₂.valHom x n

theorem polyradiusTateAlgebra_val_prod {ι : Type*} (s : Finset ι) (f : ι → polyradiusTateAlgebra₂ K σ r) :
    (∏ k ∈ s, f k).val = ∏ k ∈ s, (f k).val :=
  map_prod polyradiusTateAlgebra₂.valHom f s

theorem mvPowerSeries_prod_monomial {ι : Type*} (s : Finset ι) (n : ι → σ →₀ ℕ) (a : ι → K) :
    ∏ k ∈ s, MvPowerSeries.monomial (n k) (a k) =
      MvPowerSeries.monomial (∑ k ∈ s, n k) (∏ k ∈ s, a k) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_empty, MvPowerSeries.monomial_zero_one]
  · intro x s hx ih
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx, ih,
      MvPowerSeries.monomial_mul_monomial]

theorem mvPowerSeries_monomial_pow (n : σ →₀ ℕ) (a : K) (k : ℕ) :
    (MvPowerSeries.monomial n a) ^ k = MvPowerSeries.monomial (k • n) (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_smul, pow_zero, MvPowerSeries.monomial_zero_one]
  | succ k ih => rw [pow_succ, ih, MvPowerSeries.monomial_mul_monomial, succ_nsmul, pow_succ]

theorem val_C_mul_prod_pow_eq_monomial (π : σ → τ) (c : σ → K') (g : σ → polyradiusTateAlgebra₂ K' τ r')
    (hgdef : ∀ i, (g i).val = MvPowerSeries.C (c i) * MvPowerSeries.X (π i)) (b : K')
    (I : σ →₀ ℕ) :
    (polyradiusTateAlgebra₂.C b * ∏ i, g i ^ I i).val =
      MvPowerSeries.monomial (I.mapDomain π) (b * ∏ i, c i ^ I i) := by
  have h1 : ∀ i, (g i ^ I i).val =
      MvPowerSeries.monomial (I i • Finsupp.single (π i) 1) (c i ^ I i) := by
    intro i
    rw [polyradiusTateAlgebra_val_pow, hgdef, MvPowerSeries.X_def, ← MvPowerSeries.monomial_zero_eq_C_apply,
      MvPowerSeries.monomial_mul_monomial, zero_add, mul_one, mvPowerSeries_monomial_pow]
  have hmd : ∑ i, I i • Finsupp.single (π i) 1 = I.mapDomain π := by
    rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ => Finsupp.single_zero _)]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [polyradiusTateAlgebra₂.val_mul, polyradiusTateAlgebra₂.val_C, polyradiusTateAlgebra_val_prod]
  simp_rw [h1]
  rw [mvPowerSeries_prod_monomial, ← MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.monomial_mul_monomial, zero_add, hmd]

theorem val_monoX (a : K) (I : σ →₀ ℕ) :
    (polyradiusTateAlgebra₂.C a * ∏ i, (polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r) ^ I i).val =
      MvPowerSeries.monomial I a := by
  have h := val_C_mul_prod_pow_eq_monomial (id : σ → σ) (fun _ => (1 : K))
    (polyradiusTateAlgebra₂.X : σ → polyradiusTateAlgebra₂ K σ r) (fun i => by simp) a I
  rw [h, Finsupp.mapDomain_id]
  simp

theorem norm_C_mul_prod_pow_le (j : K →+* K') (hj : ∀ x, ‖j x‖ = ‖x‖) (g : σ → polyradiusTateAlgebra₂ K' τ r')
    (hg : ∀ i, ‖g i‖ ≤ r i) (a : K) (I : σ →₀ ℕ) :
    ‖polyradiusTateAlgebra₂.C (j a) * ∏ i, g i ^ I i‖ ≤ ‖a‖ * I.prod (r · ^ ·) := by
  have hpos' : ∀ k, 0 < r' k := posPolyradius.pos
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
  · exact (by rw [polyradiusTateAlgebra₂.norm_def, polyradiusTateAlgebra₂.val_C, mvPowerSeriesGaussNorm_C hpos', hj] :
      ‖(polyradiusTateAlgebra₂.C (j a) : polyradiusTateAlgebra₂ K' τ r')‖ = ‖a‖).le
  · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine (Finset.norm_prod_le _ _).trans
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hg i) _)

theorem summable_tateSubst_terms (j : K →+* K') (hj : ∀ x, ‖j x‖ = ‖x‖) (g : σ → polyradiusTateAlgebra₂ K' τ r')
    (hg : ∀ i, ‖g i‖ ≤ r i) (f : polyradiusTateAlgebra₂ K σ r) :
    Summable fun I : σ →₀ ℕ => polyradiusTateAlgebra₂.C (j (MvPowerSeries.coeff I f.val)) * ∏ i, g i ^ I i := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  exact squeeze_zero_norm (fun I => norm_C_mul_prod_pow_le j hj g hg _ I) f.restricted

def tateSubstSeries (j : K →+* K') (g : σ → polyradiusTateAlgebra₂ K' τ r') (f : polyradiusTateAlgebra₂ K σ r) :
    polyradiusTateAlgebra₂ K' τ r' :=
  ∑' I : σ →₀ ℕ, polyradiusTateAlgebra₂.C (j (MvPowerSeries.coeff I f.val)) * ∏ i, g i ^ I i

theorem tateSubstSeries_C (j : K →+* K') (g : σ → polyradiusTateAlgebra₂ K' τ r') (c : K) :
    tateSubstSeries j g (polyradiusTateAlgebra₂.C c : polyradiusTateAlgebra₂ K σ r) = polyradiusTateAlgebra₂.C (j c) := by
  unfold tateSubstSeries
  rw [tsum_eq_single 0 (fun I hI => by
    rw [polyradiusTateAlgebra₂.val_C, MvPowerSeries.coeff_C, if_neg hI, map_zero, map_zero, zero_mul]),
    polyradiusTateAlgebra₂.val_C, MvPowerSeries.coeff_C, if_pos rfl]
  simp

theorem tateSubstSeries_one (j : K →+* K') (g : σ → polyradiusTateAlgebra₂ K' τ r') :
    tateSubstSeries j g (1 : polyradiusTateAlgebra₂ K σ r) = 1 := by
  have h := tateSubstSeries_C (r := r) j g 1
  rwa [map_one, map_one, map_one] at h

theorem tateSubstSeries_zero (j : K →+* K') (g : σ → polyradiusTateAlgebra₂ K' τ r') :
    tateSubstSeries j g (0 : polyradiusTateAlgebra₂ K σ r) = 0 := by
  unfold tateSubstSeries
  simp only [polyradiusTateAlgebra₂.val_zero, map_zero, zero_mul, tsum_zero]

theorem tateSubstSeries_add (j : K →+* K') (hj : ∀ x, ‖j x‖ = ‖x‖) (g : σ → polyradiusTateAlgebra₂ K' τ r')
    (hg : ∀ i, ‖g i‖ ≤ r i) (f f' : polyradiusTateAlgebra₂ K σ r) :
    tateSubstSeries j g (f + f') = tateSubstSeries j g f + tateSubstSeries j g f' := by
  unfold tateSubstSeries
  rw [← (summable_tateSubst_terms j hj g hg f).tsum_add (summable_tateSubst_terms j hj g hg f')]
  refine tsum_congr fun I => ?_
  rw [polyradiusTateAlgebra₂.val_add, map_add, map_add, map_add, add_mul]

theorem tateSubstSeries_mul (j : K →+* K') (hj : ∀ x, ‖j x‖ = ‖x‖) (g : σ → polyradiusTateAlgebra₂ K' τ r')
    (hg : ∀ i, ‖g i‖ ≤ r i) (f f' : polyradiusTateAlgebra₂ K σ r) :
    tateSubstSeries j g (f * f') = tateSubstSeries j g f * tateSubstSeries j g f' := by
  have h1 := summable_tateSubst_terms j hj g hg f
  have h2 := summable_tateSubst_terms j hj g hg f'
  have h12 := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_mul_cofinite_nhds_zero h1.tendsto_cofinite_zero h2.tendsto_cofinite_zero)
  unfold tateSubstSeries
  rw [h1.tsum_mul_tsum_eq_tsum_sum_antidiagonal h2 h12]
  refine tsum_congr fun n => ?_
  rw [polyradiusTateAlgebra₂.val_mul, MvPowerSeries.coeff_mul, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, map_mul, map_mul]
  have hprod : ∏ i, g i ^ (p.1 + p.2) i = (∏ i, g i ^ p.1 i) * ∏ i, g i ^ p.2 i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Finsupp.add_apply, pow_add]
  rw [hprod]
  ring

def polyradiusTateAlgebra₂.subst (j : K →+* K') (hj : ∀ x, ‖j x‖ = ‖x‖) (g : σ → polyradiusTateAlgebra₂ K' τ r')
    (hg : ∀ i, ‖g i‖ ≤ r i) : polyradiusTateAlgebra₂ K σ r →+* polyradiusTateAlgebra₂ K' τ r' where
  toFun f := ∑' I : σ →₀ ℕ, polyradiusTateAlgebra₂.C (j (MvPowerSeries.coeff I f.val)) * ∏ i, g i ^ I i
  map_one' := tateSubstSeries_one j g
  map_mul' f f' := tateSubstSeries_mul j hj g hg f f'
  map_zero' := tateSubstSeries_zero j g
  map_add' f f' := tateSubstSeries_add j hj g hg f f'

theorem polyradiusTateAlgebra_subst_apply (j : K →+* K') (hj : ∀ x, ‖j x‖ = ‖x‖) (g : σ → polyradiusTateAlgebra₂ K' τ r')
    (hg : ∀ i, ‖g i‖ ≤ r i) (f : polyradiusTateAlgebra₂ K σ r) :
    polyradiusTateAlgebra₂.subst j hj g hg f = tateSubstSeries j g f := rfl

theorem polyradiusTateAlgebra₂.subst_summable (j : K →+* K') (hj : ∀ x, ‖j x‖ = ‖x‖) (g : σ → polyradiusTateAlgebra₂ K' τ r')
    (hg : ∀ i, ‖g i‖ ≤ r i) (f : polyradiusTateAlgebra₂ K σ r) :
    Summable fun I : σ →₀ ℕ => polyradiusTateAlgebra₂.C (j (MvPowerSeries.coeff I f.val)) * ∏ i, g i ^ I i := by
  exact summable_tateSubst_terms j hj g hg f

theorem polyradiusTateAlgebra₂.subst_norm (j : K →+* K') (hj : ∀ x, ‖j x‖ = ‖x‖) (g : σ → polyradiusTateAlgebra₂ K' τ r')
    (hg : ∀ i, ‖g i‖ ≤ r i) (f : polyradiusTateAlgebra₂ K σ r) : ‖polyradiusTateAlgebra₂.subst j hj g hg f‖ ≤ ‖f‖ := by
  rw [polyradiusTateAlgebra_subst_apply]
  unfold tateSubstSeries
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg f) fun I => ?_
  exact (norm_C_mul_prod_pow_le j hj g hg _ I).trans (mvPowerSeriesGaussNorm_coeff_le posPolyradius.pos f I)

theorem polyradiusTateAlgebra₂.subst_X (j : K →+* K') (hj : ∀ x, ‖j x‖ = ‖x‖) (g : σ → polyradiusTateAlgebra₂ K' τ r')
    (hg : ∀ i, ‖g i‖ ≤ r i) (i : σ) : polyradiusTateAlgebra₂.subst j hj g hg (polyradiusTateAlgebra₂.X i) = g i := by
  rw [polyradiusTateAlgebra_subst_apply]
  unfold tateSubstSeries
  rw [tsum_eq_single (Finsupp.single i 1) (fun I hI => by
    rw [polyradiusTateAlgebra₂.val_X, MvPowerSeries.coeff_X, if_neg hI, map_zero, map_zero, zero_mul]),
    polyradiusTateAlgebra₂.val_X, MvPowerSeries.coeff_X, if_pos rfl, map_one, map_one, one_mul,
    Finset.prod_eq_single i (fun k _ hk => by simp [hk])
      (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same, pow_one]

theorem polyradiusTateAlgebra₂.subst_C (j : K →+* K') (hj : ∀ x, ‖j x‖ = ‖x‖) (g : σ → polyradiusTateAlgebra₂ K' τ r')
    (hg : ∀ i, ‖g i‖ ≤ r i) (c : K) : polyradiusTateAlgebra₂.subst j hj g hg (polyradiusTateAlgebra₂.C c) = polyradiusTateAlgebra₂.C (j c) := by
  rw [polyradiusTateAlgebra_subst_apply]
  exact tateSubstSeries_C j g c

theorem polyradiusTateAlgebra_hasSum_monomial (f : polyradiusTateAlgebra₂ K σ r) :
    HasSum (fun I : σ →₀ ℕ => polyradiusTateAlgebra₂.C (MvPowerSeries.coeff I f.val) *
      ∏ i, (polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r) ^ I i) f := by
  have hs : Summable fun I : σ →₀ ℕ => polyradiusTateAlgebra₂.C (MvPowerSeries.coeff I f.val) *
      ∏ i, (polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r) ^ I i :=
    summable_tateSubst_terms (RingHom.id K) (fun _ => rfl) (polyradiusTateAlgebra₂.X : σ → polyradiusTateAlgebra₂ K σ r)
      (fun i => (polyradiusTateAlgebra₂.norm_X i).le) f
  convert hs.hasSum using 1
  apply polyradiusTateAlgebra₂.ext
  refine MvPowerSeries.ext fun m => ?_
  rw [polyradiusTateAlgebra_coeff_tsum hs m]
  simp_rw [val_monoX, MvPowerSeries.coeff_monomial]
  rw [tsum_eq_single m (fun I hI => if_neg (fun h => hI h.symm)), if_pos rfl]

theorem polyradiusTateAlgebra₂.hom_ext (φ ψ : polyradiusTateAlgebra₂ K σ r →+* polyradiusTateAlgebra₂ K' τ r')
    (hφ : ∀ f, ‖φ f‖ ≤ ‖f‖) (hψ : ∀ f, ‖ψ f‖ ≤ ‖f‖)
    (hC : ∀ c, φ (polyradiusTateAlgebra₂.C c) = ψ (polyradiusTateAlgebra₂.C c)) (hX : ∀ i, φ (polyradiusTateAlgebra₂.X i) = ψ (polyradiusTateAlgebra₂.X i)) :
    φ = ψ := by
  ext f
  have hcφ : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 (fun x => by rw [one_mul]; exact hφ x)
  have hcψ : Continuous ψ :=
    AddMonoidHomClass.continuous_of_bound ψ 1 (fun x => by rw [one_mul]; exact hψ x)
  have hs := polyradiusTateAlgebra_hasSum_monomial f
  have hF : (φ ∘ fun I : σ →₀ ℕ => polyradiusTateAlgebra₂.C (MvPowerSeries.coeff I f.val) *
      ∏ i, (polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r) ^ I i) =
      (ψ ∘ fun I : σ →₀ ℕ => polyradiusTateAlgebra₂.C (MvPowerSeries.coeff I f.val) *
      ∏ i, (polyradiusTateAlgebra₂.X i : polyradiusTateAlgebra₂ K σ r) ^ I i) := by
    funext I
    simp only [Function.comp_apply, map_mul, map_prod, map_pow, hC, hX]
  have h1 := hs.map φ hcφ
  rw [hF] at h1
  exact h1.unique (hs.map ψ hcψ)

theorem polyradiusTateAlgebra₂.subst_coeff_rename (j : K →+* K') (hj : ∀ x, ‖j x‖ = ‖x‖) (π : σ → τ)
    (hπ : Function.Injective π) (c : σ → K') (g : σ → polyradiusTateAlgebra₂ K' τ r')
    (hgdef : ∀ i, (g i).val = MvPowerSeries.C (c i) * MvPowerSeries.X (π i))
    (hg : ∀ i, ‖g i‖ ≤ r i) (f : polyradiusTateAlgebra₂ K σ r) (I : σ →₀ ℕ) :
    MvPowerSeries.coeff (I.mapDomain π) (polyradiusTateAlgebra₂.subst j hj g hg f).val =
      j (MvPowerSeries.coeff I f.val) * ∏ i, c i ^ I i := by
  rw [polyradiusTateAlgebra_subst_apply]
  unfold tateSubstSeries
  rw [polyradiusTateAlgebra_coeff_tsum (summable_tateSubst_terms j hj g hg f)]
  simp_rw [val_C_mul_prod_pow_eq_monomial π c g hgdef, MvPowerSeries.coeff_monomial]
  rw [tsum_eq_single I (fun J hJ => if_neg (fun h => hJ (Finsupp.mapDomain_injective hπ h).symm)),
    if_pos rfl]

theorem polyradiusTateAlgebra₂.div_X (i : σ) (f : polyradiusTateAlgebra₂ K σ r)
    (hf : ∀ I : σ →₀ ℕ, I i = 0 → MvPowerSeries.coeff I f.val = 0) :
    ∃ g : polyradiusTateAlgebra₂ K σ r, f = polyradiusTateAlgebra₂.X i * g ∧ ‖g‖ = ‖f‖ / r i := by
  have hri : 0 < r i := posPolyradius.pos i
  let G : MvPowerSeries σ K := fun I => MvPowerSeries.coeff (I + Finsupp.single i 1) f.val
  have hG : ∀ I, MvPowerSeries.coeff I G = MvPowerSeries.coeff (I + Finsupp.single i 1) f.val :=
    fun I => by rw [MvPowerSeries.coeff_apply]
  have hGr : MvPowerSeries.IsRestricted r G := by
    have h0 : Filter.Tendsto (fun I : σ →₀ ℕ => ‖MvPowerSeries.coeff (I + Finsupp.single i 1) f.val‖ *
        (I + Finsupp.single i 1).prod (r · ^ ·)) Filter.cofinite (nhds 0) :=
      f.restricted.comp (add_left_injective (Finsupp.single i 1)).tendsto_cofinite
    have h1 := h0.mul_const (r i)⁻¹
    rw [zero_mul] at h1
    show Filter.Tendsto (fun I => ‖MvPowerSeries.coeff I G‖ * I.prod (r · ^ ·)) Filter.cofinite
      (nhds 0)
    refine h1.congr fun I => ?_
    rw [hG, radPow_add, radPow_single, ← mul_assoc, mul_inv_cancel_right₀ hri.ne']
  have hfe : f = polyradiusTateAlgebra₂.X i * polyradiusTateAlgebra₂.mk G hGr := by
    apply polyradiusTateAlgebra₂.ext
    refine MvPowerSeries.ext fun m => ?_
    rw [polyradiusTateAlgebra₂.val_mul, polyradiusTateAlgebra₂.val_X, polyradiusTateAlgebra₂.val_mk, mvPowerSeries_coeff_X_mul]
    split_ifs with hm
    · rw [hG, tsub_add_cancel_of_le hm]
    · apply hf
      rw [Finsupp.single_le_iff] at hm
      omega
  refine ⟨polyradiusTateAlgebra₂.mk G hGr, hfe, ?_⟩
  rw [hfe, polyradiusTateAlgebra_norm_X_mul, mul_div_cancel_left₀ _ hri.ne']

theorem polyradiusTateAlgebra₂.X_mul_eq_zero (i : σ) (g : polyradiusTateAlgebra₂ K σ r) (h : polyradiusTateAlgebra₂.X i * g = 0) : g = 0 := by
  have hri : 0 < r i := posPolyradius.pos i
  have h1 := polyradiusTateAlgebra_norm_X_mul i g
  rw [h, norm_zero] at h1
  exact norm_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hri.ne')

theorem polyradiusTateAlgebra₂.norm_X_mul (i : σ) (g : polyradiusTateAlgebra₂ K σ r) :
    ‖polyradiusTateAlgebra₂.X i * g‖ = r i * ‖g‖ := by
  exact polyradiusTateAlgebra_norm_X_mul i g

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U
