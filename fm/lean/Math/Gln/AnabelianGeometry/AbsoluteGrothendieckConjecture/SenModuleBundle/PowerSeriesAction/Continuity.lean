import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Hypotheses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.QuotientCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionExponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.LatticeLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.SenModuleBundle.PowerSeriesAction

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem padicComplex_norm_sub_le_max₃ (x y : Cp) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := IsUltrametricDist.norm_add_le_max x (-y)
  rwa [norm_neg, ← sub_eq_add_neg] at h

variable (S : W4Base p Cp G)

theorem gauss_exp_sub_one {t : padicRationalSpace p S.h} (ht : t ∈ S.T) :
    S.gauss (S.expLin (S.lin t) - 1) ≤ AbsoluteGrothendieck.PadicPeriodAnalysis.R.normRadiusRatio S t := by
  have hq0 := AbsoluteGrothendieck.PadicPeriodAnalysis.R.normRadiusRatio_nonneg S t
  refine Real.iSup_le (fun I => ?_) hq0
  rcases eq_or_ne I 0 with rfl | hI
  · have : coeff 0 (S.expLin (S.lin t) - 1) = 0 := by
      rw [map_sub, AbsoluteGrothendieck.PadicPeriodAnalysis.R.coeff_expLin, coeff_one, if_pos rfl]; simp
    show ‖coeff 0 (S.expLin (S.lin t) - 1)‖ * _ ≤ _
    rw [this, norm_zero, zero_mul]; exact hq0
  · have h1 : coeff I (S.expLin (S.lin t) - 1) = coeff I (S.expLin (S.lin t)) := by
      rw [map_sub, coeff_one, if_neg hI, sub_zero]
    rw [h1]
    refine (AbsoluteGrothendieck.PadicPeriodAnalysis.R.expLin_weight S t I).trans ?_
    have hq1 := (AbsoluteGrothendieck.PadicPeriodAnalysis.R.normRadiusRatio_lt S ht).le
    have hs : 1 ≤ ∑ i, I i := by
      obtain ⟨i, hi⟩ : ∃ i, I i ≠ 0 := by
        by_contra h; push Not at h; exact hI (Finsupp.ext h)
      exact (Nat.one_le_iff_ne_zero.2 hi).trans
        (Finset.single_le_sum (fun j _ => Nat.zero_le (I j)) (Finset.mem_univ i))
    calc _ ≤ AbsoluteGrothendieck.PadicPeriodAnalysis.R.normRadiusRatio S t ^ 1 := pow_le_pow_of_le_one hq0 hq1 hs
      _ = _ := pow_one _

theorem eventually_gauss_semilinearAct_sub_le {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝 (1 : G), S.gauss (S.semilinearActPowerSeries σ f - f) ≤ ε := by
  have hr : MvPowerSeries.IsRestricted S.rad f := (Subring.mem_inf.1 hf).1
  have hfin : {I | ¬ ‖coeff I f‖ * I.prod (S.rad · ^ ·) < ε}.Finite :=
    Filter.eventually_cofinite.mp (hr.eventually (gt_mem_nhds hε))
  have hev : ∀ I ∈ {I | ¬ ‖coeff I f‖ * I.prod (S.rad · ^ ·) < ε}, ∀ᶠ σ in 𝓝 (1 : G),
      ‖coeff I (S.semilinearActPowerSeries σ f - f)‖ * I.prod (S.rad · ^ ·) ≤ ε := by
    intro I _
    have hc : Continuous fun σ : G => S.ι (S.chi σ : ℤ_[p]) ^ (I 0) * σ • coeff I f :=
      ((S.ι_cont.comp S.chi_cont).pow _).mul (S.orbit_cont _)
    have h1 : Tendsto (fun σ : G => S.ι (S.chi σ : ℤ_[p]) ^ (I 0) * σ • coeff I f) (𝓝 1)
        (𝓝 (coeff I f)) := by
      have := hc.tendsto 1
      simpa using this
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).mul_const (I.prod (S.rad · ^ ·))
    rw [zero_mul] at h2
    filter_upwards [h2.eventually (Iic_mem_nhds hε)] with σ hσ
    rw [map_sub, coeff_semilinearActPowerSeries₂]; exact hσ
  filter_upwards [(Filter.eventually_all_finite hfin).2 hev] with σ hσ
  refine Real.iSup_le (fun I => ?_) hε.le
  by_cases hI : ‖coeff I f‖ * I.prod (S.rad · ^ ·) < ε
  · have hw0 : 0 ≤ I.prod (S.rad · ^ ·) :=
      (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂ (aedeca_rad_pos S) I).le
    show ‖coeff I (S.semilinearActPowerSeries σ f - f)‖ * I.prod (S.rad · ^ ·) ≤ ε
    rw [map_sub]
    calc ‖coeff I (S.semilinearActPowerSeries σ f) - coeff I f‖ * I.prod (S.rad · ^ ·)
        ≤ max ‖coeff I (S.semilinearActPowerSeries σ f)‖ ‖coeff I f‖ * I.prod (S.rad · ^ ·) :=
          mul_le_mul_of_nonneg_right (padicComplex_norm_sub_le_max₃ _ _) hw0
      _ = ‖coeff I f‖ * I.prod (S.rad · ^ ·) := by rw [norm_coeff_semilinearActPowerSeries, max_self]
      _ ≤ ε := hI.le
  · exact hσ I hI

theorem series_mono_sub (a : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono a (f - g) = S.mono a f - S.mono a g := by
  rw [eq_sub_iff_add_eq, ← AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.mono_add₂, sub_add_cancel]

theorem snorm_finsum_le {N : ℕ} (a : Fin N → padicRationalSpace p S.h) (h : Fin N → S.PS)
    (hh : ∀ i, h i ∈ S.PolydiscTateAlgebra ⊤) {M : ℝ} (hM : 0 ≤ M) (hhM : ∀ i, S.gauss (h i) ≤ M) :
    S.snorm (∑ i, S.mono (a i) (h i)) ≤ M := by
  classical
  have key : ∀ b, (∑ i, AddMonoidAlgebra.single (a i) (h i)).coeff b ∈ S.PolydiscTateAlgebra ⊤ ∧
      S.gauss ((∑ i, AddMonoidAlgebra.single (a i) (h i)).coeff b) ≤ M := by
    intro b
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine sum_mem_restricted_and_gauss_le S _ _ hM fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact ⟨hh i, hhM i⟩
    · exact ⟨zero_mem _, (gauss_zero₂ S).le.trans hM⟩
  refine (tate_snorm_le_qnorm S _).trans ((qnorm_le_rep S
    (y := ∑ i, AddMonoidAlgebra.single (a i) (h i))
    ⟨fun b => (key b).1, by rw [map_sum]; rfl⟩).trans (repNorm_le_of_forall_gauss_le S hM fun b => (key b).2))

theorem lat_near (a : padicRationalSpace p S.h) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ σ in 𝓝 (1 : G), S.act σ a - a ∈ S.T ∧ AbsoluteGrothendieck.PadicPeriodAnalysis.R.normRadiusRatio S (S.act σ a - a) ≤ δ := by
  have hc : Continuous fun σ : G => S.act σ a - a := (S.act_cont a).sub continuous_const
  have h0 : Tendsto (fun σ : G => S.act σ a - a) (𝓝 1) (𝓝 0) := by
    have := hc.tendsto 1
    simpa using this
  have hq : Tendsto (fun σ : G => AbsoluteGrothendieck.PadicPeriodAnalysis.R.normRadiusRatio S (S.act σ a - a)) (𝓝 1) (𝓝 0) := by
    have h1 := ((AbsoluteGrothendieck.PadicPeriodAnalysis.R.gnorm_cont S).tendsto 0).comp h0
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.R.gnorm_zero] at h1
    have h2 := h1.div_const (expConvergenceRadius p)
    rw [zero_div] at h2
    exact h2
  have hT0 : (0 : padicRationalSpace p S.h) ∈ S.T := by
    show S.gnorm 0 < expConvergenceRadius p
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.R.gnorm_zero]; exact AbsoluteGrothendieck.PadicPeriodAnalysis.R.expConvergenceRadius_pos₂ p
  filter_upwards [h0.eventually ((AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.isOpen_smallExponents S).mem_nhds hT0),
    hq.eventually (Iic_mem_nhds hδ)] with σ h1 h2
  exact ⟨h1, h2⟩

theorem actA_near (L : LeafData S) {n : ℕ} {x : S.Ainf} (hx : x ∈ S.A n ⊤) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ σ in 𝓝 (1 : G), S.snorm (L.actA σ x - x) ≤ ε := by
  obtain ⟨N, a, f, hf, rfl⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.exists_eq_sum_fin_mono S n ⊤ hx
  have hδ : ∀ i, 0 < ε / (S.gauss (f i) + 1) := fun i =>
    div_pos hε (by linarith [gauss_nonneg₂ S (f i)])
  have h1 : ∀ᶠ σ in 𝓝 (1 : G), ∀ i, (S.act σ (a i) - a i ∈ S.T ∧
      AbsoluteGrothendieck.PadicPeriodAnalysis.R.normRadiusRatio S (S.act σ (a i) - a i) ≤ ε / (S.gauss (f i) + 1)) ∧
      S.gauss (S.semilinearActPowerSeries σ (f i) - f i) ≤ ε :=
    Filter.eventually_all.2 fun i =>
      (lat_near S (a i) (hδ i)).and (eventually_gauss_semilinearAct_sub_le S (hf i).2 hε)
  filter_upwards [h1] with σ hσ
  have e : L.actA σ (∑ i, S.mono (a i) (f i)) - ∑ i, S.mono (a i) (f i) =
      ∑ i, S.mono (a i) (S.semilinearActPowerSeries σ (f i) * S.expLin (S.lin (S.act σ (a i) - a i)) - f i) := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L.actA_mono, series_mono_sub, ← mono_add_T S (hσ i).1.1, add_sub_cancel]
  rw [e]
  refine snorm_finsum_le S a _ (fun i => ?_) hε.le (fun i => ?_)
  · exact Subring.sub_mem _ (Subring.mul_mem _ (semilinearActPowerSeries_mem_restricted_top S σ (hf i).2)
      (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.expLin_mem S (hσ i).1.1)) (hf i).2
  · have hE : S.expLin (S.lin (S.act σ (a i) - a i)) ∈ S.PolydiscTateAlgebra ⊤ :=
      AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.expLin_mem S (hσ i).1.1
    have hA := semilinearActPowerSeries_mem_restricted_top S σ (hf i).2
    have e2 : S.semilinearActPowerSeries σ (f i) * S.expLin (S.lin (S.act σ (a i) - a i)) - f i =
        S.semilinearActPowerSeries σ (f i) * (S.expLin (S.lin (S.act σ (a i) - a i)) - 1) +
          (S.semilinearActPowerSeries σ (f i) - f i) := by ring
    rw [e2]
    refine (gauss_add_le_max S (Subring.mul_mem _ hA (Subring.sub_mem _ hE (Subring.one_mem _)))
      (Subring.sub_mem _ hA (hf i).2)).trans (max_le ?_ (hσ i).2)
    refine (gauss_mul_le₂ S hA (Subring.sub_mem _ hE (Subring.one_mem _))).trans ?_
    rw [gauss_semilinearActPowerSeries]
    have hg0 := gauss_nonneg₂ S (f i)
    have hq := (gauss_exp_sub_one S (hσ i).1.1).trans (hσ i).1.2
    calc S.gauss (f i) * S.gauss (S.expLin (S.lin (S.act σ (a i) - a i)) - 1)
        ≤ (S.gauss (f i) + 1) * (ε / (S.gauss (f i) + 1)) :=
          mul_le_mul (by linarith) hq (gauss_nonneg₂ S _) (by linarith)
      _ = ε := by field_simp

theorem X_mem_tate (r : ℝ) (i : Fin S.g) : (X i : S.PS) ∈ tateAlgebraEqualRadius Cp S.g r := by
  rw [X_def]; exact isRestricted_monomial _ _ _

theorem X_rk (L : LeafData S) (Y : leafFunctionData S L) {n : ℕ} (hn : L.n0 ≤ n) (σ : G)
    (i : Fin S.g) :
    polyradiusGaussNorm (fun _ : Fin S.g => Y.rk n) (Y.act σ (X i) - X i) ≤
      S.snorm (L.actA σ (Y.jt n (X i)) - Y.jt n (X i)) := by
  have hX := X_mem_tate S (Y.rho n) i
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (Y.rho_mem n)
  have hA := (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le Y σ hr0 hr1 hX).1
  have hm1 := Y.levelRestriction_mem₂ n hn _ hA
  have hm2 := Y.levelRestriction_mem₂ n hn _ hX
  have hsub : Y.k n (Y.jt n (Y.act σ (X i)) - Y.jt n (X i)) = Y.act σ (X i) - X i := by
    have h := Y.k_add n hn _ (Subring.sub_mem _ hm1 hm2) _ hm2
    rw [sub_add_cancel, Y.k_levelRestriction n hn _ hA, Y.k_levelRestriction n hn _ hX] at h
    rw [eq_sub_iff_add_eq]; exact h.symm
  rw [Y.jt_act n hn σ _ hX, ← hsub]
  exact Y.k_norm n hn _ (Subring.sub_mem _ hm1 hm2)

theorem polyradiusGaussNorm_le_of_radius_le {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') {f : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r') :
    polyradiusGaussNorm (fun _ : Fin S.g => r) f ≤ polyradiusGaussNorm (fun _ : Fin S.g => r') f := by
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ f) fun t => ?_
  refine le_trans ?_ (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm hf t)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simp only [Finsupp.prod]
  exact Finset.prod_le_prod₀ (fun j _ => pow_nonneg hr _) (fun j _ => pow_le_pow_left₀ hr hrr _)

theorem eventually_gaussNorm_act_X_sub_le (L : LeafData S) (Y : leafFunctionData S L) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (i : Fin S.g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝 (1 : G), polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.act σ (X i) - X i) ≤ ε := by
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr
  obtain ⟨n, hn0, hnr⟩ := ((eventually_ge_atTop L.n0).and
    (Y.rk_tend.eventually (Ioi_mem_nhds hr1))).exists
  have hX := X_mem_tate S (Y.rk n) i
  obtain ⟨hk0, hk1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (Y.rk_mem n)
  have hx : Y.jt n (X i) ∈ S.A n ⊤ := Y.levelRestriction_mem₂ n hn0 _ (X_mem_tate S (Y.rho n) i)
  filter_upwards [actA_near S L hx hε] with σ hσ
  have hA := (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le Y σ hk0 hk1 hX).1
  exact (polyradiusGaussNorm_le_of_radius_le S hr0.le (le_of_lt hnr) (Subring.sub_mem _ hA hX)).trans
    ((X_rk S L Y hn0 σ i).trans hσ)

end

end AbsoluteGrothendieck.SenModuleBundle.PowerSeriesAction
