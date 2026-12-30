import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ConvergentSeries

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology
noncomputable section

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem phi_res (t : T1 K) : IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (t : MvPowerSeries (Fin 1) K) := t.2

theorem finsupp_prod_one_pow_fin_one₂ (I : Fin 1 →₀ ℕ) : I.prod ((fun _ : Fin 1 => (1 : ℝ)) · ^ ·) = 1 := by
  simp [Finsupp.prod]

theorem phi_coeff_le (t : T1 K) (I : Fin 1 →₀ ℕ) : ‖coeff I (t : MvPowerSeries (Fin 1) K)‖ ≤ nT t := by
  have h := norm_coeff_mul_le_polyradiusGaussNorm (phi_res t) I
  rwa [finsupp_prod_one_pow_fin_one₂, mul_one] at h

theorem tateGaussNorm_le_of_norm_coeff_le {t : T1 K} {b : ℝ} (hb : 0 ≤ b) (h : ∀ I, ‖coeff I (t : MvPowerSeries (Fin 1) K)‖ ≤ b) :
    nT t ≤ b :=
  polyradiusGaussNorm_le_of_forall_le hb fun I => by rw [finsupp_prod_one_pow_fin_one₂, mul_one]; exact h I

theorem tateGaussNorm_nonneg (t : T1 K) : 0 ≤ nT t := polyradiusGaussNorm_nonneg _ _

theorem phi_tend (t : T1 K) :
    Tendsto (fun I => ‖coeff I (t : MvPowerSeries (Fin 1) K)‖) cofinite (𝓝 0) := by
  refine (phi_res t).congr fun I => ?_
  rw [finsupp_prod_one_pow_fin_one₂, mul_one]

theorem tateGaussNorm_const (a : K) : nT (cT K a) = ‖a‖ := polyradiusGaussNorm_C _ a

theorem phi_single (I : Fin 1 →₀ ℕ) : Finsupp.single 0 (I 0) = I := by
  refine Finsupp.ext fun j => ?_
  rw [Fin.fin_one_eq_zero j]
  simp

def phi_Y (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] : T1 K :=
  ⟨X 0, by rw [X_def]; exact isRestricted_monomial _ _ _⟩

theorem phi_Y_coe : ((phi_Y K : T1 K) : MvPowerSeries (Fin 1) K) = X 0 := rfl

theorem tateGaussNorm_variable : nT (phi_Y K) = 1 := polyradiusGaussNorm_X (fun _ => one_pos) 0

theorem phi_mono (a : K) (n : ℕ) :
    ((cT K a * phi_Y K ^ n : T1 K) : MvPowerSeries (Fin 1) K) = monomial (Finsupp.single 0 n) a := by
  ext J
  change coeff J (C a * (X 0) ^ n) = _
  rw [coeff_C_mul, coeff_X_pow, coeff_monomial]
  split_ifs <;> simp

def phi_tr (t : T1 K) (s : Finset (Fin 1 →₀ ℕ)) : T1 K :=
  ∑ I ∈ s, cT K (coeff I (t : MvPowerSeries (Fin 1) K)) * phi_Y K ^ (I 0)

theorem phi_tr_coeff (t : T1 K) (s : Finset (Fin 1 →₀ ℕ)) (J : Fin 1 →₀ ℕ) :
    coeff J ((phi_tr t s : T1 K) : MvPowerSeries (Fin 1) K) =
      if J ∈ s then coeff J (t : MvPowerSeries (Fin 1) K) else 0 := by
  classical
  unfold phi_tr
  rw [AddSubmonoidClass.coe_finsetSum, map_sum]
  simp only [phi_mono, phi_single, coeff_monomial]
  rw [Finset.sum_ite_eq]

theorem phi_tr_close (t : T1 K) {ε : ℝ} (hε : 0 < ε) : ∃ s0 : Finset (Fin 1 →₀ ℕ),
    ∀ s, s0 ⊆ s → nT (t - phi_tr t s) ≤ ε := by
  have hfin := (phi_tend t).eventually (gt_mem_nhds hε)
  refine ⟨(Filter.eventually_cofinite.1 hfin).toFinset, fun s hs => tateGaussNorm_le_of_norm_coeff_le hε.le fun J => ?_⟩
  rw [AddSubgroupClass.coe_sub, map_sub, phi_tr_coeff]
  split_ifs with hJ
  · rw [sub_self, norm_zero]; exact hε.le
  · rw [sub_zero]
    by_contra h
    exact hJ (hs (by simpa using (not_le.1 h).not_gt))

theorem phi_rep {Ψ : Type} [NormedField Ψ] (φ : T1 K →+* Ψ) (hφ : ∀ t, ‖φ t‖ ≤ nT t) (t : T1 K) :
    HasSum (fun I : Fin 1 →₀ ℕ => φ (cT K (coeff I (t : MvPowerSeries (Fin 1) K))) * φ (phi_Y K) ^ (I 0))
      (φ t) := by
  change Tendsto (fun s : Finset (Fin 1 →₀ ℕ) => _) atTop (𝓝 _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s0, hs0⟩ := phi_tr_close t (half_pos hε)
  refine ⟨s0, fun s hs => ?_⟩
  have e : ∑ I ∈ s, φ (cT K (coeff I (t : MvPowerSeries (Fin 1) K))) * φ (phi_Y K) ^ (I 0) = φ (phi_tr t s) := by
    simp only [phi_tr, map_sum, map_mul, map_pow]
  rw [e, dist_eq_norm, norm_sub_rev, ← map_sub]
  exact ((hφ _).trans (hs0 s hs)).trans_lt (half_lt_self hε)

theorem phi_eq_of {Ψ : Type} [NormedField Ψ] (φ φ' : T1 K →+* Ψ) (h1 : ∀ t, ‖φ t‖ ≤ nT t)
    (h2 : ∀ t, ‖φ' t‖ ≤ nT t) (hc : ∀ a, φ (cT K a) = φ' (cT K a)) (hY : φ (phi_Y K) = φ' (phi_Y K)) :
    φ = φ' := by
  ext t
  have e1 := phi_rep φ h1 t
  have e2 := phi_rep φ' h2 t
  simp only [hc, hY] at e1
  exact e1.unique e2

theorem map_tateConst_eq_of_dense {Ψ : Type} [NormedField Ψ] (φ φ' : T1 K →+* Ψ) (h1 : ∀ t, ‖φ t‖ ≤ nT t)
    (h2 : ∀ t, ‖φ' t‖ ≤ nT t) (D : Set K) (hD : ∀ (a : K) (ε : ℝ), 0 < ε → ∃ d ∈ D, ‖a - d‖ < ε)
    (hDe : ∀ d ∈ D, φ (cT K d) = φ' (cT K d)) (a : K) : φ (cT K a) = φ' (cT K a) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨d, hd, had⟩ := hD a (ε / 2) (half_pos hε)
  have e : φ (cT K a) - φ' (cT K a) = φ (cT K (a - d)) - φ' (cT K (a - d)) := by
    simp only [map_sub, hDe d hd]; ring
  rw [dist_eq_norm, e]
  have b1 := h1 (cT K (a - d))
  have b2 := h2 (cT K (a - d))
  rw [tateGaussNorm_const] at b1 b2
  linarith [norm_sub_le (φ (cT K (a - d))) (φ' (cT K (a - d)))]
end

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {Ψ : Type} [NontriviallyNormedField Ψ] [IsUltrametricDist Ψ] [CompleteSpace Ψ]

def phi_term (e : K →+* Ψ) (η : Ψ) (t : T1 K) (I : Fin 1 →₀ ℕ) : Ψ :=
  e (coeff I (t : MvPowerSeries (Fin 1) K)) * η ^ (I 0)

variable {e : K →+* Ψ} {η : Ψ}

theorem phi_term_le (he : ∀ a, ‖e a‖ = ‖a‖) (hη : ‖η‖ ≤ 1) (t : T1 K) (I : Fin 1 →₀ ℕ) :
    ‖phi_term e η t I‖ ≤ ‖coeff I (t : MvPowerSeries (Fin 1) K)‖ := by
  rw [phi_term, norm_mul, norm_pow, he]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hη)

theorem phi_term_tend (he : ∀ a, ‖e a‖ = ‖a‖) (hη : ‖η‖ ≤ 1) (t : T1 K) :
    Tendsto (phi_term e η t) cofinite (𝓝 0) :=
  squeeze_zero_norm (phi_term_le he hη t) (phi_tend t)

theorem summable_evaluation_term (he : ∀ a, ‖e a‖ = ‖a‖) (hη : ‖η‖ ≤ 1) (t : T1 K) : Summable (phi_term e η t) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (phi_term_tend he hη t)

def phi_ev (e : K →+* Ψ) (η : Ψ) (he : ∀ a, ‖e a‖ = ‖a‖) (hη : ‖η‖ ≤ 1) : T1 K →+* Ψ where
  toFun t := ∑' I, phi_term e η t I
  map_one' := by
    rw [tsum_eq_single 0 fun I hI => by simp [phi_term, coeff_one, hI]]
    simp [phi_term]
  map_zero' := by simp [phi_term]
  map_add' s t := by
    have h := ((summable_evaluation_term he hη s).hasSum.add (summable_evaluation_term he hη t).hasSum).tsum_eq
    rw [← h]
    congr 1
    funext I
    simp [phi_term, add_mul]
  map_mul' s t := by
    have hfg : Summable fun x : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) => phi_term e η s x.1 * phi_term e η t x.2 :=
      NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
        (tendsto_mul_cofinite_nhds_zero (phi_term_tend he hη s) (phi_term_tend he hη t))
    rw [(summable_evaluation_term he hη s).tsum_mul_tsum_eq_tsum_sum_antidiagonal (summable_evaluation_term he hη t) hfg]
    congr 1
    funext K'
    rw [phi_term, Subring.coe_mul, coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [phi_term, phi_term, map_mul, ← hkl, Finsupp.add_apply, pow_add]
    ring

theorem phi_ev_apply (he : ∀ a, ‖e a‖ = ‖a‖) (hη : ‖η‖ ≤ 1) (t : T1 K) :
    phi_ev e η he hη t = ∑' I, phi_term e η t I := rfl

theorem phi_ev_le (he : ∀ a, ‖e a‖ = ‖a‖) (hη : ‖η‖ ≤ 1) (t : T1 K) : ‖phi_ev e η he hη t‖ ≤ nT t :=
  IsUltrametricDist.norm_tsum_le_of_forall_le fun I => (phi_term_le he hη t I).trans (phi_coeff_le t I)

theorem tateEval_const (he : ∀ a, ‖e a‖ = ‖a‖) (hη : ‖η‖ ≤ 1) (a : K) : phi_ev e η he hη (cT K a) = e a := by
  rw [phi_ev_apply, tsum_eq_single 0 fun I hI => by
    change e (coeff I (C a)) * _ = 0
    simp [coeff_C, hI]]
  change e (coeff 0 (C a)) * _ = _
  simp

theorem phi_ev_Y (he : ∀ a, ‖e a‖ = ‖a‖) (hη : ‖η‖ ≤ 1) : phi_ev e η he hη (phi_Y K) = η := by
  rw [phi_ev_apply, tsum_eq_single (Finsupp.single 0 1) fun I hI => by
    change e (coeff I (X 0)) * _ = 0
    simp [coeff_X, hI]]
  change e (coeff (Finsupp.single 0 1) (X 0)) * _ = _
  simp
end

end
end AbsoluteGrothendieck.DifferentialModuleFamily
