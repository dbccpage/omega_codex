import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.TaylorCoefficients

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} {r : ℝ}
  {φ : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]}

def coeffVanishBelow (F : MvPowerSeries (Fin g) ℂ_[p]) (a : ℕ) : Prop :=
  ∀ K : Fin g →₀ ℕ, multiIndexTotalDegree K < a → coeff K F = 0

theorem coeffVanishBelow_mul {F F' : MvPowerSeries (Fin g) ℂ_[p]} {a b : ℕ} (h : coeffVanishBelow F a)
    (h' : coeffVanishBelow F' b) : coeffVanishBelow (F * F') (a + b) := by
  classical
  intro K hK
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hd := multiIndexTotalDegree_add q.1 q.2
  rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hq] at hd
  by_cases h1 : multiIndexTotalDegree q.1 < a
  · rw [h q.1 h1, zero_mul]
  · rw [h' q.2 (by omega), mul_zero]

theorem coeffVanishBelow_one : coeffVanishBelow (1 : MvPowerSeries (Fin g) ℂ_[p]) 0 :=
  fun _ hK => absurd hK (Nat.not_lt_zero _)

theorem coeffVanishBelow_pow {F : MvPowerSeries (Fin g) ℂ_[p]} (h : coeffVanishBelow F 1) (n : ℕ) :
    coeffVanishBelow (F ^ n) n := by
  induction n with
  | zero => rw [pow_zero]; exact coeffVanishBelow_one
  | succ n ih => rw [pow_succ]; exact coeffVanishBelow_mul ih h

theorem coeffVanishBelow_prod {F : Fin g → MvPowerSeries (Fin g) ℂ_[p]} {a : Fin g → ℕ}
    (h : ∀ i, coeffVanishBelow (F i) (a i)) (s : Finset (Fin g)) :
    coeffVanishBelow (∏ i ∈ s, F i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact coeffVanishBelow_one
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact coeffVanishBelow_mul (h b) ih

def centeredImageVar (φ : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]) (i : Fin g) :
    MvPowerSeries (Fin g) ℂ_[p] :=
  φ (X i) - C (constantCoeff (φ (X i)))

def centeredImageMonomial (φ : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p])
    (I : Fin g →₀ ℕ) : MvPowerSeries (Fin g) ℂ_[p] :=
  ∏ i, centeredImageVar φ i ^ (I i)

theorem centeredImageVar_ord (i : Fin g) : coeffVanishBelow (centeredImageVar φ i) 1 := by
  intro K hK
  have hK0 : K = 0 := eq_zero_of_multiIndexTotalDegree_eq_zero (by omega)
  subst hK0
  rw [centeredImageVar, coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_C, sub_self]

theorem centeredImageMonomial_van {I K : Fin g →₀ ℕ} (h : multiIndexTotalDegree K < multiIndexTotalDegree I) :
    coeff K (centeredImageMonomial φ I) = 0 := by
  have := coeffVanishBelow_prod (fun i => coeffVanishBelow_pow (centeredImageVar_ord (φ := φ) i) (I i)) Finset.univ
  rw [← multiIndexTotalDegree_eq_sum] at this
  exact this K h

theorem prod_X_pow_eq_monomial_sum_single (J : Fin g →₀ ℕ) (s : Finset (Fin g)) :
    (∏ i ∈ s, X i ^ (J i) : MvPowerSeries (Fin g) ℂ_[p]) =
      monomial (∑ i ∈ s, Finsupp.single i (J i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, X_pow_eq, monomial_mul_monomial, one_mul]

theorem monomial_eq_C_mul_prod_X_pow₃ (J : Fin g →₀ ℕ) (a : ℂ_[p]) :
    (monomial J a : MvPowerSeries (Fin g) ℂ_[p]) = C a * ∏ i, X i ^ (J i) := by
  rw [prod_X_pow_eq_monomial_sum_single, Finsupp.univ_sum_single, ← monomial_zero_eq_C_apply, monomial_mul_monomial,
    zero_add, mul_one]

theorem map_one_of_powerSeriesMapHypotheses (hφ : PowerSeriesMapHypotheses r φ) : φ 1 = 1 := by
  have h := hφ.map_C 1
  rwa [map_one] at h

theorem map_pow_of_powerSeriesMapHypotheses (hφ : PowerSeriesMapHypotheses r φ) {F : MvPowerSeries (Fin g) ℂ_[p]}
    (hF : F ∈ tateAlgebraEqualRadius ℂ_[p] g r) (n : ℕ) : φ (F ^ n) = φ F ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact map_one_of_powerSeriesMapHypotheses hφ
  | succ n ih => rw [pow_succ, hφ.mul _ (pow_mem hF n) _ hF, ih, pow_succ]

theorem map_prod_of_powerSeriesMapHypotheses (hφ : PowerSeriesMapHypotheses r φ) (s : Finset (Fin g))
    (F : Fin g → MvPowerSeries (Fin g) ℂ_[p]) (hF : ∀ i, F i ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    φ (∏ i ∈ s, F i) = ∏ i ∈ s, φ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact map_one_of_powerSeriesMapHypotheses hφ
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb,
      hφ.mul _ (hF b) _ (prod_mem fun i _ => hF i), ih]

def taylorCoeffIdentity (φ : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p])
    (f : MvPowerSeries (Fin g) ℂ_[p]) : Prop :=
  ∀ K : Fin g →₀ ℕ, coeff K (φ f) = ∑ I ∈ multiIndicesDegreeLe g (multiIndexTotalDegree K),
    taylorCoeffAt (fun i => constantCoeff (φ (X i))) f I * coeff K (centeredImageMonomial φ I)

theorem taylorCoeffAt_monomial (z : Fin g → ℂ_[p]) (J : Fin g →₀ ℕ) (a : ℂ_[p]) (I : Fin g →₀ ℕ) :
    taylorCoeffAt z (monomial J a) I = a * ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J i - I i) := by
  classical
  unfold taylorCoeffAt
  rw [tsum_eq_single J fun J' hJ' => by rw [coeff_monomial, if_neg hJ', zero_mul],
    coeff_monomial, if_pos rfl]

theorem taylorCoeffIdentity_monomial (hφ : PowerSeriesMapHypotheses r φ) (J : Fin g →₀ ℕ) (a : ℂ_[p]) :
    taylorCoeffIdentity φ (monomial J a) := by
  classical
  intro K
  set z : Fin g → ℂ_[p] := fun i => constantCoeff (φ (X i)) with hz
  set G : (Fin g →₀ ℕ) → ℂ_[p] := fun I =>
    a * (∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J i - I i)) *
      coeff K (centeredImageMonomial φ I) with hG
  have hX : ∀ i, φ (X i) = centeredImageVar φ i + C (z i) := fun i => by
    rw [centeredImageVar, sub_add_cancel]
  have hL : φ (monomial J a) = C a * ∏ i, (centeredImageVar φ i + C (z i)) ^ (J i) := by
    rw [monomial_eq_C_mul_prod_X_pow₃, hφ.mul _ (C_mem_tateAlgebraEqualRadius₅ r a) _
      (prod_mem fun i _ => pow_mem (X_mem_tateAlgebraEqualRadius₃ r i) _), hφ.map_C,
      map_prod_of_powerSeriesMapHypotheses hφ _ _ fun i => pow_mem (X_mem_tateAlgebraEqualRadius₃ r i) _]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow_of_powerSeriesMapHypotheses hφ (X_mem_tateAlgebraEqualRadius₃ r i), hX]
  have hexp : ∏ i, (centeredImageVar φ i + C (z i)) ^ (J i) =
      ∑ x ∈ Fintype.piFinset fun i => Finset.range (J i + 1),
        C (∏ i, (((J i).choose (x i) : ℕ) : ℂ_[p]) * z i ^ (J i - x i)) *
          ∏ i, centeredImageVar φ i ^ (x i) := by
    simp_rw [add_pow]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_natCast]
    ring
  set A : Finset (Fin g →₀ ℕ) := (Fintype.piFinset fun i => Finset.range (J i + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding with hA
  have hLsum : coeff K (φ (monomial J a)) = ∑ I ∈ A, G I := by
    rw [hL, hexp, Finset.mul_sum, map_sum, hA, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, ← map_mul, coeff_C_mul, hG]
    rfl
  have hRsum : ∑ I ∈ multiIndicesDegreeLe g (multiIndexTotalDegree K),
      taylorCoeffAt z (monomial J a) I * coeff K (centeredImageMonomial φ I) =
        ∑ I ∈ multiIndicesDegreeLe g (multiIndexTotalDegree K), G I := by
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [taylorCoeffAt_monomial, hG]
  have hmemA : ∀ I, I ∈ A ↔ ∀ i, I i ≤ J i := by
    intro I
    rw [hA, Finset.mem_map_equiv, Fintype.mem_piFinset]
    simp only [Finset.mem_range, Equiv.symm_symm, Finsupp.equivFunOnFinite_apply]
    exact forall_congr' fun i => Nat.lt_succ_iff
  have h1 : ∑ I ∈ A ∩ multiIndicesDegreeLe g (multiIndexTotalDegree K), G I = ∑ I ∈ A, G I := by
    refine Finset.sum_subset Finset.inter_subset_left fun I hIA hI => ?_
    have hI' : ¬ multiIndexTotalDegree I ≤ multiIndexTotalDegree K := fun h =>
      hI (Finset.mem_inter.2 ⟨hIA, mem_multiIndicesDegreeLe_iff.2 h⟩)
    rw [hG]
    dsimp only
    rw [centeredImageMonomial_van (by omega), mul_zero]
  have h2 : ∑ I ∈ A ∩ multiIndicesDegreeLe g (multiIndexTotalDegree K), G I = ∑ I ∈ multiIndicesDegreeLe g (multiIndexTotalDegree K), G I := by
    refine Finset.sum_subset Finset.inter_subset_right fun I hIB hI => ?_
    have hI' : ¬ ∀ i, I i ≤ J i := fun h =>
      hI (Finset.mem_inter.2 ⟨(hmemA I).2 h, hIB⟩)
    push Not at hI'
    obtain ⟨i, hi⟩ := hI'
    have h0 : ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J i - I i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi]; simp)
    rw [hG]
    dsimp only
    rw [h0, mul_zero, zero_mul]
  rw [hLsum, hRsum, ← h1, h2]

theorem taylorCoeffIdentity_add (hφ : PowerSeriesMapHypotheses r φ) {f f' : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] g r) (h : taylorCoeffIdentity φ f)
    (h' : taylorCoeffIdentity φ f') : taylorCoeffIdentity φ (f + f') := by
  intro K
  rw [hφ.add f hf f' hf', map_add, h K, h' K, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [taylorCoeffAt_add hφ.r_pos hφ.z_le hf hf', add_mul]

theorem taylorCoeffIdentity_zero (hφ : PowerSeriesMapHypotheses r φ) : taylorCoeffIdentity φ 0 := by
  intro K
  rw [map_zero_of_powerSeriesMapHypotheses hφ, map_zero]
  symm
  refine Finset.sum_eq_zero fun I _ => ?_
  have h0 : taylorCoeffAt (fun i => constantCoeff (φ (X i))) 0 I = 0 := by
    unfold taylorCoeffAt; simp
  rw [h0, zero_mul]

theorem monomial_mem_tateAlgebraEqualRadius₂ (r : ℝ) (I : Fin g →₀ ℕ) (a : ℂ_[p]) :
    (monomial I a : MvPowerSeries (Fin g) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
  MvPowerSeries.isRestricted_monomial _ _ _

theorem taylorCoeffIdentity_poly (hφ : PowerSeriesMapHypotheses r φ) (F : Finset (Fin g →₀ ℕ))
    (f : MvPowerSeries (Fin g) ℂ_[p]) :
    taylorCoeffIdentity φ (∑ I ∈ F, monomial I (coeff I f)) ∧
      (∑ I ∈ F, monomial I (coeff I f) : MvPowerSeries (Fin g) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] g r := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨taylorCoeffIdentity_zero hφ, zero_mem _⟩
  | insert b F hb ih =>
    rw [Finset.sum_insert hb]
    exact ⟨taylorCoeffIdentity_add hφ (monomial_mem_tateAlgebraEqualRadius₂ r b _) ih.2 (taylorCoeffIdentity_monomial hφ b _) ih.1,
      add_mem (monomial_mem_tateAlgebraEqualRadius₂ r b _) ih.2⟩

theorem exists_gaussNorm_sub_sum_monomial_le {f : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) {ε : ℝ}
    (hε : 0 < ε) : ∃ F : Finset (Fin g →₀ ℕ),
      polyradiusGaussNorm (fun _ => r) (f - ∑ I ∈ F, monomial I (coeff I f)) ≤ ε := by
  classical
  have hfin : {I | ¬ ‖coeff I f‖ * r ^ multiIndexTotalDegree I < ε}.Finite :=
    Filter.eventually_cofinite.mp ((tendsto_norm_coeff_mul_pow_of_mem_tateAlgebra hf).eventually (gt_mem_nhds hε))
  refine ⟨hfin.toFinset, polyradiusGaussNorm_le_of_norm_coeff_mul_pow_le hε.le fun J => ?_⟩
  rw [map_sub, map_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_ite_eq]
  split_ifs with hJ
  · rw [sub_self, norm_zero, zero_mul]; exact hε.le
  · rw [sub_zero]
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hJ
    exact hJ.le

theorem tateAlg_tay_id (hφ : PowerSeriesMapHypotheses r φ) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (K : Fin g →₀ ℕ) :
    coeff K (φ f) = ∑ I ∈ multiIndicesDegreeLe g (multiIndexTotalDegree K),
      taylorCoeffAt (fun i => constantCoeff (φ (X i))) f I *
        coeff K (∏ i, (φ (X i) - C (constantCoeff (φ (X i)))) ^ (I i)) := by
  classical
  have hr := hφ.r_pos
  obtain ⟨CK, hCK0, hCK⟩ := exists_norm_coeff_map_le_mul_gaussNorm hφ K
  set z : Fin g → ℂ_[p] := fun i => constantCoeff (φ (X i)) with hz
  set M : ℝ := CK + ∑ I ∈ multiIndicesDegreeLe g (multiIndexTotalDegree K),
    ‖coeff K (centeredImageMonomial φ I)‖ / r ^ multiIndexTotalDegree I with hM
  have hM0 : 0 ≤ M := add_nonneg hCK0 (Finset.sum_nonneg fun I _ =>
    div_nonneg (norm_nonneg _) (pow_pos hr _).le)
  set D : MvPowerSeries (Fin g) ℂ_[p] → ℂ_[p] := fun h => coeff K (φ h) -
    ∑ I ∈ multiIndicesDegreeLe g (multiIndexTotalDegree K), taylorCoeffAt z h I * coeff K (centeredImageMonomial φ I) with hD
  have hDle : ∀ h ∈ tateAlgebraEqualRadius ℂ_[p] g r, ‖D h‖ ≤ M * polyradiusGaussNorm (fun _ => r) h := by
    intro h hh
    refine (norm_sub_le _ _).trans ?_
    rw [hM, add_mul]
    refine add_le_add (hCK h hh) ?_
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
    rw [norm_mul]
    calc ‖taylorCoeffAt z h I‖ * ‖coeff K (centeredImageMonomial φ I)‖
        ≤ polyradiusGaussNorm (fun _ => r) h / r ^ multiIndexTotalDegree I * ‖coeff K (centeredImageMonomial φ I)‖ :=
          mul_le_mul_of_nonneg_right (norm_taylorCoeffAt_le hr hφ.z_le hh I) (norm_nonneg _)
      _ = ‖coeff K (centeredImageMonomial φ I)‖ / r ^ multiIndexTotalDegree I * polyradiusGaussNorm (fun _ => r) h := by ring
  have hDsub : ∀ h ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ h' ∈ tateAlgebraEqualRadius ℂ_[p] g r,
      D (h - h') = D h - D h' := by
    intro h hh h' hh'
    simp only [hD]
    rw [map_sub_of_powerSeriesMapHypotheses hφ hh hh', map_sub]
    have : ∀ I, taylorCoeffAt z (h - h') I = taylorCoeffAt z h I - taylorCoeffAt z h' I := fun I =>
      taylorCoeffAt_sub hr hφ.z_le hh hh' I
    simp only [this, sub_mul, Finset.sum_sub_distrib]
    ring
  have hD0 : D f = 0 := by
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨F, hF⟩ := exists_gaussNorm_sub_sum_monomial_le hf (show 0 < δ / (M + 1) by positivity)
    obtain ⟨hPI, hPmem⟩ := taylorCoeffIdentity_poly hφ F f
    have hDP : D (∑ I ∈ F, monomial I (coeff I f)) = 0 := by
      simp only [hD]
      rw [sub_eq_zero]
      exact hPI K
    have e : D f = D (f - ∑ I ∈ F, monomial I (coeff I f)) := by
      rw [hDsub f hf _ hPmem, hDP, sub_zero]
    rw [e, zero_add]
    calc ‖D (f - ∑ I ∈ F, monomial I (coeff I f))‖
        ≤ M * polyradiusGaussNorm (fun _ => r) (f - ∑ I ∈ F, monomial I (coeff I f)) :=
          hDle _ (sub_mem hf hPmem)
      _ ≤ M * (δ / (M + 1)) := mul_le_mul_of_nonneg_left hF hM0
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have := sub_eq_zero.1 hD0
  exact this

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
