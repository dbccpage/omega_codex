import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.PowerSeriesRingMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.TaylorIdentity

namespace AbsoluteGrothendieck.GaussPointSenTheory.J

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultivariableSenOperator.J Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h g : ℕ} {K : Type*} [NontriviallyNormedField K]
  [IsUltrametricDist K] {r : ℝ} {io : ℂ_[p] →+* K} {z : Fin h → ℂ_[p]}
  {φ : MvPowerSeries (Fin h) ℂ_[p] → MvPowerSeries (Fin g) K}

theorem leafTaylorMap_zero (hφ : powerSeriesRingMapHyp r io z φ) : φ 0 = 0 := by
  have e := hφ.map_C 0
  rwa [map_zero, map_zero, map_zero] at e

theorem leafTaylorMap_sub (hφ : powerSeriesRingMapHyp r io z φ) {f f' : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    φ (f - f') = φ f - φ f' := by
  have e := hφ.add (f - f') (sub_mem hf hf') f' hf'
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]

theorem leafTaylorMap_sum (hφ : powerSeriesRingMapHyp r io z φ) {ι : Type*} (s : Finset ι)
    (F : ι → MvPowerSeries (Fin h) ℂ_[p]) (hF : ∀ i ∈ s, F i ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    φ (∑ i ∈ s, F i) = ∑ i ∈ s, φ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact leafTaylorMap_zero hφ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hφ.add _ (hF a (Finset.mem_insert_self a s)) _
        (Subring.sum_mem _ fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

theorem exists_norm_coeff_map_le_gaussNorm_of_degree_le (hφ : powerSeriesRingMapHyp r io z φ) (d : ℕ) :
    ∃ B : (Fin g →₀ ℕ) → ℝ, (∀ J, 0 ≤ B J) ∧ ∀ J, multiIndexTotalDegree J ≤ d →
      ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h r, ‖coeff J (φ f)‖ ≤ B J * polyradiusGaussNorm (fun _ => r) f := by
  classical
  induction d with
  | zero =>
    refine ⟨fun _ => 1, fun _ => zero_le_one, fun J hJ f hf => ?_⟩
    rw [eq_zero_of_multiIndexTotalDegree_eq_zero (Nat.le_zero.1 hJ), one_mul, coeff_zero_eq_constantCoeff_apply]
    exact hφ.const_le f hf
  | succ d ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    set B' : (Fin g →₀ ℕ) → ℝ := fun J => if multiIndexTotalDegree J ≤ d then B J else
      ∑ i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J,
        ‖coeff q.1 (φ (X i) - C (io (z i)))‖ * (B q.2 * r⁻¹) with hB'
    have hr := hφ.r_pos
    refine ⟨B', fun J => ?_, fun J hJ f hf => ?_⟩
    · rw [hB']
      dsimp only
      split_ifs
      · exact hB0 J
      · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun q _ =>
          mul_nonneg (norm_nonneg _) (mul_nonneg (hB0 _) (inv_nonneg.2 hr.le))
    by_cases hJd : multiIndexTotalDegree J ≤ d
    · have e : B' J = B J := by rw [hB']; dsimp only; rw [if_pos hJd]
      rw [e]; exact hB J hJd f hf
    have e : B' J = ∑ i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J,
        ‖coeff q.1 (φ (X i) - C (io (z i)))‖ * (B q.2 * r⁻¹) := by
      rw [hB']; dsimp only; rw [if_neg hJd]
    rw [e]
    have hJ0 : J ≠ 0 := by
      rintro rfl
      exact hJd (by simp [multiIndexTotalDegree])
    obtain ⟨c, G, hG, hfG⟩ := exists_eq_C_add_sum_X_sub_C_mul hr (z := z) (fun i => hφ.z_le i) hf
    have hmem : ∀ i, (X i - C (z i)) * G i ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun i =>
      mul_mem (sub_mem (X_mem_tateAlgebraEqualRadius₃ r i) (C_mem_tateAlgebraEqualRadius₅ r _)) (hG i).1
    have hφf : φ f = C (io c) + ∑ i, (φ (X i) - C (io (z i))) * φ (G i) := by
      conv_lhs => rw [hfG]
      rw [hφ.add _ (C_mem_tateAlgebraEqualRadius₅ r c) _ (Subring.sum_mem _ fun i _ => hmem i), hφ.map_C,
        leafTaylorMap_sum hφ _ _ fun i _ => hmem i]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hφ.mul _ (sub_mem (X_mem_tateAlgebraEqualRadius₃ r i) (C_mem_tateAlgebraEqualRadius₅ r _)) _ (hG i).1,
        leafTaylorMap_sub hφ (X_mem_tateAlgebraEqualRadius₃ r i) (C_mem_tateAlgebraEqualRadius₅ r _), hφ.map_C]
    rw [hφf, map_add, coeff_C, if_neg hJ0, zero_add, map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [coeff_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    rw [norm_mul]
    by_cases hq1 : q.1 = 0
    · have h0 : coeff q.1 (φ (X i) - C (io (z i))) = 0 := by
        rw [hq1, coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_C, hφ.z_eq, sub_self]
      rw [h0, norm_zero, zero_mul, zero_mul, zero_mul]
    · have hdeg : multiIndexTotalDegree q.2 ≤ d := by
        have h1 := multiIndexTotalDegree_add q.1 q.2
        rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hq] at h1
        have h2 : multiIndexTotalDegree q.1 ≠ 0 := fun h => hq1 (eq_zero_of_multiIndexTotalDegree_eq_zero h)
        omega
      have hb := hB q.2 hdeg (G i) (hG i).1
      calc ‖coeff q.1 (φ (X i) - C (io (z i)))‖ * ‖coeff q.2 (φ (G i))‖
          ≤ ‖coeff q.1 (φ (X i) - C (io (z i)))‖ * (B q.2 * polyradiusGaussNorm (fun _ => r) (G i)) :=
            mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ ≤ ‖coeff q.1 (φ (X i) - C (io (z i)))‖ * (B q.2 * (r⁻¹ * polyradiusGaussNorm (fun _ => r) f)) := by
            gcongr
            · exact hB0 _
            · exact (hG i).2
        _ = ‖coeff q.1 (φ (X i) - C (io (z i)))‖ * (B q.2 * r⁻¹) * polyradiusGaussNorm (fun _ => r) f := by
            ring

theorem exists_norm_coeff_map_le_mul_gaussNorm₂ (hφ : powerSeriesRingMapHyp r io z φ) (I : Fin g →₀ ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h r,
      ‖coeff I (φ f)‖ ≤ B * polyradiusGaussNorm (fun _ => r) f := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_coeff_map_le_gaussNorm_of_degree_le hφ (multiIndexTotalDegree I)
  exact ⟨B I, hB0 I, hB I le_rfl⟩

def coeffVanishBelowDegree (F : MvPowerSeries (Fin g) K) (a : ℕ) : Prop :=
  ∀ J : Fin g →₀ ℕ, multiIndexTotalDegree J < a → coeff J F = 0

theorem coeffVanishBelowDegree_mul {F F' : MvPowerSeries (Fin g) K} {a b : ℕ} (hF : coeffVanishBelowDegree F a)
    (hF' : coeffVanishBelowDegree F' b) : coeffVanishBelowDegree (F * F') (a + b) := by
  classical
  intro J hJ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hd := multiIndexTotalDegree_add q.1 q.2
  rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hq] at hd
  by_cases h1 : multiIndexTotalDegree q.1 < a
  · rw [hF q.1 h1, zero_mul]
  · rw [hF' q.2 (by omega), mul_zero]

theorem coeffVanishBelowDegree_one : coeffVanishBelowDegree (1 : MvPowerSeries (Fin g) K) 0 :=
  fun _ hJ => absurd hJ (Nat.not_lt_zero _)

theorem coeffVanishBelowDegree_pow {F : MvPowerSeries (Fin g) K} (hF : coeffVanishBelowDegree F 1) (n : ℕ) :
    coeffVanishBelowDegree (F ^ n) n := by
  induction n with
  | zero => rw [pow_zero]; exact coeffVanishBelowDegree_one
  | succ n ih => rw [pow_succ]; exact coeffVanishBelowDegree_mul ih hF

theorem coeffVanishBelowDegree_prod {F : Fin h → MvPowerSeries (Fin g) K} {a : Fin h → ℕ}
    (hF : ∀ i, coeffVanishBelowDegree (F i) (a i)) (s : Finset (Fin h)) :
    coeffVanishBelowDegree (∏ i ∈ s, F i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact coeffVanishBelowDegree_one
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact coeffVanishBelowDegree_mul (hF b) ih

def centredImageOfX (io : ℂ_[p] →+* K) (z : Fin h → ℂ_[p])
    (φ : MvPowerSeries (Fin h) ℂ_[p] → MvPowerSeries (Fin g) K) (i : Fin h) :
    MvPowerSeries (Fin g) K :=
  φ (X i) - C (io (z i))

def centredImageMonomial (io : ℂ_[p] →+* K) (z : Fin h → ℂ_[p])
    (φ : MvPowerSeries (Fin h) ℂ_[p] → MvPowerSeries (Fin g) K) (I : Fin h →₀ ℕ) :
    MvPowerSeries (Fin g) K :=
  ∏ i, centredImageOfX io z φ i ^ (I i)

theorem centredImageOfX_ord (hφ : powerSeriesRingMapHyp r io z φ) (i : Fin h) : coeffVanishBelowDegree (centredImageOfX io z φ i) 1 := by
  intro J hJ
  have hJ0 : J = 0 := eq_zero_of_multiIndexTotalDegree_eq_zero (by omega)
  subst hJ0
  rw [centredImageOfX, coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_C, hφ.z_eq, sub_self]

theorem centredImageMonomial_van (hφ : powerSeriesRingMapHyp r io z φ) {I : Fin h →₀ ℕ} {J : Fin g →₀ ℕ}
    (hlt : multiIndexTotalDegree J < multiIndexTotalDegree I) : coeff J (centredImageMonomial io z φ I) = 0 := by
  have := coeffVanishBelowDegree_prod (fun i => coeffVanishBelowDegree_pow (centredImageOfX_ord hφ i) (I i)) Finset.univ
  rw [← multiIndexTotalDegree_eq_sum] at this
  exact this J hlt

theorem leafTaylorMap_one (hφ : powerSeriesRingMapHyp r io z φ) : φ 1 = 1 := by
  have e := hφ.map_C 1
  rwa [map_one, map_one, map_one] at e

theorem leafTaylorMap_pow (hφ : powerSeriesRingMapHyp r io z φ) {F : MvPowerSeries (Fin h) ℂ_[p]}
    (hF : F ∈ tateAlgebraEqualRadius ℂ_[p] h r) (n : ℕ) : φ (F ^ n) = φ F ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact leafTaylorMap_one hφ
  | succ n ih => rw [pow_succ, hφ.mul _ (pow_mem hF n) _ hF, ih, pow_succ]

theorem leafTaylorMap_prod (hφ : powerSeriesRingMapHyp r io z φ) (s : Finset (Fin h))
    (F : Fin h → MvPowerSeries (Fin h) ℂ_[p]) (hF : ∀ i, F i ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    φ (∏ i ∈ s, F i) = ∏ i ∈ s, φ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact leafTaylorMap_one hφ
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb,
      hφ.mul _ (hF b) _ (prod_mem fun i _ => hF i), ih]

def taylorIdentity (io : ℂ_[p] →+* K) (z : Fin h → ℂ_[p])
    (φ : MvPowerSeries (Fin h) ℂ_[p] → MvPowerSeries (Fin g) K)
    (f : MvPowerSeries (Fin h) ℂ_[p]) : Prop :=
  ∀ J : Fin g →₀ ℕ, coeff J (φ f) = ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree J),
    io (taylorCoeffAt z f I) * coeff J (centredImageMonomial io z φ I)

theorem taylorIdentity_monomial (hφ : powerSeriesRingMapHyp r io z φ) (M : Fin h →₀ ℕ) (a : ℂ_[p]) :
    taylorIdentity io z φ (monomial M a) := by
  classical
  intro J
  set G : (Fin h →₀ ℕ) → K := fun I =>
    io (a * ∏ i, (((M i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (M i - I i)) *
      coeff J (centredImageMonomial io z φ I) with hG
  have hX : ∀ i, φ (X i) = centredImageOfX io z φ i + C (io (z i)) := fun i => by
    rw [centredImageOfX, sub_add_cancel]
  have hL : φ (monomial M a) = C (io a) * ∏ i, (centredImageOfX io z φ i + C (io (z i))) ^ (M i) := by
    rw [monomial_eq_C_mul_prod_X_pow₃, hφ.mul _ (C_mem_tateAlgebraEqualRadius₅ r a) _
      (prod_mem fun i _ => pow_mem (X_mem_tateAlgebraEqualRadius₃ r i) _), hφ.map_C,
      leafTaylorMap_prod hφ _ _ fun i => pow_mem (X_mem_tateAlgebraEqualRadius₃ r i) _]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [leafTaylorMap_pow hφ (X_mem_tateAlgebraEqualRadius₃ r i), hX]
  have hexp : ∏ i, (centredImageOfX io z φ i + C (io (z i))) ^ (M i) =
      ∑ x ∈ Fintype.piFinset fun i => Finset.range (M i + 1),
        C (io (∏ i, (((M i).choose (x i) : ℕ) : ℂ_[p]) * z i ^ (M i - x i))) *
          ∏ i, centredImageOfX io z φ i ^ (x i) := by
    simp_rw [add_pow]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]
    ring
  set A : Finset (Fin h →₀ ℕ) := (Fintype.piFinset fun i => Finset.range (M i + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding with hA
  have hLsum : coeff J (φ (monomial M a)) = ∑ I ∈ A, G I := by
    rw [hL, hexp, Finset.mul_sum, map_sum, hA, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, ← map_mul, coeff_C_mul, hG]
    dsimp only
    rw [map_mul io]
    rfl
  have hRsum : ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree J),
      io (taylorCoeffAt z (monomial M a) I) * coeff J (centredImageMonomial io z φ I) =
        ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree J), G I := by
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [taylorCoeffAt_monomial, hG]
  have hmemA : ∀ I, I ∈ A ↔ ∀ i, I i ≤ M i := by
    intro I
    rw [hA, Finset.mem_map_equiv, Fintype.mem_piFinset]
    simp only [Finset.mem_range, Equiv.symm_symm, Finsupp.equivFunOnFinite_apply]
    exact forall_congr' fun i => Nat.lt_succ_iff
  have h1 : ∑ I ∈ A ∩ multiIndicesDegreeLe h (multiIndexTotalDegree J), G I = ∑ I ∈ A, G I := by
    refine Finset.sum_subset Finset.inter_subset_left fun I hIA hI => ?_
    have hI' : ¬ multiIndexTotalDegree I ≤ multiIndexTotalDegree J := fun hh =>
      hI (Finset.mem_inter.2 ⟨hIA, mem_multiIndicesDegreeLe_iff.2 hh⟩)
    rw [hG]
    dsimp only
    rw [centredImageMonomial_van hφ (by omega), mul_zero]
  have h2 : ∑ I ∈ A ∩ multiIndicesDegreeLe h (multiIndexTotalDegree J), G I = ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree J), G I := by
    refine Finset.sum_subset Finset.inter_subset_right fun I hIB hI => ?_
    have hI' : ¬ ∀ i, I i ≤ M i := fun hh =>
      hI (Finset.mem_inter.2 ⟨(hmemA I).2 hh, hIB⟩)
    push Not at hI'
    obtain ⟨i, hi⟩ := hI'
    have h0 : ∏ i, (((M i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (M i - I i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi]; simp)
    rw [hG]
    dsimp only
    rw [h0, mul_zero, map_zero, zero_mul]
  rw [hLsum, hRsum, ← h1, h2]

theorem taylorIdentity_add (hφ : powerSeriesRingMapHyp r io z φ) {f f' : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] h r) (H : taylorIdentity io z φ f)
    (H' : taylorIdentity io z φ f') : taylorIdentity io z φ (f + f') := by
  intro J
  rw [hφ.add f hf f' hf', map_add, H J, H' J, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [taylorCoeffAt_add hφ.r_pos hφ.z_le hf hf', map_add, add_mul]

theorem taylorIdentity_zero (hφ : powerSeriesRingMapHyp r io z φ) : taylorIdentity io z φ 0 := by
  intro J
  rw [leafTaylorMap_zero hφ, map_zero]
  symm
  refine Finset.sum_eq_zero fun I _ => ?_
  have h0 : taylorCoeffAt z (0 : MvPowerSeries (Fin h) ℂ_[p]) I = 0 := by
    unfold taylorCoeffAt; simp
  rw [h0, map_zero, zero_mul]

theorem taylorIdentity_poly (hφ : powerSeriesRingMapHyp r io z φ) (F : Finset (Fin h →₀ ℕ))
    (f : MvPowerSeries (Fin h) ℂ_[p]) :
    taylorIdentity io z φ (∑ I ∈ F, monomial I (coeff I f)) ∧
      (∑ I ∈ F, monomial I (coeff I f) : MvPowerSeries (Fin h) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨taylorIdentity_zero hφ, zero_mem _⟩
  | insert b F hb ih =>
    rw [Finset.sum_insert hb]
    exact ⟨taylorIdentity_add hφ (monomial_mem_tateAlgebraEqualRadius₂ r b _) ih.2 (taylorIdentity_monomial hφ b _) ih.1,
      add_mem (monomial_mem_tateAlgebraEqualRadius₂ r b _) ih.2⟩

theorem coeff_map_eq_sum_taylorCoeffAt {r : ℝ} {io : ℂ_[p] →+* K} {z : Fin h → ℂ_[p]}
    {φ : MvPowerSeries (Fin h) ℂ_[p] → MvPowerSeries (Fin g) K} (hφ : powerSeriesRingMapHyp r io z φ)
    {f : MvPowerSeries (Fin h) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (J : Fin g →₀ ℕ) :
    coeff J (φ f) = ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree J),
      io (taylorCoeffAt z f I) * coeff J (∏ i, (φ (X i) - C (io (z i))) ^ (I i)) := by
  classical
  have hr := hφ.r_pos
  obtain ⟨CK, hCK0, hCK⟩ := exists_norm_coeff_map_le_mul_gaussNorm₂ hφ J
  set M : ℝ := CK + ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree J),
    ‖coeff J (centredImageMonomial io z φ I)‖ / r ^ multiIndexTotalDegree I with hM
  have hM0 : 0 ≤ M := add_nonneg hCK0 (Finset.sum_nonneg fun I _ =>
    div_nonneg (norm_nonneg _) (pow_pos hr _).le)
  set D : MvPowerSeries (Fin h) ℂ_[p] → K := fun q => coeff J (φ q) -
    ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree J), io (taylorCoeffAt z q I) * coeff J (centredImageMonomial io z φ I) with hD
  have hDle : ∀ q ∈ tateAlgebraEqualRadius ℂ_[p] h r, ‖D q‖ ≤ M * polyradiusGaussNorm (fun _ => r) q := by
    intro q hq
    refine (norm_sub_le _ _).trans ?_
    rw [hM, add_mul]
    refine add_le_add (hCK q hq) ?_
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
    rw [norm_mul, hφ.io_norm]
    calc ‖taylorCoeffAt z q I‖ * ‖coeff J (centredImageMonomial io z φ I)‖
        ≤ polyradiusGaussNorm (fun _ => r) q / r ^ multiIndexTotalDegree I * ‖coeff J (centredImageMonomial io z φ I)‖ :=
          mul_le_mul_of_nonneg_right (norm_taylorCoeffAt_le hr hφ.z_le hq I) (norm_nonneg _)
      _ = ‖coeff J (centredImageMonomial io z φ I)‖ / r ^ multiIndexTotalDegree I * polyradiusGaussNorm (fun _ => r) q := by ring
  have hDsub : ∀ q ∈ tateAlgebraEqualRadius ℂ_[p] h r, ∀ q' ∈ tateAlgebraEqualRadius ℂ_[p] h r,
      D (q - q') = D q - D q' := by
    intro q hq q' hq'
    simp only [hD]
    rw [leafTaylorMap_sub hφ hq hq', map_sub]
    have : ∀ I, io (taylorCoeffAt z (q - q') I) = io (taylorCoeffAt z q I) - io (taylorCoeffAt z q' I) := fun I => by
      rw [taylorCoeffAt_sub hr hφ.z_le hq hq' I, map_sub]
    simp only [this, sub_mul, Finset.sum_sub_distrib]
    ring
  have hD0 : D f = 0 := by
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨F, hF⟩ := exists_gaussNorm_sub_sum_monomial_le hf (show 0 < δ / (M + 1) by positivity)
    obtain ⟨hPI, hPmem⟩ := taylorIdentity_poly hφ F f
    have hDP : D (∑ I ∈ F, monomial I (coeff I f)) = 0 := by
      simp only [hD]
      rw [sub_eq_zero]
      exact hPI J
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
  exact sub_eq_zero.1 hD0

end

end AbsoluteGrothendieck.GaussPointSenTheory.J
