import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology

noncomputable section

section Flat

variable {F : Type*} [CommRing F] {m : ℕ}

def sumSeriesMulMonomial (r : (Fin m →₀ ℕ) → MvPowerSeries (Fin m) F) : MvPowerSeries (Fin m) F :=
  fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.1 (r x.2)

theorem coeff_sumSeriesMulMonomial (r : (Fin m →₀ ℕ) → MvPowerSeries (Fin m) F) (n : Fin m →₀ ℕ) :
    coeff n (sumSeriesMulMonomial r) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.1 (r x.2) := rfl

theorem sumSeriesMulMonomial_add (r s : (Fin m →₀ ℕ) → MvPowerSeries (Fin m) F) :
    sumSeriesMulMonomial (r + s) = sumSeriesMulMonomial r + sumSeriesMulMonomial s := by
  ext n
  simp [coeff_sumSeriesMulMonomial, Finset.sum_add_distrib]

theorem sumSeriesMulMonomial_mulC (r : (Fin m →₀ ℕ) → MvPowerSeries (Fin m) F) (gg : MvPowerSeries (Fin m) F) :
    sumSeriesMulMonomial (fun k => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, r p.1 * C (coeff p.2 gg)) =
      sumSeriesMulMonomial r * gg := by
  ext n
  classical
  simp only [coeff_sumSeriesMulMonomial, map_sum, coeff_mul_C]
  simp only [coeff_mul, coeff_sumSeriesMulMonomial, Finset.sum_mul, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨i, _k⟩, ⟨p, q⟩⟩ ↦ ⟨(i + p, q), (i, p)⟩)
    (fun ⟨⟨_m, q⟩, ⟨i, p⟩⟩ ↦ ⟨(i, p + q), (p, q)⟩) <;> aesop (add simp [add_assoc, mul_assoc])

theorem sumSeriesMulMonomial_convolution_C_mul (s : (Fin m →₀ ℕ) → MvPowerSeries (Fin m) F) (ff : MvPowerSeries (Fin m) F) :
    sumSeriesMulMonomial (fun k => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, C (coeff p.1 ff) * s p.2) =
      ff * sumSeriesMulMonomial s := by
  have h : (fun k => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, C (coeff p.1 ff) * s p.2) =
      (fun k => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, s p.1 * C (coeff p.2 ff)) := by
    funext k
    refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_)
      (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p) (fun p _ => mul_comm _ _)
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      rw [Prod.fst_swap, Prod.snd_swap, add_comm]; exact hp
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      rw [Prod.fst_swap, Prod.snd_swap, add_comm]; exact hp
  rw [h, sumSeriesMulMonomial_mulC, mul_comm]

def coeffwiseAdditiveMapSum (d : F →+ MvPowerSeries (Fin m) F) (f : MvPowerSeries (Fin m) F) : MvPowerSeries (Fin m) F :=
  sumSeriesMulMonomial (fun k => d (coeff k f))

theorem coeffwiseAdditiveMapSum_add (d : F →+ MvPowerSeries (Fin m) F) (f g : MvPowerSeries (Fin m) F) :
    coeffwiseAdditiveMapSum d (f + g) = coeffwiseAdditiveMapSum d f + coeffwiseAdditiveMapSum d g := by
  unfold coeffwiseAdditiveMapSum
  rw [← sumSeriesMulMonomial_add]
  congr 1
  funext k
  simp [map_add]

theorem coeffwiseAdditiveMapSum_zero (d : F →+ MvPowerSeries (Fin m) F) : coeffwiseAdditiveMapSum d 0 = 0 := by
  ext n
  simp [coeffwiseAdditiveMapSum, coeff_sumSeriesMulMonomial]

theorem coeffwiseAdditiveMapSum_mul (d : F →+ MvPowerSeries (Fin m) F) (hd : ∀ a b, d (a * b) = d a * C b + C a * d b)
    (f g : MvPowerSeries (Fin m) F) :
    coeffwiseAdditiveMapSum d (f * g) = coeffwiseAdditiveMapSum d f * g + f * coeffwiseAdditiveMapSum d g := by
  unfold coeffwiseAdditiveMapSum
  rw [← sumSeriesMulMonomial_mulC, ← sumSeriesMulMonomial_convolution_C_mul, ← sumSeriesMulMonomial_add]
  congr 1
  funext k
  simp [coeff_mul, map_sum, hd, Finset.sum_add_distrib]

theorem coeffwiseAdditiveMapSum_C (d : F →+ MvPowerSeries (Fin m) F) (a : F) : coeffwiseAdditiveMapSum d (C a) = d a := by
  classical
  ext n
  rw [coeffwiseAdditiveMapSum, coeff_sumSeriesMulMonomial, Finset.sum_eq_single (n, 0)]
  · simp [coeff_C]
  · rintro ⟨i, k⟩ hx hne
    have hk : k ≠ 0 := by
      rintro rfl
      apply hne
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      simp only [add_zero] at this
      rw [this]
    simp [coeff_C, hk]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) h

end Flat

section Tate

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] {m : ℕ}

theorem finsupp_prod_unitRadius_pow (t : Fin m →₀ ℕ) : t.prod ((fun _ : Fin m => (1 : ℝ)) · ^ ·) = 1 := by
  simp [Finsupp.prod]

theorem norm_coeff_le_unitRadius_gaussNorm {h : MvPowerSeries (Fin m) F} (hh : IsRestricted (fun _ => (1 : ℝ)) h)
    (t : Fin m →₀ ℕ) : ‖coeff t h‖ ≤ polyradiusGaussNorm (fun _ => (1 : ℝ)) h := by
  have := norm_coeff_mul_le_polyradiusGaussNorm hh t
  rwa [finsupp_prod_unitRadius_pow, mul_one] at this

theorem tendsto_norm_coeff_of_isRestricted_unitRadius {h : MvPowerSeries (Fin m) F} (hh : IsRestricted (fun _ => (1 : ℝ)) h) :
    Tendsto (fun t => ‖coeff t h‖) cofinite (𝓝 0) := by
  have : Tendsto (fun t => ‖coeff t h‖ * t.prod ((fun _ : Fin m => (1 : ℝ)) · ^ ·)) cofinite (𝓝 0) := hh
  simpa only [finsupp_prod_unitRadius_pow, mul_one] using this

theorem coeffwiseAdditiveMapSum_tate (d : F →+ MvPowerSeries (Fin m) F) {ε0 : ℝ} (hε0 : 0 ≤ ε0)
    (hdR : ∀ a, IsRestricted (fun _ => (1 : ℝ)) (d a))
    (hdg : ∀ a, polyradiusGaussNorm (fun _ => (1 : ℝ)) (d a) ≤ ε0 * ‖a‖)
    {f : MvPowerSeries (Fin m) F} (hf : IsRestricted (fun _ => (1 : ℝ)) f) :
    IsRestricted (fun _ => (1 : ℝ)) (coeffwiseAdditiveMapSum d f) ∧
      polyradiusGaussNorm (fun _ => (1 : ℝ)) (coeffwiseAdditiveMapSum d f) ≤ ε0 * polyradiusGaussNorm (fun _ => (1 : ℝ)) f := by
  classical
  have hterm : ∀ i k, ‖coeff i (d (coeff k f))‖ ≤ ε0 * ‖coeff k f‖ := fun i k =>
    (norm_coeff_le_unitRadius_gaussNorm (hdR _) i).trans (hdg _)
  have hsum : ∀ n (B : ℝ), 0 ≤ B →
      (∀ x ∈ Finset.HasAntidiagonal.antidiagonal n, ‖coeff x.1 (d (coeff x.2 f))‖ ≤ B) →
      ‖coeff n (coeffwiseAdditiveMapSum d f)‖ ≤ B := fun n B hB h => by
    rw [coeffwiseAdditiveMapSum, coeff_sumSeriesMulMonomial]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB h
  have M0 := polyradiusGaussNorm_nonneg (fun _ : Fin m => (1 : ℝ)) f
  refine ⟨?_, polyradiusGaussNorm_le_of_forall_le (mul_nonneg hε0 M0) fun n => ?_⟩
  swap
  · rw [finsupp_prod_unitRadius_pow, mul_one]
    exact hsum n _ (mul_nonneg hε0 M0) fun x _ =>
      (hterm _ _).trans (mul_le_mul_of_nonneg_left (norm_coeff_le_unitRadius_gaussNorm hf _) hε0)
  show Tendsto (fun t => ‖coeff t (coeffwiseAdditiveMapSum d f)‖ * t.prod ((fun _ : Fin m => (1 : ℝ)) · ^ ·))
    cofinite (𝓝 0)
  simp only [finsupp_prod_unitRadius_pow, mul_one]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hK : {k | ¬ ε0 * ‖coeff k f‖ ≤ ε / 2}.Finite := by
    have ht : Tendsto (fun t => ε0 * ‖coeff t f‖) cofinite (𝓝 0) := by
      simpa using (tendsto_norm_coeff_of_isRestricted_unitRadius hf).const_mul ε0
    exact Filter.eventually_cofinite.mp (ht.eventually (Iic_mem_nhds hε2))
  have hbad : ∀ k, {i | ¬ ‖coeff i (d (coeff k f))‖ ≤ ε / 2}.Finite := fun k =>
    Filter.eventually_cofinite.mp ((tendsto_norm_coeff_of_isRestricted_unitRadius (hdR (coeff k f))).eventually (Iic_mem_nhds hε2))
  have hE : (⋃ k ∈ {k | ¬ ε0 * ‖coeff k f‖ ≤ ε / 2},
      (fun i => i + k) '' {i | ¬ ‖coeff i (d (coeff k f))‖ ≤ ε / 2}).Finite :=
    hK.biUnion fun k _ => (hbad k).image _
  refine Filter.eventually_cofinite.mpr (hE.subset fun n hn => ?_)
  have hn' : ¬ dist ‖coeff n (coeffwiseAdditiveMapSum d f)‖ 0 < ε := hn
  by_contra hnE
  apply hn'
  have hle : ‖coeff n (coeffwiseAdditiveMapSum d f)‖ ≤ ε / 2 := by
    refine hsum n _ hε2.le fun x hx => ?_
    by_cases hk : ε0 * ‖coeff x.2 f‖ ≤ ε / 2
    · exact (hterm _ _).trans hk
    · by_contra hi
      apply hnE
      refine Set.mem_biUnion hk ⟨x.1, hi, ?_⟩
      simpa using (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

end Tate

def leibnizMapExtendsToTate : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    (d : F →+ MvPowerSeries (Fin 1) F) (ε0 : ℝ), 0 ≤ ε0 →
    (∀ a, d a ∈ tateAlgebraEqualRadius F 1 1) →
    (∀ a, polyradiusGaussNorm (fun _ => (1 : ℝ)) (d a) ≤ ε0 * ‖a‖) →
    (∀ a b, d (a * b) = d a * C b + C a * d b) →
    ∀ u ∈ tateAlgebraEqualRadius F 1 1, polyradiusGaussNorm (fun _ => (1 : ℝ)) u ≤ ε0 →
    ∃ D' : tateAlgebraEqualRadius F 1 1 →+ tateAlgebraEqualRadius F 1 1,
      (∀ a b, D' (a * b) = D' a * b + a * D' b) ∧
      (∀ f, polyradiusGaussNorm (fun _ => (1 : ℝ)) (D' f : MvPowerSeries (Fin 1) F) ≤
        ε0 * polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F)) ∧
      (∀ (a : F) (ha : (C a : MvPowerSeries (Fin 1) F) ∈ tateAlgebraEqualRadius F 1 1),
        (D' ⟨C a, ha⟩ : MvPowerSeries (Fin 1) F) = d a) ∧
      (∀ hX : (X 0 : MvPowerSeries (Fin 1) F) ∈ tateAlgebraEqualRadius F 1 1,
        (D' ⟨X 0, hX⟩ : MvPowerSeries (Fin 1) F) = u)

theorem leibnizMapExtendsToTate_thm : leibnizMapExtendsToTate := by
  intro F _ _ d ε0 hε0 hdR hdg hd u hu hug
  have hT : ∀ f : tateAlgebraEqualRadius F 1 1, IsRestricted (fun _ => (1 : ℝ)) (coeffwiseAdditiveMapSum d (f : MvPowerSeries (Fin 1) F)) ∧
      polyradiusGaussNorm (fun _ => (1 : ℝ)) (coeffwiseAdditiveMapSum d (f : MvPowerSeries (Fin 1) F)) ≤
        ε0 * polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F) :=
    fun f => coeffwiseAdditiveMapSum_tate d hε0 hdR hdg f.2
  have hP : ∀ f : tateAlgebraEqualRadius F 1 1,
      IsRestricted (fun _ => (1 : ℝ)) (pderiv (R := F) 0 (f : MvPowerSeries (Fin 1) F)) ∧
      polyradiusGaussNorm (fun _ => (1 : ℝ)) (pderiv (R := F) 0 (f : MvPowerSeries (Fin 1) F)) ≤
        polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F) := fun f => by
    have h := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateDerivBound_thm (C' := F) (g := 1) (fun _ => 1) (fun _ => one_pos) 0 f f.2
    exact ⟨h.1, by simpa [powerSeriesPartialDeriv] using h.2⟩
  have huR : IsRestricted (fun _ => (1 : ℝ)) u := hu
  have hD : ∀ f : tateAlgebraEqualRadius F 1 1, coeffwiseAdditiveMapSum d (f : MvPowerSeries (Fin 1) F) +
      pderiv (R := F) 0 (f : MvPowerSeries (Fin 1) F) * u ∈ tateAlgebraEqualRadius F 1 1 := fun f =>
    isRestricted.add _ (hT f).1 (isRestricted.mul _ (hP f).1 huR)
  let D' : tateAlgebraEqualRadius F 1 1 →+ tateAlgebraEqualRadius F 1 1 :=
    { toFun := fun f => ⟨_, hD f⟩
      map_zero' := Subtype.ext (by simp [coeffwiseAdditiveMapSum_zero])
      map_add' := fun f g => Subtype.ext (by
        change coeffwiseAdditiveMapSum d ((f : MvPowerSeries (Fin 1) F) + (g : MvPowerSeries (Fin 1) F)) +
            pderiv (R := F) 0 ((f : MvPowerSeries (Fin 1) F) + (g : MvPowerSeries (Fin 1) F)) * u =
          (coeffwiseAdditiveMapSum d f + pderiv (R := F) 0 (f : MvPowerSeries (Fin 1) F) * u) +
            (coeffwiseAdditiveMapSum d g + pderiv (R := F) 0 (g : MvPowerSeries (Fin 1) F) * u)
        rw [coeffwiseAdditiveMapSum_add, map_add]
        ring) }
  have hd1 : d 1 = 0 := by
    have h := hd 1 1
    simp only [mul_one, one_mul, map_one] at h
    linear_combination -h
  refine ⟨D', fun f g => Subtype.ext ?_, fun f => ?_, fun a ha => ?_, fun hX => ?_⟩
  · change coeffwiseAdditiveMapSum d ((f : MvPowerSeries (Fin 1) F) * (g : MvPowerSeries (Fin 1) F)) +
        pderiv (R := F) 0 ((f : MvPowerSeries (Fin 1) F) * (g : MvPowerSeries (Fin 1) F)) * u =
      (coeffwiseAdditiveMapSum d (f : MvPowerSeries (Fin 1) F) + pderiv (R := F) 0 (f : MvPowerSeries (Fin 1) F) * u) *
          (g : MvPowerSeries (Fin 1) F) +
        (f : MvPowerSeries (Fin 1) F) * (coeffwiseAdditiveMapSum d (g : MvPowerSeries (Fin 1) F) +
          pderiv (R := F) 0 (g : MvPowerSeries (Fin 1) F) * u)
    rw [coeffwiseAdditiveMapSum_mul d hd, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  · change polyradiusGaussNorm (fun _ => (1 : ℝ)) (coeffwiseAdditiveMapSum d (f : MvPowerSeries (Fin 1) F) +
      pderiv (R := F) 0 (f : MvPowerSeries (Fin 1) F) * u) ≤ _
    refine (polyradiusGaussNorm_add_le_max (fun _ => one_pos) (hT f).1 (isRestricted.mul _ (hP f).1 huR)).trans
      (max_le (hT f).2 ?_)
    rw [polyradiusGaussNorm_mul (fun _ => one_pos) (hP f).1 huR, mul_comm ε0]
    exact mul_le_mul (hP f).2 hug (polyradiusGaussNorm_nonneg _ _) (polyradiusGaussNorm_nonneg _ _)
  · change coeffwiseAdditiveMapSum d (C a) + pderiv (R := F) 0 (C a : MvPowerSeries (Fin 1) F) * u = d a
    rw [coeffwiseAdditiveMapSum_C, pderiv_C, zero_mul, add_zero]
  · change coeffwiseAdditiveMapSum d (X 0) + pderiv (R := F) 0 (X 0 : MvPowerSeries (Fin 1) F) * u = u
    have hTX : coeffwiseAdditiveMapSum d (X 0 : MvPowerSeries (Fin 1) F) = 0 := by
      classical
      ext n
      rw [coeffwiseAdditiveMapSum, coeff_sumSeriesMulMonomial, map_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [coeff_X]
      split_ifs <;> simp [hd1]
    rw [hTX, pderiv_X_self, one_mul, zero_add]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
