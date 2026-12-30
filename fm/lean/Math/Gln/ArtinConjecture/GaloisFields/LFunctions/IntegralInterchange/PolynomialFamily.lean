import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandExpansion.TermDifference
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Swap
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.GroupExpansionBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def Rep (W : TowerWithFamilies B) (i : W.Fam) {Y : Type} [TopologicalSpace Y] (V : Set Y) (F : Y → W.K → ℂ) (ℓ : ℝ) : Prop :=
  ∃ (ι₀ : Type) (_ : Fintype ι₀) (co : ι₀ → Y → ℂ) (φ : ι₀ → W.K → ℂ),
    (∀ j, ContinuousOn (co j) V ∧ φ j ∈ W.LenK i ℓ) ∧ ∀ y g, F y g = ∑ j, co j y * φ j g

theorem rep_one {Y : Type} [TopologicalSpace Y] (V : Set Y) : Rep W i V (fun _ _ => 1) 1 :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ => (1 : W.K → ℂ), fun _ => ⟨continuousOn_const, one_len i⟩,
    fun y g => by simp⟩

theorem x_mem (i : W.Fam) (p : B.P) (hp : pl p ∉ W.S) : W.x i p ∈ W.LenK i (nm p) := by
  refine Submodule.subset_span ⟨Finsupp.single p 1, fun q hq => ?_, ?_, ?_⟩
  · rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hq
    rw [hq]; exact hp
  · simp [len]
  · funext g; simp [mono]

theorem rep_mul {Y : Type} [TopologicalSpace Y] {V : Set Y} {F : Y → W.K → ℂ} {ℓ Λ : ℝ}
    (hmul : ∀ f ∈ W.LenK i ℓ, ∀ f' ∈ W.LenK i Λ, f * f' ∈ W.LenK i (ℓ * Λ))
    (hmono : Monotone (W.LenK i)) (hnm : ∀ p : B.P, (nm p : ℂ) ≠ 0)
    (hF : Rep W i V F ℓ) (a : B.P → ℂ) (ha : (Function.support a).Finite)
    (haS : ∀ p, a p ≠ 0 → pl p ∉ W.S ∧ (nm p : ℝ) ≤ Λ) {u : Y → ℂ} (hu : ContinuousOn u V) :
    Rep W i V (fun y g => F y g * ∑' p, sh a (u y) p * W.x i p g) (ℓ * Λ) := by
  obtain ⟨ι₀, _, co, φ, hj, he⟩ := hF
  refine ⟨ι₀ × ha.toFinset, inferInstance, fun j y => co j.1 y * (a j.2 * (nm (j.2 : B.P) : ℂ) ^ (-u y)),
    fun j => φ j.1 * W.x i j.2, fun j => ⟨?_, ?_⟩, fun y g => ?_⟩
  · exact (hj j.1).1.mul (continuousOn_const.mul (hu.neg.const_cpow (Or.inl (hnm _))))
  · have h2 : a j.2 ≠ 0 := by
      have := j.2.2
      rw [Set.Finite.mem_toFinset] at this
      exact this
    exact hmul _ (hj j.1).2 _ (hmono (haS _ h2).2 (x_mem i _ (haS _ h2).1))
  · dsimp only
    rw [he y g, tsum_eq_sum (s := ha.toFinset) fun p hp => by
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hp
      simp [sh, hp]]
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_coe_sort ha.toFinset]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [sh, Pi.mul_apply]
    ring

theorem placewiseMean_sum_smul {ℓ : ℝ} {Θ : B.P → ℂ}
    (hlin : ∀ f ∈ W.LenK i ℓ, ∀ f' ∈ W.LenK i ℓ, ∀ s : ℂ,
      W.placewiseMean i (s • f + f') Θ = s * W.placewiseMean i f Θ + W.placewiseMean i f' Θ)
    {ι₀ : Type} (s : Finset ι₀) (co : ι₀ → ℂ) (φ : ι₀ → W.K → ℂ) (hφ : ∀ j, φ j ∈ W.LenK i ℓ) :
    W.placewiseMean i (∑ j ∈ s, co j • φ j) Θ = ∑ j ∈ s, co j * W.placewiseMean i (φ j) Θ := by
  induction s using Finset.induction_on with
  | empty =>
    have h := hlin 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _) 1
    simp only [smul_zero, add_zero, one_mul, left_eq_add] at h
    simpa using h
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs,
      hlin _ (hφ j) _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hφ k)), ih]

theorem rep_mem {Y : Type} [TopologicalSpace Y] {V : Set Y} {F : Y → W.K → ℂ} {ℓ : ℝ} (hF : Rep W i V F ℓ) (y : Y) :
    F y ∈ W.LenK i ℓ := by
  obtain ⟨ι₀, _, co, φ, hj, he⟩ := hF
  have : F y = ∑ j, co j y • φ j := funext fun g => by rw [he]; simp [Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hj j).2

theorem continuousOn_meanK (hmean : MeanValueSeriesProperties.Mean) (hB : B.toPlaces.HasBoundedNormMultiplicity) (h3 : W.A3 c) {Y : Type} [TopologicalSpace Y]
    {V : Set Y} {F : Y → W.K → ℂ} {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hF : Rep W i V F ℓ) {Θ : Y → B.P → ℂ} {M : ℝ}
    (hΘ : ∀ p, ContinuousOn (fun y => Θ y p) V) (hb : ∀ y ∈ V, ∀ p, ‖Θ y p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) :
    ContinuousOn (fun y => W.placewiseMean i (F y) (Θ y)) V := by
  obtain ⟨ι₀, _, co, φ, hj, he⟩ := hF
  have hm := (hmean B c W hB h3).2 i ℓ hℓ
  have e : ∀ y ∈ V, W.placewiseMean i (F y) (Θ y) = ∑ j, co j y * W.placewiseMean i (φ j) (Θ y) := by
    intro y hy
    have hFy : F y = ∑ j, co j y • φ j := funext fun g => by rw [he]; simp [Finset.sum_apply]
    rw [hFy]
    exact placewiseMean_sum_smul (fun f hf f' hf' s => (hm f hf).2.2.1 f' hf' s M (Θ y) (hb y hy)) _ _ _ fun j => (hj j).2
  refine ContinuousOn.congr (continuousOn_finsetSum _ fun j _ =>
    (hj j).1.mul ((hm (φ j) (hj j).2).2.2.2.1 Y V Θ M hΘ hb)) e

theorem mean_bd (hpoly : MeanValueSeriesProperties.Poly) (hmono : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (h3 : W.A3 c) (M : ℝ) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ (ℓ Cf : ℝ), 1 ≤ ℓ → 0 ≤ Cf → ∀ f ∈ W.LenK i ℓ, (∀ g, ‖f g‖ ≤ Cf) →
      ∀ Θ : B.P → ℂ, (∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.placewiseMean i f Θ‖ ≤ K₁ * Cf * ℓ := by
  obtain ⟨K, hK⟩ := h3.l32 M
  obtain ⟨hP, -, hsum, -⟩ := hmono B.toPlaces hB
  have hpr := (hpoly B c W hB h3).1
  set S0 := ∑' p : B.P, (nm p : ℝ) ^ (-(2 : ℝ)) with hS0
  refine ⟨|K| * Real.exp (M ^ 2 * S0 / 2), by positivity, fun ℓ Cf hℓ hCf f hf hfb Θ hΘ => ?_⟩
  have hn1 : ∀ p : B.P, (1 : ℝ) ≤ nm p := fun p => by exact_mod_cast (show 1 ≤ nm p by have := (hP p).2.2.2; omega)
  have hθ0 : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  have hΘ1 : ∀ p, ‖Θ p‖ ≤ |M| := fun p => (hΘ p).trans ((mul_le_mul_of_nonneg_right (le_abs_self M)
    (by positivity)).trans (mul_le_of_le_one_right (abs_nonneg M)
      (Real.rpow_le_one_of_one_le_of_nonpos (hn1 p) (by linarith))))
  have hsh : ∀ p, ‖sh Θ ((1 : ℝ) : ℂ) p‖ ^ 2 ≤ M ^ 2 * (nm p : ℝ) ^ (-(2 : ℝ)) := by
    intro p
    have hpos : (0 : ℝ) < nm p := by linarith [hn1 p]
    simp only [sh, norm_mul]
    rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hpos)]
    simp only [neg_re, ofReal_re]
    rw [mul_pow, ← Real.rpow_natCast ((nm p : ℝ) ^ (-(1 : ℝ))) 2, ← Real.rpow_mul hpos.le]
    norm_num
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← sq_abs M]
    exact pow_le_pow_left₀ (norm_nonneg _) (hΘ1 p) 2
  have hs2 : Summable fun p => (nm p : ℝ) ^ (-(2 : ℝ)) := hsum 2 (by norm_num)
  have hS : Summable fun p => ‖sh Θ ((1 : ℝ) : ℂ) p‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun p => sq_nonneg _) hsh (hs2.mul_left _)
  have hnsq : nsq (sh Θ ((1 : ℝ) : ℂ)) ≤ M ^ 2 * S0 := by
    unfold nsq
    rw [hS0, ← tsum_mul_left]
    exact hS.tsum_le_tsum hsh (hs2.mul_left _)
  have hnrm : W.integralLpNorm 2 f ≤ Cf := by
    unfold TowerWithFamilies.integralLpNorm
    have hi : ∫ g, ‖f g‖ ^ (2 : ℝ) ∂W.μK ≤ Cf ^ (2 : ℝ) := by
      refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const (C := Cf ^ (2 : ℝ))
        (Eventually.of_forall fun g => ?_)).trans (by simp))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hfb g) (by norm_num)
    calc (∫ g, ‖f g‖ ^ (2 : ℝ) ∂W.μK) ^ (1 / (2 : ℝ)) ≤ (Cf ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (integral_nonneg fun g => by positivity) hi (by norm_num)
      _ = Cf := by rw [← Real.rpow_mul hCf]; norm_num
  have h := (hK i).2 ℓ hℓ f hf |>.2 Θ hΘ 1 zero_le_one hS
  have hn0 : 0 ≤ W.integralLpNorm 2 f := by unfold TowerWithFamilies.integralLpNorm; exact Real.rpow_nonneg (integral_nonneg fun g => by positivity) _
  refine h.trans ?_
  rw [Real.rpow_one]
  calc K * W.integralLpNorm 2 f * ℓ * Real.exp (nsq (sh Θ ((1 : ℝ) : ℂ)) / 2)
      ≤ |K| * Cf * ℓ * Real.exp (M ^ 2 * S0 / 2) := by
        gcongr
        · exact (le_abs_self K).trans (le_refl _)
      _ = _ := by ring

end ArtinGaloisProofs.A6Swap
