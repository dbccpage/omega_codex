import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.DirichletDensity.PrimeZetaSum
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.DirichletDensity₂
open Filter Topology NumberField IsDedekindDomain NumberField.Set
noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem th_dens_log (hA : Tendsto (fun s => primeIdealZetaSum (Set.univ :
      Set (HeightOneSpectrum (𝓞 K))) s / th_L s) (𝓝[>] 1) (𝓝 1))
    (P : Set (HeightOneSpectrum (𝓞 K))) (hP : HasDirichletDensity P 1) :
    Tendsto (fun s => primeIdealZetaSum P s / th_L s) (𝓝[>] 1) (𝓝 1) := by
  have h := hP.mul hA
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hA.eventually_const_lt zero_lt_one] with s hs
  have h0 : primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hs
    exact lt_irrefl _ hs
  rw [div_mul_div_comm, mul_comm (primeIdealZetaSum P s), mul_div_mul_left _ _ h0]

theorem th_compl_log (hsum : ∀ s : ℝ, 1 < s → Summable fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))
    (hA : Tendsto (fun s => primeIdealZetaSum (Set.univ :
      Set (HeightOneSpectrum (𝓞 K))) s / th_L s) (𝓝[>] 1) (𝓝 1))
    (P : Set (HeightOneSpectrum (𝓞 K))) (hP : HasDirichletDensity P 1) :
    Tendsto (fun s => primeIdealZetaSum Pᶜ s / th_L s) (𝓝[>] 1) (𝓝 0) := by
  have h := hA.sub (th_dens_log hA P hP)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← th_split (hsum s (Set.mem_Ioi.mp hs)) P, add_div]
  ring

theorem th_norms_le {s : ℝ} (hsum : Summable fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) (P : Set (HeightOneSpectrum (𝓞 K))) :
    th_F {r | ∃ v, v ∉ P ∧ Ideal.absNorm v.asIdeal = r} s ≤ primeIdealZetaSum Pᶜ s := by
  classical
  set R := {r | ∃ v, v ∉ P ∧ Ideal.absNorm v.asIdeal = r}
  set h := fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) with hh
  let σ : R → HeightOneSpectrum (𝓞 K) := fun r => r.2.choose
  have hσP : ∀ r : R, σ r ∈ Pᶜ := fun r => r.2.choose_spec.1
  have hσ : ∀ r : R, Ideal.absNorm (σ r).asIdeal = r.1 := fun r => r.2.choose_spec.2
  have hinj : Function.Injective σ := by
    intro a b hab
    apply Subtype.ext
    rw [← hσ a, ← hσ b, hab]
  have e : primeIdealZetaSum Pᶜ s = ∑' q, Pᶜ.indicator h q := by
    rw [primeIdealZetaSum_def]
    exact tsum_subtype Pᶜ h
  rw [e]
  unfold th_F
  refine Real.tsum_le_of_sum_le (fun r => th_rpow_nonneg _ _) (fun u => ?_)
  calc ∑ r ∈ u, ((r : ℕ) : ℝ) ^ (-s) = ∑ r ∈ u, Pᶜ.indicator h (σ r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Set.indicator_of_mem (hσP r), hh]
        simp only [hσ]
    _ = ∑ q ∈ u.map ⟨σ, hinj⟩, Pᶜ.indicator h q := (Finset.sum_map u ⟨σ, hinj⟩ _).symm
    _ ≤ ∑' q, Pᶜ.indicator h q := (hsum.indicator _).sum_le_tsum _
        (fun _ _ => Set.indicator_nonneg (fun _ _ => th_rpow_nonneg _ _) _)

theorem th_den (hZ : Z_Cut) : TH_Cut := by
  intro K _ _ P hP
  obtain ⟨hsum, hA⟩ := hZ K
  refine ⟨?_, ?_⟩
  · rw [th_thin_iff]
    refine th_squeeze (Eventually.of_forall fun s => th_F_nonneg _ s) ?_
      (th_compl_log hsum hA P hP)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact th_norms_le (hsum s (Set.mem_Ioi.mp hs)) P
  · intro hfin
    have h1 := th_dens_log hA P hP
    have h0 : Tendsto (fun s => primeIdealZetaSum P s / th_L s) (𝓝[>] 1) (𝓝 0) := by
      refine th_squeeze (Eventually.of_forall fun s => primeIdealZetaSum_nonneg _ s) ?_
        (th_const_div (P.ncard : ℝ))
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact primeIdealZetaSum_le_card_of_finite hfin (by linarith [Set.mem_Ioi.mp hs])
    exact zero_ne_one (tendsto_nhds_unique h0 h1)
