import Gln.ArtinConjecture.GaloisFields.Topology.ChainPullback.ChainIntegral
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z
open scoped Classical ComplexOrder ENNReal
noncomputable section
namespace ArtinGaloisProofs.z4pull
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def nrm {α : Type} (f : α → ℂ) (z : α) : ℂ := ((‖f z‖ : ℝ) : ℂ)

variable {X Y : Setup K N}

theorem enorm_fib (hVU : Y.U ≤ X.U) (f : (mix X Y).Z → ℂ) (z : X.Z) :
    ∑ i, ‖SlabIntegralUnfolding.F (mix X Y) f (SheetMap X Y i z)‖ₑ = ‖fsum X Y (nrm f) z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ))‖ₑ := by
  rw [fsum, sum_fib hVU, enorm_mul]
  simp only [nrm]
  rw [← Complex.ofReal_sum, ← ofReal_norm_eq_enorm (((∑ i, ‖f (z.1, ev X Y (z.2, i))‖ : ℝ)) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofReal_norm_eq_enorm, ← enorm_mul]
  rfl

theorem integral_clause_pullback (hS : X.Std) (hVU : Y.U ≤ X.U) {o : Fin (Fintype.card X.ι) ≃ X.ι} {c : ℝ}
    {ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ} (hF : X.IsFund o c ch) : ArtinGalois.FundamentalChainSplit.Integ (mix X Y) o c (pb X Y ch) := by
  unfold ArtinGalois.FundamentalChainSplit.Integ
  intro D hD f hf hinv hsh
  refine (chain_eq hVU hF hf).trans ?_
  obtain ⟨DX, hDX⟩ := StabilizerFiniteness.exists_FD X
  have hD' := isFundamentalDomain_preimage_rho hVU hDX
  have hsl := slab_preimage_rho hVU DX
  have hslm : MeasurableSet (X.slab DX) := measurableSet_slab_of_fundamentalDomain X hDX
  have hXc : ∀ φ, Adm X c φ → chX X o ch φ = ∫ z in X.slab DX, φ z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ :=
    fun φ hφ => hF.2.2 DX hDX φ hφ.1 hφ.2.1 hφ.2.2
  have hadm : Adm X c (fsum X Y f) := adm_fibre_sum hVU hS ⟨hf, hinv, hsh⟩
  have hlint := lintegral_slab_eq_of_invariant (mix X Y) hD hD' hinv
  show _ = ∫ z in (mix X Y).slab D, SlabIntegralUnfolding.F (mix X Y) f z ∂(mix X Y).μ
  by_cases hint : IntegrableOn (SlabIntegralUnfolding.F (mix X Y) f) ((mix X Y).slab D) (mix X Y).μ
  · have hint' : IntegrableOn (SlabIntegralUnfolding.F (mix X Y) f) ((mix X Y).slab (rho X Y ⁻¹' DX)) (mix X Y).μ := by
      refine ⟨aestronglyMeasurable_slabIntegrand (mix X Y) hf (slab_subset_cone _ hD') (measurableSet_slab_of_fundamentalDomain _ hD'), ?_⟩
      unfold HasFiniteIntegral
      rw [← hlint]; exact hint.2
    have hint'' : IntegrableOn (SlabIntegralUnfolding.F (mix X Y) f) (rho X Y ⁻¹' X.slab DX) (mix X Y).μ := by
      rw [← hsl]; exact hint'
    rw [hXc _ hadm, integral_slab_eq_of_fundamentalDomain (mix X Y) hD hD' hinv hint hint', hsl, int_rho hVU hslm _ hint'']
    refine setIntegral_congr_fun hslm fun z _ => ?_
    rw [fsum, sum_fib hVU, Finset.sum_mul]
    rfl
  · rw [integral_undef hint]
    have hG0 : Adm (mix X Y) c (nrm f) := ⟨fun a => Complex.continuous_ofReal.comp_continuousOn (hf a).norm,
      fun g z => by simp only [nrm, hinv], fun z hz => by simp only [nrm, hsh z hz, norm_zero, Complex.ofReal_zero]⟩
    have hadmG := adm_fibre_sum hVU hS hG0
    have hGni : ¬ IntegrableOn (fun z => fsum X Y (nrm f) z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ))) (X.slab DX) X.μ := by
      intro hG
      apply hint
      refine ⟨aestronglyMeasurable_slabIntegrand (mix X Y) hf (slab_subset_cone _ hD) (measurableSet_slab_of_fundamentalDomain _ hD), ?_⟩
      unfold HasFiniteIntegral
      rw [hlint]
      have e1 : ∫⁻ z in (mix X Y).slab (rho X Y ⁻¹' DX), ‖SlabIntegralUnfolding.F (mix X Y) f z‖ₑ ∂(mix X Y).μ =
          ∫⁻ z in rho X Y ⁻¹' X.slab DX, ‖(z6quo.coneCylinder (mix X Y)).indicator (SlabIntegralUnfolding.F (mix X Y) f) z‖ₑ ∂(mix X Y).μ := by
        rw [← hsl]
        refine setLIntegral_congr_fun (measurableSet_slab_of_fundamentalDomain _ hD') fun z hz => ?_
        rw [Set.indicator_of_mem (slab_subset_cone _ hD' hz)]
      rw [e1, lint_rho hVU hslm _ (meas_F (mix X Y) hf).enorm]
      have e2 : ∫⁻ z in X.slab DX, ∑ i, ‖(z6quo.coneCylinder (mix X Y)).indicator (SlabIntegralUnfolding.F (mix X Y) f) (SheetMap X Y i z)‖ₑ ∂X.μ =
          ∫⁻ z in X.slab DX, ‖fsum X Y (nrm f) z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ))‖ₑ ∂X.μ := by
        refine setLIntegral_congr_fun hslm fun z hz => ?_
        have hz' : z.1 ∈ X.cone := slab_subset_cone X hDX hz
        rw [← enorm_fib hVU f z]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem (show SheetMap X Y i z ∈ z6quo.coneCylinder (mix X Y) from hz')]
      rw [e2]
      exact hG.2
    have hH : Adm X c (fun z => fsum X Y (nrm f) z + (1 / 2 : ℂ) * fsum X Y f z) :=
      ⟨fun a => (hadmG.1 a).add (continuousOn_const.mul (hadm.1 a)),
        fun g z => by simp only [hadmG.2.1, hadm.2.1],
        fun z hz => by simp only [hadmG.2.2 z hz, hadm.2.2 z hz, mul_zero, add_zero]⟩
    have hHni : ¬ IntegrableOn (fun z => (fsum X Y (nrm f) z + (1 / 2 : ℂ) * fsum X Y f z) *
        (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ))) (X.slab DX) X.μ := by
      intro hH
      apply hGni
      refine Integrable.mono' (hH.norm.const_mul 2) (aestronglyMeasurable_slabIntegrand X hadmG.1 (slab_subset_cone X hDX) hslm) ?_
      filter_upwards with z
      rw [norm_mul, norm_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hGr : fsum X Y (nrm f) z = ((∑ x ∈ fib X Y z.2, ‖f (z.1, x)‖ : ℝ) : ℂ) := by
        simp [fsum, nrm]
      have hFn : ‖fsum X Y f z‖ ≤ ∑ x ∈ fib X Y z.2, ‖f (z.1, x)‖ := norm_sum_le _ _
      have hr : 0 ≤ ∑ x ∈ fib X Y z.2, ‖f (z.1, x)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h1 := norm_sub_norm_le (((∑ x ∈ fib X Y z.2, ‖f (z.1, x)‖ : ℝ) : ℂ)) (-((1 / 2 : ℂ) * fsum X Y f z))
      rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr] at h1
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h2] at h1
      rw [hGr, Complex.norm_real, Real.norm_of_nonneg hr]
      linarith
    have e1 := hXc _ hadmG
    rw [integral_undef hGni] at e1
    have e2 := hXc _ hH
    rw [integral_undef hHni, chainFunctional_add_mul X hF hadmG.1 hadm.1, e1, zero_add] at e2
    exact (mul_eq_zero.1 e2).resolve_left (by norm_num)

theorem core (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
    (hS : X.Std) (hF : X.IsFund o c ch) (hVU : Y.U ≤ X.U) : (mix X Y).IsFund o c (pb X Y ch) :=
  ⟨pullback_support_mem_cone hF, pullback_cycle_condition hS hVU hF, integral_clause_pullback hS hVU hF⟩

end ArtinGaloisProofs.z4pull
