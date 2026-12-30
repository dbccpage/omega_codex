import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.CompletedGaussField
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

section sig

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem cpmixb_rescale_coeff_le (u : F) (hu : ‖u‖ ≤ 1) (f : MvPowerSeries (Fin 1) F)
    (n : Fin 1 →₀ ℕ) : ‖coeff n (rescale (fun _ => u) f)‖ ≤ ‖coeff n f‖ := by
  rw [coeff_rescale, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Finsupp.prod, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hu

theorem cpmixb_rescale_mem (u : F) (hu : ‖u‖ ≤ 1) {f : MvPowerSeries (Fin 1) F}
    (hf : f ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) :
    rescale (fun _ => u) f ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := by
  have hf' : MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) f := hf
  show MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (rescale (fun _ => u) f)
  unfold MvPowerSeries.IsRestricted at hf' ⊢
  refine squeeze_zero (fun t => mul_nonneg (norm_nonneg _) ?_) (fun t => ?_) hf'
  · exact Finset.prod_nonneg fun _ _ => pow_nonneg zero_le_one _
  · exact mul_le_mul_of_nonneg_right (cpmixb_rescale_coeff_le u hu f t)
      (Finset.prod_nonneg fun _ _ => pow_nonneg zero_le_one _)

def cpmixb_sig (u : F) (hu : ‖u‖ ≤ 1) :
    polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) →+* polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) :=
  ((rescale (fun _ => u)).comp (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))).subtype).codRestrict _
    fun f => cpmixb_rescale_mem u hu f.2

theorem cpmixb_sig_coe (u : F) (hu : ‖u‖ ≤ 1) (f : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) :
    (cpmixb_sig u hu f : MvPowerSeries (Fin 1) F) = rescale (fun _ => u) (f : MvPowerSeries (Fin 1) F) :=
  rfl

theorem cpmixb_sig_gauss (u : F) (hu : ‖u‖ ≤ 1) (f : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) :
    polyradiusGaussNorm (fun _ => (1 : ℝ)) (cpmixb_sig u hu f : MvPowerSeries (Fin 1) F) ≤
      polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F) := by
  refine polyradiusGaussNorm_le_of_forall_le (polyradiusGaussNorm_nonneg _ _) fun t => ?_
  rw [cpmixb_sig_coe]
  refine le_trans ?_ (norm_coeff_mul_le_polyradiusGaussNorm (rh := fun _ : Fin 1 => (1 : ℝ)) f.2 t)
  exact mul_le_mul_of_nonneg_right (cpmixb_rescale_coeff_le u hu _ t)
    (Finset.prod_nonneg fun _ _ => pow_nonneg zero_le_one _)

theorem cpmixb_sig_const (u : F) (hu : ‖u‖ ≤ 1) (a : F) :
    cpmixb_sig u hu (tateConst (fun _ : Fin 1 => (1 : ℝ)) a) = tateConst (fun _ : Fin 1 => (1 : ℝ)) a := by
  apply Subtype.ext
  rw [cpmixb_sig_coe]
  ext n
  simp only [tateConst, coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

end sig

section rel

open AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  (ρ : Fin (g + 1) → ℝ) [hρ : Fact (∀ i, 0 < ρ i)] [hρs : Fact (∀ i : Fin g, 0 < ρ i.succ)]

def cpmixb_u (c c' : C') : tailGaussFieldCompletion C' ρ := constInTailCompletion ρ c' / constInTailCompletion ρ c

theorem cpmixb_u_norm {c c' : C'} (hc : ‖c‖ = ρ 0) {t : ℝ} (ht : t ≤ ρ 0) (hc' : ‖c'‖ = t) :
    ‖cpmixb_u ρ c c'‖ ≤ 1 := by
  rw [cpmixb_u, norm_div, constInTailCompletion_norm, constInTailCompletion_norm, hc, hc']
  exact div_le_one_of_le₀ ht (le_of_lt (hρ.out 0))

theorem cpmixb_fin1_prod (u : tailGaussFieldCompletion C' ρ) (I : Fin 1 →₀ ℕ) :
    (I.prod fun _ m => u ^ m) = u ^ (I 0) := by
  have hI : I = Finsupp.single 0 (I 0) := by
    refine Finsupp.ext fun j => ?_
    fin_cases j
    simp
  conv_lhs => rw [hI]
  exact Finsupp.prod_single_index (h := fun _ m => u ^ m) (pow_zero u)

theorem cpmixb_J_rel (t : ℝ) (ht : t ≤ ρ 0)
    [hρ' : Fact (∀ i, 0 < (Fin.cons t (fun j : Fin g => ρ j.succ) : Fin (g + 1) → ℝ) i)]
    [hρ's : Fact (∀ i : Fin g, 0 < (Fin.cons t (fun j : Fin g => ρ j.succ) : Fin (g + 1) → ℝ) i.succ)]
    (c c' : C') (hc : ‖c‖ = ρ 0) (hc' : ‖c'‖ = (Fin.cons t (fun j : Fin g => ρ j.succ) : Fin (g + 1) → ℝ) 0)
    (f : polyradiusTateAlgebra C' (g + 1) ρ)
    (hf : (f : MvPowerSeries (Fin (g + 1)) C') ∈
      polyradiusTateAlgebra C' (g + 1) (Fin.cons t (fun j : Fin g => ρ j.succ) : Fin (g + 1) → ℝ)) :
    rescaledSliceTateHom (Fin.cons t (fun j : Fin g => ρ j.succ) : Fin (g + 1) → ℝ) c' hc' ⟨f, hf⟩ =
      cpmixb_sig (cpmixb_u ρ c c') (cpmixb_u_norm ρ hc ht (hc'.trans (Fin.cons_zero _ _)))
        (rescaledSliceTateHom ρ c hc f) := by
  apply Subtype.ext
  show @Eq (MvPowerSeries (Fin 1) (tailGaussFieldCompletion C' ρ))
    (rescaledSliceSeriesHom (Fin.cons t (fun j : Fin g => ρ j.succ) : Fin (g + 1) → ℝ) c' ⟨f, hf⟩)
    (rescale (fun _ => cpmixb_u ρ c c') (rescaledSliceSeriesHom ρ c f))
  ext I
  have hI : I = Finsupp.single 0 (I 0) := by
    refine Finsupp.ext fun j => ?_
    fin_cases j
    simp
  rw [hI]
  generalize I 0 = k
  have hcc : constInTailCompletion ρ c ≠ 0 := by
    rw [← norm_ne_zero_iff, constInTailCompletion_norm, hc]; exact (hρ.out 0).ne'
  have hk : seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') k ∈ polyradiusTateAlgebra C' g (fun i => ρ i.succ) :=
    isRestricted_seriesSliceFirstVar hρ.out f.2 k
  have h1 := rescaledSliceTateHom_coeff (Fin.cons t (fun j : Fin g => ρ j.succ) : Fin (g + 1) → ℝ) c' hc' ⟨f, hf⟩ k hk
  have h3 := rescaledSliceTateHom_coeff ρ c hc f k hk
  have h2 : coeff (Finsupp.single 0 k) (rescale (fun _ => cpmixb_u ρ c c')
      (rescaledSliceTateHom ρ c hc f : MvPowerSeries (Fin 1) (tailGaussFieldCompletion C' ρ))) =
      cpmixb_u ρ c c' ^ k * coeff (Finsupp.single 0 k) (rescaledSliceTateHom ρ c hc f : MvPowerSeries (Fin 1) (tailGaussFieldCompletion C' ρ)) := by
    rw [coeff_rescale, cpmixb_fin1_prod, Finsupp.single_eq_same]
  have key : tailGaussFieldToCompletion ρ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ))
        ⟨_, hk⟩) * (tailGaussFieldToCompletion ρ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ))
          (tateGaussField C' g (fun i => ρ i.succ)) (tateConst (fun i => ρ i.succ) c'))) ^ k =
      cpmixb_u ρ c c' ^ k * (tailGaussFieldToCompletion ρ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ))
        (tateGaussField C' g (fun i => ρ i.succ)) ⟨_, hk⟩) * (tailGaussFieldToCompletion ρ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ))
          (tateGaussField C' g (fun i => ρ i.succ)) (tateConst (fun i => ρ i.succ) c))) ^ k) := by
    change _ * constInTailCompletion ρ c' ^ k = (constInTailCompletion ρ c' / constInTailCompletion ρ c) ^ k * (_ * constInTailCompletion ρ c ^ k)
    rw [div_pow, mul_left_comm, div_mul_cancel₀ _ (pow_ne_zero _ hcc)]
  rw [h3] at h2
  exact h1.trans (key.trans h2.symm)

end rel

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
