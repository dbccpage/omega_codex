import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.Slices

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Finset Filter Topology UniformSpace

noncomputable section

def powerSeriesToMvFinOne (R : Type*) [CommRing R] : PowerSeries R →+* MvPowerSeries (Fin 1) R :=
  (MvPowerSeries.finSuccEquiv R 0).symm.toRingHom.comp
    (PowerSeries.map (MvPowerSeries.C : R →+* MvPowerSeries (Fin 0) R))

theorem coeff_toFin1 {R : Type*} [CommRing R] (p : PowerSeries R) (I : Fin 1 →₀ ℕ) :
    coeff I (powerSeriesToMvFinOne R p) = PowerSeries.coeff (I 0) p := by
  have hI : Finsupp.cons (I 0) (Finsupp.tail I) = I := Finsupp.cons_tail I
  have ht : Finsupp.tail I = 0 := Subsingleton.elim _ _
  have hf : MvPowerSeries.finSuccEquiv R 0 (powerSeriesToMvFinOne R p) =
      PowerSeries.map (MvPowerSeries.C : R →+* MvPowerSeries (Fin 0) R) p := by
    simp [powerSeriesToMvFinOne]
  conv_lhs => rw [← hI]
  rw [← MvPowerSeries.coeff_coeff_finSuccEquiv, hf, PowerSeries.coeff_map, ht,
    MvPowerSeries.coeff_zero_C]

theorem fin1_tendsto :
    Tendsto (fun t : Fin 1 →₀ ℕ => t 0) cofinite atTop := by
  have hinj : Function.Injective (fun t : Fin 1 →₀ ℕ => t 0) := fun s t h =>
    Finsupp.ext fun i => by rw [Fin.fin_one_eq_zero i]; exact h
  rw [← Nat.cofinite_eq_atTop]
  exact hinj.tendsto_cofinite

theorem finsupp_fin_one_prod_one_pow (t : Fin 1 →₀ ℕ) : t.prod (fun _ e => (1 : ℝ) ^ e) = 1 := by
  simp

abbrev tailGaussFieldCompletion (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    (ρ : Fin (g + 1) → ℝ) [Fact (∀ i : Fin g, 0 < ρ i.succ)] : Type :=
  Completion (tateGaussField C' g (fun i => ρ i.succ))

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

variable (ρ : Fin (g + 1) → ℝ) [hρ : Fact (∀ i, 0 < ρ i)] [hρ' : Fact (∀ i : Fin g, 0 < ρ i.succ)]

def tailGaussFieldToCompletion : tateGaussField C' g (fun i => ρ i.succ) →+* tailGaussFieldCompletion C' ρ := Completion.coeRingHom

theorem tailGaussFieldToCompletion_norm (x : tateGaussField C' g (fun i => ρ i.succ)) : ‖tailGaussFieldToCompletion ρ x‖ = ‖x‖ :=
  Completion.norm_coe x

def constInTailCompletion (c : C') : tailGaussFieldCompletion C' ρ :=
  tailGaussFieldToCompletion ρ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ))
    (tateConst (fun i => ρ i.succ) c))

theorem constInTailCompletion_norm (c : C') : ‖constInTailCompletion ρ c‖ = ‖c‖ := by
  rw [constInTailCompletion, tailGaussFieldToCompletion_norm, norm_algebraMap_tateConst]

def rescaledSliceSeriesHom (c : C') : polyradiusTateAlgebra C' (g + 1) ρ →+* MvPowerSeries (Fin 1) (tailGaussFieldCompletion C' ρ) :=
  (powerSeriesToMvFinOne _).comp ((PowerSeries.rescale (constInTailCompletion ρ c)).comp
    ((PowerSeries.map ((tailGaussFieldToCompletion ρ).comp (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ))
      (tateGaussField C' g (fun i => ρ i.succ))))).comp (tateSliceSeriesHom hρ.out)))

theorem coeff_J0 (c : C') (f : polyradiusTateAlgebra C' (g + 1) ρ) (I : Fin 1 →₀ ℕ) :
    coeff I (rescaledSliceSeriesHom ρ c f) = tailGaussFieldToCompletion ρ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ))
      (tateGaussField C' g (fun i => ρ i.succ)) (PowerSeries.coeff (I 0) (tateSliceSeriesHom hρ.out f))) *
        constInTailCompletion ρ c ^ (I 0) := by
  rw [rescaledSliceSeriesHom, RingHom.comp_apply, coeff_toFin1, RingHom.comp_apply,
    PowerSeries.coeff_rescale, RingHom.comp_apply, PowerSeries.coeff_map, RingHom.comp_apply,
    mul_comm]

theorem norm_coeff_J0 (c : C') (hc : ‖c‖ = ρ 0) (f : polyradiusTateAlgebra C' (g + 1) ρ)
    (I : Fin 1 →₀ ℕ) :
    ‖coeff I (rescaledSliceSeriesHom ρ c f)‖ = polyradiusGaussNorm (fun i : Fin g => ρ i.succ)
      (seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') (I 0)) * ρ 0 ^ (I 0) := by
  rw [coeff_J0, norm_mul, norm_pow, constInTailCompletion_norm, hc, tailGaussFieldToCompletion_norm, norm_algebraMap_tateGaussField_eq_gaussNorm,
    coeff_sliceHom]

theorem rescaledSliceSeriesHom_mem (c : C') (hc : ‖c‖ = ρ 0) (f : polyradiusTateAlgebra C' (g + 1) ρ) :
    rescaledSliceSeriesHom ρ c f ∈ tateAlgebraEqualRadius (tailGaussFieldCompletion C' ρ) 1 1 := by
  show MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) (rescaledSliceSeriesHom ρ c f)
  unfold MvPowerSeries.IsRestricted
  have h := (tendsto_gaussNorm_seriesSliceFirstVar_mul_pow hρ.out f.2).comp fin1_tendsto
  refine h.congr fun t => ?_
  rw [finsupp_fin_one_prod_one_pow, mul_one, norm_coeff_J0 ρ c hc]
  rfl

def rescaledSliceTateHom (c : C') (hc : ‖c‖ = ρ 0) :
    polyradiusTateAlgebra C' (g + 1) ρ →+* tateAlgebraEqualRadius (tailGaussFieldCompletion C' ρ) 1 1 :=
  (rescaledSliceSeriesHom ρ c).codRestrict _ (rescaledSliceSeriesHom_mem ρ c hc)

theorem rescaledSliceTateHom_coe (c : C') (hc : ‖c‖ = ρ 0) (f : polyradiusTateAlgebra C' (g + 1) ρ) :
    (rescaledSliceTateHom ρ c hc f : MvPowerSeries (Fin 1) (tailGaussFieldCompletion C' ρ)) = rescaledSliceSeriesHom ρ c f := rfl

theorem rescaledSliceTateHom_gauss (c : C') (hc : ‖c‖ = ρ 0) (f : polyradiusTateAlgebra C' (g + 1) ρ) :
    polyradiusGaussNorm (fun _ => (1 : ℝ)) (rescaledSliceTateHom ρ c hc f : MvPowerSeries (Fin 1) (tailGaussFieldCompletion C' ρ)) =
      polyradiusGaussNorm ρ (f : MvPowerSeries (Fin (g + 1)) C') := by
  rw [rescaledSliceTateHom_coe]
  refine le_antisymm (polyradiusGaussNorm_le_of_forall_le (polyradiusGaussNorm_nonneg _ _) fun t => ?_)
    (polyradiusGaussNorm_le_of_forall_le (polyradiusGaussNorm_nonneg _ _) fun I => ?_)
  · rw [finsupp_fin_one_prod_one_pow, mul_one, norm_coeff_J0 ρ c hc]
    exact slice_gauss_le hρ.out f.2 (t 0)
  · refine (term_le_slice hρ.out f.2 I).trans ?_
    have h := norm_coeff_mul_le_polyradiusGaussNorm (rh := fun _ : Fin 1 => (1 : ℝ)) (rescaledSliceSeriesHom_mem ρ c hc f)
      (Finsupp.single 0 (I 0))
    rw [finsupp_fin_one_prod_one_pow, mul_one, norm_coeff_J0 ρ c hc, Finsupp.single_eq_same] at h
    exact h

theorem rescaledSliceTateHom_coeff (c : C') (hc : ‖c‖ = ρ 0) (f : polyradiusTateAlgebra C' (g + 1) ρ) (k : ℕ)
    (hk : seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') k ∈
      polyradiusTateAlgebra C' g (fun i => ρ i.succ)) :
    coeff (Finsupp.single 0 k) (rescaledSliceTateHom ρ c hc f : MvPowerSeries (Fin 1) (tailGaussFieldCompletion C' ρ)) =
      tailGaussFieldToCompletion ρ (algebraMap _ _ (⟨_, hk⟩ : polyradiusTateAlgebra C' g (fun i => ρ i.succ))) *
        (tailGaussFieldToCompletion ρ (algebraMap _ _ (tateConst (fun i => ρ i.succ) c))) ^ k := by
  rw [rescaledSliceTateHom_coe, coeff_J0, Finsupp.single_eq_same]
  have : PowerSeries.coeff k (tateSliceSeriesHom hρ.out f) = ⟨_, hk⟩ :=
    Subtype.ext (coeff_sliceHom hρ.out f k)
  rw [this]
  rfl

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion
