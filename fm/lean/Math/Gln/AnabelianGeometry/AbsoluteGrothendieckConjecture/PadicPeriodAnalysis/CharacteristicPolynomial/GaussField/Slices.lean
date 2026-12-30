import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.Completion

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Finset Filter Topology

noncomputable section

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem seriesSliceFirstVar_eq_coeff_finSuccEquiv (f : MvPowerSeries (Fin (g + 1)) C') (k : ℕ) :
    seriesSliceFirstVar f k = PowerSeries.coeff k (MvPowerSeries.finSuccEquiv C' g f) := by
  ext x
  rw [MvPowerSeries.coeff_coeff_finSuccEquiv]
  rfl

theorem coeff_seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') (k : ℕ) (J : Fin g →₀ ℕ) :
    coeff J (seriesSliceFirstVar f k) = coeff (Finsupp.cons k J) f := rfl

theorem finsupp_cons_prod_pow (ρ : Fin (g + 1) → ℝ) (k : ℕ) (J : Fin g →₀ ℕ) :
    (Finsupp.cons k J).prod (ρ · ^ ·) = ρ 0 ^ k * J.prod (fun i e => ρ i.succ ^ e) := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_succ]
  simp [Finsupp.cons_zero, Finsupp.cons_succ]

variable {ρ : Fin (g + 1) → ℝ}

theorem isRestricted_seriesSliceFirstVar (hρ : ∀ i, 0 < ρ i) {f : MvPowerSeries (Fin (g + 1)) C'}
    (hf : MvPowerSeries.IsRestricted ρ f) (k : ℕ) :
    MvPowerSeries.IsRestricted (fun i : Fin g => ρ i.succ) (seriesSliceFirstVar f k) := by
  have hinj : Function.Injective (fun J : Fin g →₀ ℕ => Finsupp.cons k J) :=
    fun a b h => (Finsupp.cons_injective2 h).2
  have h1 := (hf.comp hinj.tendsto_cofinite).const_mul (ρ 0 ^ k)⁻¹
  rw [mul_zero] at h1
  refine h1.congr fun J => ?_
  have hk : ρ 0 ^ k ≠ 0 := (pow_pos (hρ 0) k).ne'
  show (ρ 0 ^ k)⁻¹ * (‖coeff (Finsupp.cons k J) f‖ * (Finsupp.cons k J).prod (ρ · ^ ·)) =
    ‖coeff (Finsupp.cons k J) f‖ * J.prod (fun i e => ρ i.succ ^ e)
  rw [finsupp_cons_prod_pow]
  field_simp

theorem slice_gauss_le (hρ : ∀ i, 0 < ρ i) {f : MvPowerSeries (Fin (g + 1)) C'}
    (hf : MvPowerSeries.IsRestricted ρ f) (k : ℕ) :
    polyradiusGaussNorm (fun i : Fin g => ρ i.succ) (seriesSliceFirstVar f k) * ρ 0 ^ k ≤ polyradiusGaussNorm ρ f := by
  have hk : 0 < ρ 0 ^ k := pow_pos (hρ 0) k
  rw [← le_div_iff₀ hk]
  refine polyradiusGaussNorm_le_of_forall_le (div_nonneg (polyradiusGaussNorm_nonneg _ _) hk.le) fun J => ?_
  rw [le_div_iff₀ hk, coeff_seriesSliceFirstVar]
  have := norm_coeff_mul_le_polyradiusGaussNorm hf (Finsupp.cons k J)
  rw [finsupp_cons_prod_pow] at this
  calc ‖coeff (Finsupp.cons k J) f‖ * J.prod (fun i e => (fun i : Fin g => ρ i.succ) i ^ e) * ρ 0 ^ k
      = ‖coeff (Finsupp.cons k J) f‖ * (ρ 0 ^ k * J.prod (fun i e => ρ i.succ ^ e)) := by ring
    _ ≤ polyradiusGaussNorm ρ f := this

theorem term_le_slice (hρ : ∀ i, 0 < ρ i) {f : MvPowerSeries (Fin (g + 1)) C'}
    (hf : MvPowerSeries.IsRestricted ρ f) (I : Fin (g + 1) →₀ ℕ) :
    ‖coeff I f‖ * I.prod (ρ · ^ ·) ≤
      polyradiusGaussNorm (fun i : Fin g => ρ i.succ) (seriesSliceFirstVar f (I 0)) * ρ 0 ^ (I 0) := by
  have hI : Finsupp.cons (I 0) (Finsupp.tail I) = I := Finsupp.cons_tail I
  have h := norm_coeff_mul_le_polyradiusGaussNorm (isRestricted_seriesSliceFirstVar hρ hf (I 0)) (Finsupp.tail I)
  rw [coeff_seriesSliceFirstVar, hI] at h
  conv_lhs => rw [← hI, finsupp_cons_prod_pow, hI]
  have hk : 0 ≤ ρ 0 ^ (I 0) := (pow_pos (hρ 0) _).le
  calc ‖coeff I f‖ * (ρ 0 ^ I 0 * (Finsupp.tail I).prod (fun i e => ρ i.succ ^ e))
      = ‖coeff I f‖ * (Finsupp.tail I).prod (fun i e => (fun i : Fin g => ρ i.succ) i ^ e) *
          ρ 0 ^ I 0 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hk

theorem tendsto_gaussNorm_seriesSliceFirstVar_mul_pow (hρ : ∀ i, 0 < ρ i) {f : MvPowerSeries (Fin (g + 1)) C'}
    (hf : MvPowerSeries.IsRestricted ρ f) :
    Tendsto (fun k => polyradiusGaussNorm (fun i : Fin g => ρ i.succ) (seriesSliceFirstVar f k) * ρ 0 ^ k)
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k =>
    lt_of_lt_of_le ha (mul_nonneg (polyradiusGaussNorm_nonneg _ _) (pow_pos (hρ 0) k).le), fun ε hε => ?_⟩
  have hfin : {I | ¬ (‖coeff I f‖ * I.prod (ρ · ^ ·) < ε / 2)}.Finite :=
    Filter.eventually_cofinite.1 (hf.eventually (gt_mem_nhds (half_pos hε)))
  set N := hfin.toFinset.sup (fun I => I 0)
  refine Filter.eventually_atTop.2 ⟨N + 1, fun k hk => ?_⟩
  have hk0 : 0 < ρ 0 ^ k := pow_pos (hρ 0) k
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [← le_div_iff₀ hk0]
  refine polyradiusGaussNorm_le_of_forall_le (div_nonneg (half_pos hε).le hk0.le) fun J => ?_
  rw [le_div_iff₀ hk0, coeff_seriesSliceFirstVar]
  have hnot : Finsupp.cons k J ∉ hfin.toFinset := by
    intro hmem
    have := Finset.le_sup (f := fun I : Fin (g + 1) →₀ ℕ => I 0) hmem
    simp only [Finsupp.cons_zero] at this
    omega
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hnot
  rw [finsupp_cons_prod_pow] at hnot
  calc ‖coeff (Finsupp.cons k J) f‖ * J.prod (fun i e => (fun i : Fin g => ρ i.succ) i ^ e) * ρ 0 ^ k
      = ‖coeff (Finsupp.cons k J) f‖ * (ρ 0 ^ k * J.prod (fun i e => ρ i.succ ^ e)) := by ring
    _ ≤ ε / 2 := hnot.le

def tateSliceSeries (hρ : ∀ i, 0 < ρ i) (f : polyradiusTateAlgebra C' (g + 1) ρ) :
    PowerSeries (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) :=
  PowerSeries.mk fun k => ⟨seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') k,
    isRestricted_seriesSliceFirstVar hρ f.2 k⟩

theorem map_sliceFun (hρ : ∀ i, 0 < ρ i) (f : polyradiusTateAlgebra C' (g + 1) ρ) :
    PowerSeries.map (polyradiusTateAlgebra C' g (fun i => ρ i.succ)).subtype (tateSliceSeries hρ f) =
      MvPowerSeries.finSuccEquiv C' g (f : MvPowerSeries (Fin (g + 1)) C') := by
  ext k : 1
  rw [PowerSeries.coeff_map, tateSliceSeries, PowerSeries.coeff_mk, ← seriesSliceFirstVar_eq_coeff_finSuccEquiv]
  rfl

theorem powerSeries_map_subtype_injective {R : Type*} [CommRing R] (T : Subring R) :
    Function.Injective (PowerSeries.map T.subtype) := by
  intro p q h
  ext n : 1
  apply Subtype.val_injective
  have := congrArg (PowerSeries.coeff n) h
  rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at this

def tateSliceSeriesHom (hρ : ∀ i, 0 < ρ i) :
    polyradiusTateAlgebra C' (g + 1) ρ →+* PowerSeries (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) where
  toFun := tateSliceSeries hρ
  map_one' := powerSeries_map_subtype_injective _ (by
    rw [map_sliceFun, map_one, OneMemClass.coe_one, map_one])
  map_mul' f h := powerSeries_map_subtype_injective _ (by
    rw [map_mul, map_sliceFun, map_sliceFun, map_sliceFun,
      MulMemClass.coe_mul, map_mul])
  map_zero' := powerSeries_map_subtype_injective _ (by
    rw [map_sliceFun, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f h := powerSeries_map_subtype_injective _ (by
    rw [map_add, map_sliceFun, map_sliceFun, map_sliceFun,
      AddMemClass.coe_add, map_add])

theorem coeff_sliceHom (hρ : ∀ i, 0 < ρ i) (f : polyradiusTateAlgebra C' (g + 1) ρ) (k : ℕ) :
    ((PowerSeries.coeff k (tateSliceSeriesHom hρ f) : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) :
      MvPowerSeries (Fin g) C') = seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') k := by
  show ((PowerSeries.coeff k (tateSliceSeries hρ f) : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) :
      MvPowerSeries (Fin g) C') = _
  rw [tateSliceSeries, PowerSeries.coeff_mk]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion
