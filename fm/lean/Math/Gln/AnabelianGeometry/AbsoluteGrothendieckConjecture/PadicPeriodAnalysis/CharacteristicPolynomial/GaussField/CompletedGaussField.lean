import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.IsometricEmbedding

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Finset Filter Topology UniformSpace

noncomputable section

instance fact_one : Fact (∀ i : Fin 1, 0 < (fun _ : Fin 1 => (1 : ℝ)) i) :=
  ⟨fun _ => one_pos⟩

abbrev unitGaussFieldCompletion (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] : Type :=
  Completion (tateGaussField F 1 (fun _ => (1 : ℝ)))

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

def tateToGaussCompletion : tateAlgebraEqualRadius F 1 1 →+* unitGaussFieldCompletion F :=
  Completion.coeRingHom.comp
    (algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (tateGaussField F 1 (fun _ => (1 : ℝ))))

theorem tateToGaussCompletion_apply (f : tateAlgebraEqualRadius F 1 1) :
    tateToGaussCompletion f = ((algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)))
      (tateGaussField F 1 (fun _ => (1 : ℝ))) f : tateGaussField F 1 (fun _ => (1 : ℝ))) : unitGaussFieldCompletion F) := rfl

theorem tateToGaussCompletion_norm (f : tateAlgebraEqualRadius F 1 1) :
    ‖tateToGaussCompletion f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F) := by
  rw [tateToGaussCompletion_apply, Completion.norm_coe]
  exact norm_algebraMap_tateGaussField_eq_gaussNorm (fun _ => (1 : ℝ)) f

theorem poly_approx (a : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)), (∃ pb : MvPolynomial (Fin 1) F, (b : MvPowerSeries (Fin 1) F) = pb) ∧
      polyradiusGaussNorm (fun _ => (1 : ℝ)) ((a : MvPowerSeries (Fin 1) F) - (b : MvPowerSeries (Fin 1) F))
        < δ := by
  classical
  have ha : MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (a : MvPowerSeries (Fin 1) F) :=
    a.2
  have hfin : {t | ¬ (‖coeff t (a : MvPowerSeries (Fin 1) F)‖ *
      t.prod (fun i e => (fun _ : Fin 1 => (1 : ℝ)) i ^ e) < δ / 2)}.Finite :=
    Filter.eventually_cofinite.1 (ha.eventually (gt_mem_nhds (half_pos hδ)))
  set S := hfin.toFinset
  set pb : MvPolynomial (Fin 1) F :=
    ∑ t ∈ S, MvPolynomial.monomial t (coeff t (a : MvPowerSeries (Fin 1) F))
  have hcoeff : ∀ t, coeff t (pb : MvPowerSeries (Fin 1) F) =
      if t ∈ S then coeff t (a : MvPowerSeries (Fin 1) F) else 0 := by
    intro t
    rw [MvPolynomial.coeff_coe]
    simp [pb, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hmem : (pb : MvPowerSeries (Fin 1) F) ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := by
    show MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (pb : MvPowerSeries (Fin 1) F)
    unfold MvPowerSeries.IsRestricted
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_cofinite.2 ((S.finite_toSet).subset fun t ht => ?_)
    by_contra hS
    apply ht
    simp only
    rw [hcoeff, if_neg (show t ∉ S from hS), norm_zero, zero_mul]
  refine ⟨⟨_, hmem⟩, ⟨pb, rfl⟩, lt_of_le_of_lt ?_ (half_lt_self hδ)⟩
  refine polyradiusGaussNorm_le_of_forall_le (half_pos hδ).le fun t => ?_
  show ‖coeff t ((a : MvPowerSeries (Fin 1) F) - (pb : MvPowerSeries (Fin 1) F))‖ *
    t.prod (fun i e => (fun _ : Fin 1 => (1 : ℝ)) i ^ e) ≤ δ / 2
  rw [map_sub, hcoeff]
  by_cases ht : t ∈ S
  · rw [if_pos ht, sub_self, norm_zero, zero_mul]
    exact (half_pos hδ).le
  · rw [if_neg ht, sub_zero]
    have : t ∉ hfin.toFinset := ht
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at this
    exact this.le

theorem dense_polynomial_fractions_gaussCompletion (y : unitGaussFieldCompletion F) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : tateAlgebraEqualRadius F 1 1,
      (∃ pa : MvPolynomial (Fin 1) F, (a : MvPowerSeries (Fin 1) F) = pa) ∧
      (∃ pb : MvPolynomial (Fin 1) F, (b : MvPowerSeries (Fin 1) F) = pb) ∧
      b ≠ 0 ∧ ‖y - tateToGaussCompletion a / tateToGaussCompletion b‖ < ε := by
  obtain ⟨z, hz⟩ := Completion.denseRange_coe.exists_dist_lt y (half_pos hε)
  obtain ⟨a', b', hb', rfl⟩ :=
    IsFractionRing.div_surjective (A := polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) z
  set K := tateGaussField F 1 (fun _ => (1 : ℝ))
  set u0 : K := algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K a'
  set v0 : K := algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K b'
  have hv0 : v0 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb'
  have hcont : ContinuousAt (fun q : K × K => q.1 / q.2) (u0, v0) :=
    continuousAt_fst.div continuousAt_snd hv0
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (half_pos hε)
  have hv0pos : 0 < ‖v0‖ := norm_pos_iff.2 hv0
  obtain ⟨a, ⟨pa, hpa⟩, ha⟩ := poly_approx (F := F) a' (lt_min hδ hv0pos)
  obtain ⟨b, ⟨pb, hpb⟩, hb⟩ := poly_approx (F := F) b' (lt_min hδ hv0pos)
  have hdist : ∀ x x' : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)),
      ‖algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K x -
        algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K x'‖ =
        polyradiusGaussNorm (fun _ => (1 : ℝ)) ((x : MvPowerSeries (Fin 1) F) - (x' : MvPowerSeries (Fin 1) F)) := by
    intro x x'
    rw [← map_sub]
    exact norm_algebraMap_tateGaussField_eq_gaussNorm (fun _ => (1 : ℝ)) (x - x')
  have ha' : ‖u0 - algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K a‖ < min δ ‖v0‖ := by
    rw [hdist]; exact ha
  have hb2 : ‖v0 - algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K b‖ < min δ ‖v0‖ := by
    rw [hdist]; exact hb
  have hbne : b ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero] at hb2
    exact lt_irrefl _ (lt_of_lt_of_le hb2 (min_le_right _ _))
  refine ⟨a, b, ⟨pa, hpa⟩, ⟨pb, hpb⟩, hbne, ?_⟩
  have hq := hδc (x := (algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K a,
      algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K b)) (by
    rw [Prod.dist_eq, max_lt_iff, dist_comm, dist_comm (algebraMap _ K b), dist_eq_norm,
      dist_eq_norm]
    exact ⟨lt_of_lt_of_le ha' (min_le_left _ _), lt_of_lt_of_le hb2 (min_le_left _ _)⟩)
  simp only at hq
  have hiota : tateToGaussCompletion a / tateToGaussCompletion b =
      (((algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K a /
        algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K b : K)) : unitGaussFieldCompletion F) := by
    exact (map_div₀ (Completion.coeRingHom : K →+* Completion K) _ _).symm
  rw [hiota]
  calc ‖y - ((algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K a /
        algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K b : K) : unitGaussFieldCompletion F)‖
      = ‖(y - ((u0 / v0 : K) : unitGaussFieldCompletion F)) + (((u0 / v0 : K) : unitGaussFieldCompletion F) -
          ((algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K a /
            algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K b : K) : unitGaussFieldCompletion F))‖ := by
        congr 1; ring
    _ ≤ ‖y - ((u0 / v0 : K) : unitGaussFieldCompletion F)‖ + ‖((u0 / v0 : K) : unitGaussFieldCompletion F) -
          ((algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K a /
            algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) K b : K) : unitGaussFieldCompletion F)‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add ?_ ?_
        · rw [← dist_eq_norm]; exact hz
        · rw [← Completion.coe_sub, Completion.norm_coe, ← dist_eq_norm, dist_comm]
          exact hq
    _ = ε := add_halves ε

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
variable (ρ : Fin (g + 1) → ℝ) [hρ : Fact (∀ i, 0 < ρ i)] [hρ' : Fact (∀ i : Fin g, 0 < ρ i.succ)]

theorem iotaJ_norm (c : C') (hc : ‖c‖ = ρ 0) (f : polyradiusTateAlgebra C' (g + 1) ρ) :
    ‖tateToGaussCompletion (rescaledSliceTateHom ρ c hc f)‖ = polyradiusGaussNorm ρ (f : MvPowerSeries (Fin (g + 1)) C') := by
  rw [tateToGaussCompletion_norm, rescaledSliceTateHom_gauss]

theorem iotaJ_inj (c : C') (hc : ‖c‖ = ρ 0) :
    Function.Injective ((tateToGaussCompletion (F := tailGaussFieldCompletion C' ρ)).comp (rescaledSliceTateHom ρ c hc)) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have h : polyradiusGaussNorm ρ (f : MvPowerSeries (Fin (g + 1)) C') = 0 := by
    rw [← iotaJ_norm ρ c hc, ← RingHom.comp_apply, hf, norm_zero]
  exact Subtype.ext ((polyradiusGaussNorm_eq_zero_iff hρ.out f.2).1 h)

def gaussFieldToIteratedCompletion (c : C') (hc : ‖c‖ = ρ 0) : tateGaussField C' (g + 1) ρ →+* unitGaussFieldCompletion (tailGaussFieldCompletion C' ρ) :=
  IsFractionRing.lift (iotaJ_inj ρ c hc)

theorem gaussFieldToIteratedCompletion_alg (c : C') (hc : ‖c‖ = ρ 0) (f : polyradiusTateAlgebra C' (g + 1) ρ) :
    gaussFieldToIteratedCompletion ρ c hc (algebraMap _ _ f) = tateToGaussCompletion (rescaledSliceTateHom ρ c hc f) :=
  IsFractionRing.lift_algebraMap _ f

theorem gaussFieldToIteratedCompletion_norm (c : C') (hc : ‖c‖ = ρ 0) (x : tateGaussField C' (g + 1) ρ) :
    ‖gaussFieldToIteratedCompletion ρ c hc x‖ = ‖x‖ := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' (g + 1) ρ) x
  rw [map_div₀, gaussFieldToIteratedCompletion_alg, gaussFieldToIteratedCompletion_alg, norm_div, norm_div, iotaJ_norm,
    iotaJ_norm, norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion UniformSpace

theorem sliceFieldsExist_thm : sliceFieldsExist := by
  intro C' _ _ _ g ρ _ _ c hc
  exact ⟨tailGaussFieldCompletion C' ρ, inferInstance, inferInstance, inferInstance, tailGaussFieldToCompletion ρ,
    rescaledSliceTateHom ρ c hc, unitGaussFieldCompletion (tailGaussFieldCompletion C' ρ), inferInstance, inferInstance, inferInstance,
    tateToGaussCompletion, gaussFieldToIteratedCompletion ρ c hc, tailGaussFieldToCompletion_norm ρ, Completion.denseRange_coe,
    fun f k hk => rescaledSliceTateHom_coeff ρ c hc f k hk, rescaledSliceTateHom_gauss ρ c hc, tateToGaussCompletion_norm,
    dense_polynomial_fractions_gaussCompletion, gaussFieldToIteratedCompletion_norm ρ c hc, gaussFieldToIteratedCompletion_alg ρ c hc⟩

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
