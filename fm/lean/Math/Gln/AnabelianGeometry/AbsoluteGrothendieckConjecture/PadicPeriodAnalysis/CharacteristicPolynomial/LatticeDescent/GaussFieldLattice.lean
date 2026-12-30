import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.Assembly

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

instance fact_unitRadius_fin_one_pos : Fact (∀ i : Fin 1, 0 < (fun _ : Fin 1 => (1 : ℝ)) i) := ⟨fun _ => one_pos⟩

section maps

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {ρ : Fin g → ℝ} [hρ : Fact (∀ i, 0 < ρ i)]
  {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁]

theorem inj_of_iso (J : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hJ : ∀ f : polyradiusTateAlgebra C' g ρ, polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
      polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C')) :
    Function.Injective ((algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
      (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))).comp J) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have h : polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C') = 0 := by
    rw [← hJ, ← norm_algebraMap_tateGaussField_eq_gaussNorm (fun _ => (1 : ℝ)), ← RingHom.comp_apply, hf, norm_zero]
  exact Subtype.ext ((polyradiusGaussNorm_eq_zero_iff hρ.out f.2).1 h)

def gaussFieldToSliceGaussField (J : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hJ : ∀ f : polyradiusTateAlgebra C' g ρ, polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
      polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C')) :
    tateGaussField C' g ρ →+* tateGaussField F₁ 1 (fun _ => (1 : ℝ)) :=
  IsFractionRing.lift (inj_of_iso J hJ)

theorem gaussFieldToSliceGaussField_alg (J : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hJ : ∀ f : polyradiusTateAlgebra C' g ρ, polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
      polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C')) (f : polyradiusTateAlgebra C' g ρ) :
    gaussFieldToSliceGaussField J hJ (algebraMap _ _ f) = algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) _ (J f) :=
  IsFractionRing.lift_algebraMap _ f

theorem gaussFieldToSliceGaussField_norm (J : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hJ : ∀ f : polyradiusTateAlgebra C' g ρ, polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
      polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C')) (x : tateGaussField C' g ρ) :
    ‖gaussFieldToSliceGaussField J hJ x‖ = ‖x‖ := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g ρ) x
  rw [map_div₀, gaussFieldToSliceGaussField_alg, gaussFieldToSliceGaussField_alg, norm_div, norm_div, norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm, hJ, hJ,
    norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm]

variable {F' : Type} [NormedField F'] [IsUltrametricDist F']

theorem inj_iota (ι : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+* F')
    (hι : ∀ f : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)), ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁)) :
    Function.Injective ι := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have h : polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁) = 0 := by
    rw [← hι, hf, norm_zero]
  exact Subtype.ext ((polyradiusGaussNorm_eq_zero_iff (fun _ => one_pos) f.2).1 h)

def sliceGaussFieldToCompletion (ι : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+* F')
    (hι : ∀ f : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)), ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁)) :
    tateGaussField F₁ 1 (fun _ => (1 : ℝ)) →+* F' :=
  IsFractionRing.lift (inj_iota ι hι)

theorem sliceGaussFieldToCompletion_alg (ι : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+* F')
    (hι : ∀ f : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)), ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁))
    (f : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) :
    sliceGaussFieldToCompletion ι hι (algebraMap _ _ f) = ι f :=
  IsFractionRing.lift_algebraMap _ f

theorem sliceGaussFieldToCompletion_norm (ι : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+* F')
    (hι : ∀ f : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)), ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁))
    (x : tateGaussField F₁ 1 (fun _ => (1 : ℝ))) : ‖sliceGaussFieldToCompletion ι hι x‖ = ‖x‖ := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) x
  rw [map_div₀, sliceGaussFieldToCompletion_alg, sliceGaussFieldToCompletion_alg, norm_div, norm_div, hι, hι, norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm]

theorem eq_sliceGaussFieldToCompletion_comp (J : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hJ : ∀ f : polyradiusTateAlgebra C' g ρ, polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
      polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C'))
    (ι : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+* F')
    (hι : ∀ f : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)), ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁))
    (κ : tateGaussField C' g ρ →+* F') (hκJ : ∀ f, κ (algebraMap _ _ f) = ι (J f)) :
    κ = (sliceGaussFieldToCompletion ι hι).comp (gaussFieldToSliceGaussField J hJ) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (polyradiusTateAlgebra C' g ρ)) (RingHom.ext fun f => ?_)
  simp only [RingHom.comp_apply]
  rw [hκJ, gaussFieldToSliceGaussField_alg, sliceGaussFieldToCompletion_alg]

end maps

def latticeOverSliceGaussField : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CompleteSpace C']
    [IsAlgClosed C'] [CharZero C'] (g : ℕ) (r : ℝ), 0 < r → r < 1 → ∀ (c : C'), ‖c‖ = r →
    ∀ (n m : ℕ) [Fact (∀ i : Fin (g + 1), 0 < (fun _ : Fin (g + 1) => r) i)]
      [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]
      (X : gaussPointOperatorData (C' := C') (fun _ : Fin (g + 1) => r) n m),
    0 < X.ε0 → X.ε0 < 1 →
    ∀ (F₁ : Type) [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
      (j₁ : tateGaussField C' g (fun _ : Fin g => r) →+* F₁)
      (J : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r) →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
      (F' : Type) [NormedField F'] [IsUltrametricDist F'] [CompleteSpace F']
      (ι : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+* F'),
      (∀ x, ‖j₁ x‖ = ‖x‖) → DenseRange j₁ →
      (∀ (f : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r)) (k : ℕ)
        (hk : seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') k ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r)),
        coeff (Finsupp.single 0 k) (J f : MvPowerSeries (Fin 1) F₁) =
          j₁ (algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) ⟨_, hk⟩) *
            (j₁ (algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r))
              (tateConst (fun _ : Fin g => r) c))) ^ k) →
    ∀ (hJ : ∀ f : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r),
        polyradiusGaussNorm (fun _ => (1 : ℝ)) (J f : MvPowerSeries (Fin 1) F₁) =
          polyradiusGaussNorm (fun _ : Fin (g + 1) => r) (f : MvPowerSeries (Fin (g + 1)) C')),
      (∀ f : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)),
        ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁)) →
      (∀ (y : F') (ε : ℝ), 0 < ε → ∃ a b : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)),
        (∃ pa : MvPolynomial (Fin 1) F₁, (a : MvPowerSeries (Fin 1) F₁) = pa) ∧
        (∃ pb : MvPolynomial (Fin 1) F₁, (b : MvPowerSeries (Fin 1) F₁) = pb) ∧
        b ≠ 0 ∧ ‖y - ι a / ι b‖ < ε) →
    ∀ b A, X.IsStable b A → ∀ k, ∃ β : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)),
      polyradiusGaussNorm (fun _ => (1 : ℝ)) (β : MvPowerSeries (Fin 1) F₁) ≤ 1 ∧
      ‖gaussFieldToSliceGaussField J hJ (A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) -
        algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) β‖ ≤ X.ε0

theorem latticeOverSliceTate_of (hL2 : latticeOverSliceGaussField) : latticeOverSliceTate := by
  intro C' _ _ _ _ _ g r hr0 hr1 c hc n m _ _ X hε0 hε1 F₁ _ _ _ j₁ J F' _ _ _ ι κ hj hd hsl hJ hι hden
    hκ hκJ b A hst k
  obtain ⟨β, hβ1, hβ⟩ := hL2 C' g r hr0 hr1 c hc n m X hε0 hε1 F₁ j₁ J F' ι hj hd hsl hJ hι hden b A hst k
  refine ⟨β, hβ1, ?_⟩
  have he := eq_sliceGaussFieldToCompletion_comp (F' := F') (J := J) hJ ι hι κ hκJ
  calc ‖κ (A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) - ι β‖ =
      ‖sliceGaussFieldToCompletion ι hι (gaussFieldToSliceGaussField J hJ (A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r))) -
        sliceGaussFieldToCompletion ι hι (algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) β)‖ :=
        congrArg norm (congrArg₂ (· - ·) (RingHom.congr_fun he _) (sliceGaussFieldToCompletion_alg ι hι β).symm)
    _ = ‖sliceGaussFieldToCompletion ι hι (gaussFieldToSliceGaussField J hJ (A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) -
        algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) β)‖ := by
        rw [map_sub]
    _ = ‖gaussFieldToSliceGaussField J hJ (A.charpoly.coeff k : tateGaussField C' (g + 1) (fun _ : Fin (g + 1) => r)) -
        algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) β‖ :=
        sliceGaussFieldToCompletion_norm ι hι _
    _ ≤ X.ε0 := hβ

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
