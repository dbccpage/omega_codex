import Gln.ArtinConjecture.GaloisFields.TraceFormula.GeometricSide.TotalMassBound
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology Complex MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.GeometricSideMeanSymmetry
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem split_of (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) {κ : ℕ} {Os : ℝ}
    (Tw : Tower2 k) (hN : Tw.N = 2 * n + 1) (S : Sys T Tw n gc g κ Os) (c : Consts) (hAx : (base T).toPlaces.HasBoundedNormMultiplicity)
    (hA3 : (W0 T Tw n gc).A3 c) (m : ∀ i, Mem Tw i → ℂ)
    (hspec : ∀ i μ, IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 =
      ∑ᶠ τ : Mem Tw i, m i τ * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2)
    (horb : ∀ i μ, IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 =
      (∫ x, mon T Tw n gc i μ x ∂(W0 T Tw n gc).μK) + ∑ r ∈ Finset.Icc 1 n, GeometricRankTerm g _ r (S.Φ i μ))
    (s : ArtinGalois.PW.Fam Tw → ((W0 T Tw n gc).K → ℂ) →ₗ[ℂ] (((places k).P →₀ ℕ) →₀ ℂ)) (Oc Cc : ℝ)
    (hs : ∀ i l, 1 ≤ l → ∀ f ∈ (W0 T Tw n gc).LenK i l,
      (∀ μ ∈ (s i f).support, IsSupportedOffS T Tw n gc μ ∧ (len μ : ℝ) ≤ l) ∧ f = (s i f).sum (fun μ c => c • mon T Tw n gc i μ) ∧
      (s i f).sum (fun _ c => ‖c‖) ≤ Cc * l ^ Oc * (W0 T Tw n gc).integralLpNorm 2 f)
    (O' M₀ : ℝ) (hM₀ : 0 ≤ M₀)
    (hlam : ∀ M, M₀ < M → M < 2 * M₀ → ∃ C : ℝ, ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ r ∈ Finset.Icc 1 n,
      ∃ Λ : ConfigurationMeasure k, IsLam g _ r (S.Φ i μ) M Λ ∧
        HasSum (fun c : Cf (base T) r => ((c.1.val.factorial : ℂ))⁻¹ * ∫ t, Λ.d c.2.1 t ∂Λ.ν c.2.1) (GeometricRankTerm g _ r (S.Φ i μ)) ∧
        ∑' c : Cf (base T) r, Λ.ν c.2.1 Set.univ ≤
          ENNReal.ofReal (C * (Tw.X i.1 * len μ) ^ O' * (len μ * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ))) ^ M)) :
    (∀ O ≥ max O' 0 + max Oc 0, Split T gc (⟨m, fun i r f => (s i f).sum (fun μ c => c * GeometricRankTerm g _ r (S.Φ i μ))⟩ : GeometricSideData Tw n) O M₀) ∧
      EIn T Tw n gc g S (⟨m, fun i r f => (s i f).sum (fun μ c => c * GeometricRankTerm g _ r (S.Φ i μ))⟩ : GeometricSideData Tw n) := by
  obtain ⟨hprob, hP⟩ := apPoly _ c _ hAx hA3
  have hmono1 := (ArtinGalois.MeanValueTheory.mono_holds _ hAx)
  have hlen1 : ∀ μ : (places k).P →₀ ℕ, (1 : ℝ) ≤ len μ := fun μ => by
    exact_mod_cast ((hmono1.2.2.2.1 μ 0).2.1)
  have hmem : ∀ i μ, IsSupportedOffS T Tw n gc μ → mon T Tw n gc i μ ∈ (W0 T Tw n gc).LenK i (len μ) := fun i μ h =>
    Submodule.subset_span ⟨μ, h, le_rfl, rfl⟩
  have hint : ∀ i μ, IsSupportedOffS T Tw n gc μ → Integrable (mon T Tw n gc i μ) (W0 T Tw n gc).μK := fun i μ h => by
    obtain ⟨hm, ⟨B, hB⟩, -⟩ := (hP i).2.2.2.1 _ _ (hmem i μ h)
    exact (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ hB)
  refine ⟨fun O hO => ⟨fun i l f hf => ?_, fun M h1 h2 => ?_⟩, fun i r l f hf => ?_⟩
  ·
    have hf' : f ∈ (W0 T Tw n gc).LenK i (max l 1) := (hP i).1 (le_max_left _ _) hf
    obtain ⟨hsupp, hfe, -⟩ := hs i (max l 1) (le_max_right _ _) f hf'
    set a := s i f with ha
    have hL : ∑ τ : (W0 T Tw n gc).Mem i, m i τ * f ((W0 T Tw n gc).ev i τ).2 =
        ∑ μ ∈ a.support, a μ * ∑ τ : (W0 T Tw n gc).Mem i, m i τ * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2 := by
      conv_lhs => rw [hfe]
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun τ _ => by ring
    have hR : ∫ x, f x ∂(W0 T Tw n gc).μK = ∑ μ ∈ a.support, a μ * ∫ x, mon T Tw n gc i μ x ∂(W0 T Tw n gc).μK := by
      conv_lhs => rw [hfe]
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_finset_sum _ fun μ hμ => (hint i μ (hsupp μ hμ).1).const_mul _]
      exact Finset.sum_congr rfl fun μ _ => integral_const_mul _ _
    rw [hL, hR]
    have hE : ∀ r, (fun i r f => (s i f).sum (fun μ c => c * GeometricRankTerm g _ r (S.Φ i μ)) : _ → ℕ → _ → ℂ) i r f =
        ∑ μ ∈ a.support, a μ * GeometricRankTerm g _ r (S.Φ i μ) := fun r => rfl
    simp only [hE]
    rw [Finset.sum_comm (s := Finset.Icc 1 n), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [← finsum_eq_sum_of_fintype]
    exact (congrArg (fun x => a μ * x) ((hspec i μ (hsupp μ hμ).1).symm.trans (horb i μ (hsupp μ hμ).1))).trans
      (by rw [mul_add, Finset.mul_sum])
  · obtain ⟨C, hC⟩ := hlam M h1 h2
    have hM : 0 ≤ M := by linarith
    refine ⟨|C| * |Cc|, fun i l hl f hf r hr => ?_⟩
    obtain ⟨hsupp, hfe, hcf⟩ := hs i l hl f hf
    set a := s i f with ha
    have hT1 := T_one Tw i.1
    have hX1 : 1 ≤ (W0 T Tw n gc).X i := one_le_pow₀ hT1
    have hXe : Tw.X i.1 = (W0 T Tw n gc).X i := by
      show Tw.T i.1 ^ Tw.N = Tw.T i.1 ^ (2 * n + 1); rw [hN]
    have hNe : (((W0 T Tw n gc).N : ℕ) : ℝ) = 2 * n + 1 := by
      show ((2 * n + 1 : ℕ) : ℝ) = _; push_cast; ring
    set u := Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ)) with hu
    have hu0 : 0 ≤ u := Real.rpow_nonneg (le_trans zero_le_one hT1) _
    rw [show (W0 T Tw n gc).T i ^ (-((r : ℝ) * (((W0 T Tw n gc).N : ℝ) - r))) = u by rw [hNe]; rfl]
    set Q := (W0 T Tw n gc).X i * l with hQ
    have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hX1 hl
    have hlu : 0 ≤ (l * u) ^ M := Real.rpow_nonneg (mul_nonneg (by linarith) hu0) M
    have hb : ∀ μ ∈ a.support, ‖GeometricRankTerm g _ r (S.Φ i μ)‖ ≤ |C| * (Q ^ max O' 0 * (l * u) ^ M) := by
      intro μ hμ
      obtain ⟨Λ, -, hsum, hν⟩ := hC i μ (hsupp μ hμ).1 r hr
      have h := norm_le_of_total_mass_le T r Λ _ hsum _ hν
      have hl1 := hlen1 μ
      have hXl : 1 ≤ (W0 T Tw n gc).X i * len μ := one_le_mul_of_one_le_of_one_le hX1 hl1
      have hA : (Tw.X i.1 * len μ) ^ O' ≤ Q ^ max O' 0 := by
        rw [hXe]
        exact (Real.rpow_le_rpow_of_exponent_le hXl (le_max_left _ _)).trans
          (Real.rpow_le_rpow (by linarith) (mul_le_mul_of_nonneg_left (hsupp μ hμ).2 (by linarith))
            (le_max_right _ _))
      have hB : ((len μ : ℝ) * u) ^ M ≤ (l * u) ^ M :=
        Real.rpow_le_rpow (mul_nonneg (by linarith) hu0) (mul_le_mul_of_nonneg_right (hsupp μ hμ).2 hu0) hM
      have hA0 : 0 ≤ (Tw.X i.1 * len μ) ^ O' := by rw [hXe]; exact Real.rpow_nonneg (by linarith) _
      have hB0 : 0 ≤ ((len μ : ℝ) * u) ^ M := Real.rpow_nonneg (mul_nonneg (by linarith) hu0) _
      have hP0 : 0 ≤ (Tw.X i.1 * len μ) ^ O' * ((len μ : ℝ) * u) ^ M := mul_nonneg hA0 hB0
      calc ‖GeometricRankTerm g _ r (S.Φ i μ)‖ ≤ max (C * ((Tw.X i.1 * len μ) ^ O' * ((len μ : ℝ) * u) ^ M)) 0 := by
            rw [← mul_assoc]; exact h
        _ ≤ |C| * ((Tw.X i.1 * len μ) ^ O' * ((len μ : ℝ) * u) ^ M) :=
            max_le (mul_le_mul_of_nonneg_right (le_abs_self C) hP0) (mul_nonneg (abs_nonneg _) hP0)
        _ ≤ |C| * (Q ^ max O' 0 * (l * u) ^ M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hA hB hB0 (Real.rpow_nonneg (by linarith) _)) (abs_nonneg C)
    have hnrm : 0 ≤ (W0 T Tw n gc).integralLpNorm 2 f :=
      Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
    have hE : ‖(s i f).sum (fun μ c => c * GeometricRankTerm g _ r (S.Φ i μ))‖ ≤
        (∑ μ ∈ a.support, ‖a μ‖) * (|C| * (Q ^ max O' 0 * (l * u) ^ M)) := by
      simp only [Finsupp.sum]
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ hμ => ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb μ hμ) (norm_nonneg _)
    have hcf' : ∑ μ ∈ a.support, ‖a μ‖ ≤ Cc * l ^ Oc * (W0 T Tw n gc).integralLpNorm 2 f := hcf
    have hQ0 : 0 ≤ Q := by linarith
    have hl1 : Cc * l ^ Oc * (W0 T Tw n gc).integralLpNorm 2 f ≤ |Cc| * Q ^ max Oc 0 * (W0 T Tw n gc).integralLpNorm 2 f := by
      apply mul_le_mul_of_nonneg_right _ hnrm
      calc Cc * l ^ Oc ≤ |Cc| * l ^ Oc := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)
        _ ≤ |Cc| * Q ^ max Oc 0 := mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow_of_exponent_le hl (le_max_left _ _)).trans
              (Real.rpow_le_rpow (by linarith) (le_mul_of_one_le_left (by linarith) hX1) (le_max_right _ _)))
            (abs_nonneg _)
    have hQO : Q ^ max O' 0 * Q ^ max Oc 0 ≤ Q ^ O := by
      rw [← Real.rpow_add (by linarith)]; exact Real.rpow_le_rpow_of_exponent_le hQ1 hO
    have hq1 : 0 ≤ Q ^ max O' 0 := Real.rpow_nonneg hQ0 _
    have hq2 : 0 ≤ Q ^ max Oc 0 := Real.rpow_nonneg hQ0 _
    show ‖(s i f).sum (fun μ c => c * GeometricRankTerm g _ r (S.Φ i μ))‖ ≤ _
    calc _ ≤ (∑ μ ∈ a.support, ‖a μ‖) * (|C| * (Q ^ max O' 0 * (l * u) ^ M)) := hE
      _ ≤ (|Cc| * Q ^ max Oc 0 * (W0 T Tw n gc).integralLpNorm 2 f) * (|C| * (Q ^ max O' 0 * (l * u) ^ M)) :=
          mul_le_mul_of_nonneg_right (hcf'.trans hl1) (mul_nonneg (abs_nonneg _) (mul_nonneg hq1 hlu))
      _ = |C| * |Cc| * (Q ^ max O' 0 * Q ^ max Oc 0) * (l * u) ^ M * (W0 T Tw n gc).integralLpNorm 2 f := by ring
      _ ≤ |C| * |Cc| * Q ^ O * (l * u) ^ M * (W0 T Tw n gc).integralLpNorm 2 f := by
          apply mul_le_mul_of_nonneg_right _ hnrm
          apply mul_le_mul_of_nonneg_right _ hlu
          exact mul_le_mul_of_nonneg_left hQO (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · have hf' := (hP i).1 (le_max_left l 1) hf
    obtain ⟨hsupp, hfe, -⟩ := hs i _ (le_max_right _ _) f hf'
    exact ⟨s i f, fun μ h => (hsupp μ h).1, hfe, rfl⟩

end ArtinGaloisProofs.GeometricSideMeanSymmetry
