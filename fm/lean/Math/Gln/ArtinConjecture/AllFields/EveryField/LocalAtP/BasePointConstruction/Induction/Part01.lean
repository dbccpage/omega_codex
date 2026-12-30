import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.Height
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.Ring
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.Part02
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem step1 (s : Seeds D) {a n : ℕ} (f : Fin (n + 1) → R0 O n) (hf : ∀ x, MvPowerSeries.constantCoeff (f x) = 0 ∧ f x ≠ 0)
    (T : Finset D.K.Prime) (hT : ∀ w ∈ T, ¬ Wild w) (hTa : ∀ w ∈ T, w.place.prime s.F' ⊆ D.all.set)
    (γ : D.K.Prime → 𝔾 p → ℤ_[p])
    (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v)) (det : (Matrix.of fun v w : T => γ v.1 (tau w.1)).det ≠ 0)
    (e : D.K.Prime → Fin (n + 1) → R0 O n) (he0 : ∀ w ∈ T, ∀ i, MvPowerSeries.constantCoeff (e w i) = 0)
    (he : ∀ w ∈ T, ∀ x, chr O (kindOf s (a + x.1) (tau w)) (f x) =
      1 + ∑ i, e w i * (chr O (kindOf s (a + x.1) (frob w)) (f x) - 1) ^ i.1) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra (FirstStepSeriesRing O n T) R) (𝔮 : Ideal R) (_ : 𝔮.IsPrime)
      (σ : R →+* PowerSeries (ResidueField O)),
      IsCNL R ∧ Function.Injective ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) ∧
      (∀ w ∈ T, ∀ x, algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x (tau w)) =
        1 + ∑ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C (e w i)) * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x (frob w)) - 1) ^ i.1) ∧
      (∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ η : Fin (n + 1) → R,
        (∀ i, ¬ IsUnit (η i)) ∧ ∀ x,
        algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x (tau w')) = 1 + ∑ i, η i * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x (frob w')) - 1) ^ i.1) ∧
      IsDiscreteValuationRing (Localization.AtPrime 𝔮) ∧
      𝔮.comap ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) = ⊥ ∧
      (∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ 𝔮) ∧
      IsLocalHom σ ∧ Function.Surjective σ ∧ σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X none)) = PowerSeries.X ∧
      (∀ xv, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X (some xv))) = 0) ∧
      ∀ z : R0 O n, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C z)) = PowerSeries.C (MvPowerSeries.constantCoeff z) := by
  classical
  have := isCNL_RY (O := O) n T
  have := charP_residueField_firstStepSeriesRing (O := O) (p := p) n T
  have := perfectField_residueField_firstStepSeriesRing (O := O) (p := p) n T
  have := ker_constantCoeff_isPrime (O := O) n T
  have := ker_residueSubstHom_isPrime (O := O) n T
  have hIq : Ideal.span ((Finset.univ.image (inertiaFrobeniusEquation s a n f T γ e) : Finset (FirstStepSeriesRing O n T)) : Set (FirstStepSeriesRing O n T)) ≤
      RingHom.ker (MvPowerSeries.constantCoeff (R := R0 O n) (σ := Option (Fin (n + 1) × T))) := by
    refine Ideal.span_le.2 fun z hz => ?_
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
    obtain ⟨xw, rfl⟩ := hz
    exact equation_mem_ker_constantCoeff s f hf T hT γ hγ det e he0 he xw
  have hcard : (((Finset.univ.image (inertiaFrobeniusEquation s a n f T γ e) : Finset (FirstStepSeriesRing O n T))).card + 1 : ℕ∞) ≤
      (RingHom.ker (MvPowerSeries.constantCoeff (R := R0 O n) (σ := Option (Fin (n + 1) × T)))).height := by
    refine le_trans ?_ (card_option_le_height_ker_constantCoeff (O := O) n T)
    have h1 : (Finset.univ.image (inertiaFrobeniusEquation s a n f T γ e)).card ≤ Fintype.card (Fin (n + 1) × T) :=
      Finset.card_image_le.trans (by simp)
    rw [Fintype.card_option]
    exact_mod_cast Nat.succ_le_succ h1
  have hm0 : (Finset.univ.image fun i : Fin (n + 1) => (MvPowerSeries.C (MvPowerSeries.X i) : FirstStepSeriesRing O n T)).card ≤ n + 1 :=
    Finset.card_image_le.trans (by simp)
  have hm0J : ((Finset.univ.image fun i : Fin (n + 1) => (MvPowerSeries.C (MvPowerSeries.X i) : FirstStepSeriesRing O n T)) : Set (FirstStepSeriesRing O n T)) ⊆
      RingHom.ker (residueSubstHom O n T) := by
    intro z hz
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
    obtain ⟨i, rfl⟩ := hz
    rw [SetLike.mem_coe, RingHom.mem_ker, residueSubstHom_C]
    simp
  have hqJ : ¬ RingHom.ker (MvPowerSeries.constantCoeff (R := R0 O n) (σ := Option (Fin (n + 1) × T))) ≤
      RingHom.ker (residueSubstHom O n T) := by
    intro hle
    have h1 : (MvPowerSeries.X none : FirstStepSeriesRing O n T) ∈
        RingHom.ker (MvPowerSeries.constantCoeff (R := R0 O n) (σ := Option (Fin (n + 1) × T))) := by
      simp [RingHom.mem_ker]
    have h2 := hle h1
    rw [RingHom.mem_ker, residueSubstHom_X_none] at h2
    exact PowerSeries.X_ne_zero h2
  obtain ⟨R, _, _, _, 𝔮, _, σ, hR, hker, hkq, h𝔮, hdvr, hσl, hσs, hσψ, hloc⟩ :=
    exists_domain_prime_ringHom p _ (RingHom.ker (residueSubstHom O n T)) _ (n + 1) hIq hcard (ringKrullDim_quotient_ker_constantCoeff (O := O) n T)
      (ringKrullDim_quotient_equations_le s f hf T hT γ hγ det e he0) _ hm0 hm0J (ker_residueSubstHom_le_radical s f hf T hT γ hγ det e he0)
      (eq_ker_residueSubstHom_or_eq_maximalIdeal (O := O) n T) hqJ (residueSubstHom O n T) (residueSubstHom_surjective n T) rfl
  have heqs : ∀ w ∈ T, ∀ x, algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x (tau w)) =
      1 + ∑ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C (e w i)) *
        (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x (frob w)) - 1) ^ i.1 := by
    intro w hw x
    have hm : inertiaFrobeniusEquation s a n f T γ e (x, ⟨w, hw⟩) ∈ RingHom.ker (algebraMap (FirstStepSeriesRing O n T) R) :=
      hker (Ideal.subset_span (by simp))
    rw [RingHom.mem_ker, inertiaFrobeniusEquation, map_sub, sub_eq_zero] at hm
    simpa [map_add, map_sum, map_mul, map_pow, map_sub, map_one] using hm
  have hψ : ∀ z, σ (algebraMap (FirstStepSeriesRing O n T) R z) = residueSubstHom O n T z := fun z => congrArg (fun φ : FirstStepSeriesRing O n T →+* _ => φ z) hσψ
  refine ⟨R, inferInstance, inferInstance, inferInstance, 𝔮, inferInstance, σ, hR, ?_, heqs, ?_, hdvr, ?_, ?_, hσl, hσs,
    ?_, ?_, ?_⟩
  · intro z₁ z₂ h
    have h1 : (MvPowerSeries.C (z₁ - z₂) : FirstStepSeriesRing O n T) ∈ RingHom.ker (algebraMap (FirstStepSeriesRing O n T) R) := by
      rw [RingHom.mem_ker, map_sub, map_sub]
      exact sub_eq_zero.2 h
    have h2 := hkq h1
    rw [RingHom.mem_ker, MvPowerSeries.constantCoeff_C] at h2
    exact sub_eq_zero.1 h2
  · intro w' hw' hex
    exact exists_nonunit_chart_deformedCharacter_tau s f hf T hT γ hγ det e he0 hTa heqs w' hw' hex
  · rw [← Ideal.comap_comap, h𝔮]
    ext z
    simp [RingHom.mem_ker, MvPowerSeries.constantCoeff_C]
  · intro i
    have h1 : (MvPowerSeries.X i : FirstStepSeriesRing O n T) ∈
        RingHom.ker (MvPowerSeries.constantCoeff (R := R0 O n) (σ := Option (Fin (n + 1) × T))) := by
      simp [RingHom.mem_ker]
    rw [← h𝔮] at h1
    exact h1
  · rw [hψ, residueSubstHom_X_none]
  · intro xv
    rw [hψ, residueSubstHom_X_some]
  · intro z
    rw [hψ, residueSubstHom_C]


end ArtinAllFieldsProofs.GrowthAtP
