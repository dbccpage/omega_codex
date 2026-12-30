import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.ProductFormula
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix Complex IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem cpt_det (w : RamanujanSelberg.Pl K) (a : FiniteAdelicGeneralLinear₂ K N) : (ArtinGalois.Z.cpt w a).val.det = (a.val.det) w := by
  have h := RingHom.map_det (RestrictedProduct.evalRingHom (fun u : RamanujanSelberg.Pl K => u.adicCompletion K) w) a.val
  exact h.symm

theorem norm_unit_one {w : RamanujanSelberg.Pl K} {y : w.adicCompletion K} (h : y ∈ w.adicCompletionIntegers K)
    (hu : IsUnit (⟨y, h⟩ : w.adicCompletionIntegers K)) : ‖y‖ = 1 := by
  have e := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 hu
  exact le_antisymm (Valued.toNormedField.norm_le_one_iff.2 e.le) (Valued.toNormedField.one_le_norm_iff.2 e.ge)

theorem finite_mulSupport_norm_det_cpt (a : FiniteAdelicGeneralLinear₂ K N) : (Function.mulSupport fun w : RamanujanSelberg.Pl K => ‖(ArtinGalois.Z.cpt w a).val.det‖).Finite := by
  have hu : IsUnit a.val.det := (Matrix.isUnit_iff_isUnit_det _).mp a.isUnit
  have h := (RestrictedProduct.eventually_isUnit_of_isUnit hu).2
  refine (Filter.eventually_cofinite.1 h).subset fun w hw => ?_
  rintro ⟨h1, h2⟩
  apply hw
  simp only [cpt_det]
  exact norm_unit_one h1 h2

theorem adelicDet_mul₃ (a b : FiniteAdelicGeneralLinear₂ K N) : Setup.adet (a * b) = Setup.adet a * Setup.adet b := by
  unfold Setup.adet
  simp only [map_mul, Units.val_mul, det_mul, norm_mul]
  exact finprod_mul_distrib (finite_mulSupport_norm_det_cpt a) (finite_mulSupport_norm_det_cpt b)

theorem adet_eq_one_of_isCompact {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (hU : IsCompact (U : Set (FiniteAdelicGeneralLinear₂ K N))) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ U) :
    Setup.adet u = 1 := by
  unfold Setup.adet
  have key : ∀ w : RamanujanSelberg.Pl K, ‖(ArtinGalois.Z.cpt w u).val.det‖ = 1 := by
    intro w
    set f : FiniteAdelicGeneralLinear₂ K N → ℝ := fun a => ‖(ArtinGalois.Z.cpt w a).val.det‖ with hf
    have hmul : ∀ a b, f (a * b) = f a * f b := fun a b => by simp [hf, det_mul]
    have hone : f 1 = 1 := by simp [hf]
    have hcont : Continuous f := by
      have h1 : Continuous fun a : FiniteAdelicGeneralLinear₂ K N => (a.val.det : FiniteAdeles₈ K) := Units.continuous_val.matrix_det
      have h2 : Continuous fun x : FiniteAdeles₈ K => x w := RestrictedProduct.continuous_eval w
      have e : f = fun a : FiniteAdelicGeneralLinear₂ K N => ‖(a.val.det : FiniteAdeles₈ K) w‖ := funext fun a => by simp only [hf, cpt_det]
      rw [e]
      exact continuous_norm.comp (h2.comp h1)
    obtain ⟨C, hC⟩ := hU.exists_bound_of_continuousOn hcont.continuousOn
    have hpos : ∀ a, 0 < f a := fun a => by
      simp only [hf]
      exact norm_pos_iff.2 ((Matrix.isUnit_iff_isUnit_det _).mp (ArtinGalois.Z.cpt w a).isUnit).ne_zero
    have norms_le_uniformBound : ∀ a ∈ U, ¬ 1 < f a := by
      intro a ha h1
      have hpow : ∀ n : ℕ, f (a ^ n) = f a ^ n := by
        intro n
        induction n with
        | zero => simp [hone]
        | succ n ih => rw [pow_succ, hmul, ih, pow_succ]
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h1
      have := hC (a ^ n) (U.pow_mem ha n)
      rw [Real.norm_eq_abs, abs_of_pos (hpos _), hpow n] at this
      linarith
    have h1 := norms_le_uniformBound u hu
    have h2 := norms_le_uniformBound u⁻¹ (U.inv_mem hu)
    have hinv : f u * f u⁻¹ = 1 := by rw [← hmul, mul_inv_cancel, hone]
    have hp := hpos u
    have hp' := hpos u⁻¹
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply h2
      by_contra hle
      push Not at hle
      nlinarith
    · exact h1 hgt
  rw [finprod_congr key, finprod_one]

theorem det_component_diagonal_embedding (w : RamanujanSelberg.Pl K) (g : GL (Fin N) K) :
    (ArtinGalois.Z.cpt w (iK K N g)).val.det = algebraMap K (w.adicCompletion K) g.val.det := by
  rw [cpt_det]
  change ((g.val.map (algebraMap K (FiniteAdeles₈ K))).det) w = _
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

end

theorem adelicDetProductFormula_holds : AdelicDetProductFormula := by
  intro K _ _ N X g c
  obtain ⟨u, huU, hue⟩ := out_smul X g c
  have hd : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  rw [hue, adelicDet_mul₃, adelicDet_mul₃, adet_eq_one_of_isCompact X.cptU huU, mul_one]
  have hI : Setup.adet (iK K N g) = ∏ᶠ v : RamanujanSelberg.Pl K, ‖algebraMap K (v.adicCompletion K) g.val.det‖ := by
    unfold Setup.adet
    exact finprod_congr fun w => by rw [det_component_diagonal_embedding]
  rw [hI, ← mul_assoc, prod_formula_phi X hd, one_mul]

theorem det_modulus_invariant : ModulusRationalInvariant := mInv_of_adetInv adelicDetProductFormula_holds

theorem stokes_quotient_of_top_invariance (hT : TopInv) (hC : Cpt) : StY :=
  stokes_quotient_of_split hT (rad_holds det_modulus_invariant) hC

end ArtinGaloisProofs.SlabStokes
