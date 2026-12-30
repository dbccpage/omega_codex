import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.FiniteVolumeStatement
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise ENNReal
noncomputable section
namespace ArtinGaloisProofs.CuspFormPositiveMass
open DworkFamily.St ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGaloisProofs.IdeleNormCharacters₂ Matrix NumberField.InfinitePlace.Completion IsDedekindDomain

set_option linter.unusedSectionVars false

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem absDet_eq_ideleNorm_det₂ (x : RamanujanSelberg.G k N) : ab x = nA (GeneralLinearGroup.det x) :=
  ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det x

theorem det_cont : Continuous (GeneralLinearGroup.det : RamanujanSelberg.G k N → (RamanujanSelberg.Ad k)ˣ) :=
  Matrix.GeneralLinearGroup.continuous_det

theorem ab_cont : Continuous (ab : RamanujanSelberg.G k N → ℝ) := by
  have e : (ab : RamanujanSelberg.G k N → ℝ) = fun x => nA (GeneralLinearGroup.det x) := funext absDet_eq_ideleNorm_det₂
  rw [e]
  exact continuous_ideleNorm₅.comp det_cont

theorem det_scalarMatrix_eq_pow (z : (RamanujanSelberg.Ad k)ˣ) : GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N) = z ^ N := by
  ext1
  rw [GeneralLinearGroup.val_det_apply, Units.val_pow_eq_pow_val]
  show (diagonal fun a : Fin N => if a.val < N then (z : RamanujanSelberg.Ad k) else 1).det = _
  simp

theorem exists_scal (hN : 0 < N) (c : ℝ) (hc : 0 < c) : ∃ z : (RamanujanSelberg.Ad k)ˣ, nA z ^ N = c := by
  set e : ℝ := ((2 * Fintype.card (InfinitePlace k) * N : ℕ) : ℝ) with he
  set t : ℝ := c ^ e⁻¹ with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hc _
  have hu : IsUnit (fun w : InfinitePlace k =>
      (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm (t : ℂ) : InfiniteAdeleRing k) :=
    Pi.isUnit_iff.2 fun w => (Complex.ofReal_ne_zero.2 ht0.ne').isUnit.map _
  refine ⟨MulEquiv.prodUnits.symm (hu.unit, 1), ?_⟩
  have h1 : nA (MulEquiv.prodUnits.symm (hu.unit, (1 : (FiniteAdeleRing (𝓞 k) k)ˣ)) : (RamanujanSelberg.Ad k)ˣ) =
      t ^ (2 * Fintype.card (InfinitePlace k)) := by
    have hf : fin (MulEquiv.prodUnits.symm (hu.unit, (1 : (FiniteAdeleRing (𝓞 k) k)ˣ)) : (RamanujanSelberg.Ad k)ˣ) = 1 :=
      Units.ext rfl
    change (∏ w : InfinitePlace k, _) * AutomorphicRepresentationsGL.abF (fin _) = _
    rw [hf, AutomorphicRepresentationsGL.finiteIdelicNorm_one, mul_one, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hw : InfinitePlace.IsComplex w := IsTotallyComplex.isComplex w
    rw [hw.mult_eq_two]
    congr 1
    show ‖(ringEquivComplexOfIsComplex hw).symm (t : ℂ)‖ = t
    rw [← (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _),
      ← ringEquivComplexOfIsComplex_apply hw, RingEquiv.apply_symm_apply, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]
  rw [h1, ← pow_mul, ht]
  refine Real.rpow_inv_natCast_pow hc.le ?_
  have := Fintype.card_pos (α := InfinitePlace k)
  positivity

theorem exists_point (hN : 0 < N) {φ : RamanujanSelberg.G k N → ℂ} (h : RamanujanSelberg.IsCuspForm φ) :
    ∃ x, φ x ≠ 0 ∧ 1 < ab x ∧ ab x < 2 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h.ne
  have h0 : 0 < ab x₀ := by rw [absDet_eq_ideleNorm_det₂]; exact ideleNorm_pos₄ _
  obtain ⟨z, hz⟩ := exists_scal (k := k) hN (3 / 2 / ab x₀) (by positivity)
  refine ⟨RamanujanSelberg.blockScalarDiagonal N z * x₀, fun hzero => hx₀ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := h.cen z⁻¹
    have e : (RamanujanSelberg.blockScalarDiagonal N z⁻¹ : RamanujanSelberg.G k N) * RamanujanSelberg.blockScalarDiagonal N z = 1 := by
      ext1
      show (diagonal fun a : Fin N => if a.val < N then ((z⁻¹ : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k) else 1) *
        (diagonal fun a : Fin N => if a.val < N then (z : RamanujanSelberg.Ad k) else 1) = 1
      simp
    have := hc (RamanujanSelberg.blockScalarDiagonal N z * x₀)
    rw [← mul_assoc, e, one_mul, hzero, mul_zero] at this
    simpa using this
  · have : ab (RamanujanSelberg.blockScalarDiagonal N z * x₀) = 3 / 2 := by
      rw [absDet_eq_ideleNorm_det₂, map_mul, ideleNorm_mul₅, det_scalarMatrix_eq_pow]
      have hp : ∀ m : ℕ, nA (z ^ m) = nA z ^ m := fun m => by
        induction m with
        | zero => rw [pow_zero, pow_zero, ideleNorm_one₄]
        | succ m ih => rw [pow_succ, pow_succ, ideleNorm_mul₅, ih]
      rw [hp, hz, ← absDet_eq_ideleNorm_det₂]
      field_simp
    rw [this]; norm_num

theorem petersson_self_ne_zero₂ (g : GlobalChoices k) (hN : 0 < N) {φ : RamanujanSelberg.G k N → ℂ} (h : RamanujanSelberg.IsCuspForm φ)
    (hV : (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤) : peterssonProduct g φ φ ≠ 0 := by
  haveI := (g.Z N).h
  haveI : BorelSpace (RamanujanSelberg.G k N) := ⟨rfl⟩
  haveI : Countable (RationalGeneralLinear k N) := ArtinGaloisProofs.MeanTestUnfolding.countable_GQ
  haveI : SMulInvariantMeasure (RationalGeneralLinear k N) (RamanujanSelberg.G k N) (g.Z N).μ :=
    ⟨fun c s _ => measure_preimage_mul (g.Z N).μ c.1 s⟩
  intro hp
  have hint : IntegrableOn (fun x => Complex.normSq (φ x)) ((g.Z N).D ∩ determinantSlab₂) (g.Z N).μ := by
    obtain ⟨C, hC⟩ := h.bdd
    refine Measure.integrableOn_of_bounded (M := C * C) hV.ne
      (Complex.continuous_normSq.comp h.cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq, sq]
    exact mul_le_mul (hC x) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  have h0 : ∫ x in (g.Z N).D ∩ determinantSlab₂, Complex.normSq (φ x) ∂(g.Z N).μ = 0 := by
    unfold peterssonProduct at hp
    simp only [Complex.mul_conj] at hp
    rw [integral_complex_ofReal] at hp
    exact_mod_cast hp
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => Complex.normSq_nonneg (φ x)) hint).1 h0
  set U : Set (RamanujanSelberg.G k N) := {x | φ x ≠ 0 ∧ 1 < ab x ∧ ab x < 2} with hU
  have hUo : IsOpen U :=
    (isOpen_ne_fun h.cont continuous_const).inter
      ((isOpen_lt continuous_const ab_cont).inter (isOpen_lt ab_cont continuous_const))
  have hUinv : ∀ γ : RationalGeneralLinear k N, γ • U = U := by
    have key : ∀ (γ : RationalGeneralLinear k N) x, γ.1 * x ∈ U ↔ x ∈ U := by
      rintro ⟨γ, hγ⟩ x
      simp only [hU, Set.mem_setOf_eq, ArtinGaloisProofs.MeanTestUnfolding.absDet_rational_mul k N γ hγ]
      obtain ⟨γ', rfl⟩ := hγ
      rw [h.inv]
    intro γ
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact key γ⁻¹ x
  have hsub : U ⊆ determinantSlab₂ := fun x hx => ⟨hx.2.1.le, hx.2.2.le⟩
  have hz : (g.Z N).μ (U ∩ (g.Z N).D) = 0 := by
    rw [← nonpos_iff_eq_zero]
    calc (g.Z N).μ (U ∩ (g.Z N).D) ≤ ((g.Z N).μ.restrict ((g.Z N).D ∩ determinantSlab₂)) U :=
          le_trans (measure_mono (t := U ∩ ((g.Z N).D ∩ determinantSlab₂)) fun x hx => ⟨hx.1, hx.2, hsub hx.1⟩)
            (Measure.le_restrict_apply _ _)
      _ ≤ ((g.Z N).μ.restrict ((g.Z N).D ∩ determinantSlab₂)) {x | Complex.normSq (φ x) ≠ 0} :=
          measure_mono fun x hx => fun h' => hx.1 (Complex.normSq_eq_zero.1 h')
      _ = 0 := ae_iff.1 hae
  obtain ⟨x, hx⟩ := exists_point hN h
  exact (hUo.measure_pos (g.Z N).μ ⟨x, hx⟩).ne' ((g.Z N).fd.measure_zero_of_invariant U hUinv hz)

end ArtinGaloisProofs.CuspFormPositiveMass

theorem ArtinGalois.AutomorphicHeckeAnalysis.PtR2.peterssonNormNeZero_holds : ArtinGalois.AutomorphicHeckeAnalysis.PtR2.PeterssonNormNeZero := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PtR2.PeterssonNormNeZero
  intro hF k _ _ g N φ hN h
  exact ArtinGaloisProofs.CuspFormPositiveMass.petersson_self_ne_zero₂ g hN h (hF k g N)
