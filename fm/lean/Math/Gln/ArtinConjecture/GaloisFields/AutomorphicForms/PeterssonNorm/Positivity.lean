import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonNorm.CuspFormSpan
set_option autoImplicit false
open NumberField MeasureTheory Filter
open scoped Classical ComplexConjugate Pointwise ENNReal
noncomputable section
namespace ArtinGaloisProofs.PeterssonPositivity
open DworkFamily.St ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGaloisProofs.IdeleNormCharacters₂ Matrix

set_option linter.unusedSectionVars false

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem exists_point (hN : 0 < N) {φ : RamanujanSelberg.G k N → ℂ} (h0 : φ ≠ 0)
    (descentField1 : ∀ z : (RamanujanSelberg.Ad k)ˣ, ∃ c : ℂ, ∀ x, φ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * φ x) :
    ∃ x, φ x ≠ 0 ∧ 1 < ab x ∧ ab x < 2 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have hpos : 0 < ab x₀ := by rw [ArtinGaloisProofs.CuspFormPositiveMass.absDet_eq_ideleNorm_det₂]; exact ideleNorm_pos₄ _
  obtain ⟨z, hz⟩ := ArtinGaloisProofs.CuspFormPositiveMass.exists_scal (k := k) hN (3 / 2 / ab x₀) (by positivity)
  refine ⟨RamanujanSelberg.blockScalarDiagonal N z * x₀, fun hzero => hx₀ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := descentField1 z⁻¹
    have e : (RamanujanSelberg.blockScalarDiagonal N z⁻¹ : RamanujanSelberg.G k N) * RamanujanSelberg.blockScalarDiagonal N z = 1 := by
      ext1
      show (diagonal fun a : Fin N => if a.val < N then ((z⁻¹ : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k) else 1) *
        (diagonal fun a : Fin N => if a.val < N then (z : RamanujanSelberg.Ad k) else 1) = 1
      simp
    have := hc (RamanujanSelberg.blockScalarDiagonal N z * x₀)
    rw [← mul_assoc, e, one_mul, hzero, mul_zero] at this
    simpa using this
  · have : ab (RamanujanSelberg.blockScalarDiagonal N z * x₀) = 3 / 2 := by
      rw [ArtinGaloisProofs.CuspFormPositiveMass.absDet_eq_ideleNorm_det₂, map_mul, ideleNorm_mul₅, ArtinGaloisProofs.CuspFormPositiveMass.det_scalarMatrix_eq_pow]
      have hp : ∀ m : ℕ, nA (z ^ m) = nA z ^ m := fun m => by
        induction m with
        | zero => rw [pow_zero, pow_zero, ideleNorm_one₄]
        | succ m ih => rw [pow_succ, pow_succ, ideleNorm_mul₅, ih]
      rw [hp, hz, ← ArtinGaloisProofs.CuspFormPositiveMass.absDet_eq_ideleNorm_det₂]
      field_simp
    rw [this]; norm_num

theorem petersson_self_ne_zero (g : GlobalChoices k) (hN : 0 < N) {φ : RamanujanSelberg.G k N → ℂ} (h : Good φ) (h0 : φ ≠ 0)
    (descentField1 : ∀ z : (RamanujanSelberg.Ad k)ˣ, ∃ c : ℂ, ∀ x, φ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * φ x)
    (hV : (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤) : peterssonProduct g φ φ ≠ 0 := by
  have := (g.Z N).h
  have : BorelSpace (RamanujanSelberg.G k N) := ⟨rfl⟩
  have : Countable (RationalGeneralLinear k N) := ArtinGaloisProofs.MeanTestUnfolding.countable_GQ
  have : SMulInvariantMeasure (RationalGeneralLinear k N) (RamanujanSelberg.G k N) (g.Z N).μ :=
    ⟨fun c s _ => measure_preimage_mul (g.Z N).μ c.1 s⟩
  intro hp
  have hint : IntegrableOn (fun x => Complex.normSq (φ x)) ((g.Z N).D ∩ determinantSlab₂) (g.Z N).μ := by
    obtain ⟨C, hC⟩ := h.bdd
    refine Measure.integrableOn_of_bounded (M := C * C) hV.ne
      (Complex.continuous_normSq.comp h.cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq, sq]
    exact mul_le_mul (hC x) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  have hz0 : ∫ x in (g.Z N).D ∩ determinantSlab₂, Complex.normSq (φ x) ∂(g.Z N).μ = 0 := by
    unfold peterssonProduct at hp
    simp only [Complex.mul_conj] at hp
    rw [integral_complex_ofReal] at hp
    exact_mod_cast hp
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => Complex.normSq_nonneg (φ x)) hint).1 hz0
  set U : Set (RamanujanSelberg.G k N) := {x | φ x ≠ 0 ∧ 1 < ab x ∧ ab x < 2} with hU
  have hUo : IsOpen U :=
    (isOpen_ne_fun h.cont continuous_const).inter
      ((isOpen_lt continuous_const ArtinGaloisProofs.CuspFormPositiveMass.ab_cont).inter
        (isOpen_lt ArtinGaloisProofs.CuspFormPositiveMass.ab_cont continuous_const))
  have hUinv : ∀ γ : RationalGeneralLinear k N, γ • U = U := by
    have key : ∀ (γ : RationalGeneralLinear k N) x, γ.1 * x ∈ U ↔ x ∈ U := by
      rintro ⟨γ, hγ⟩ x
      simp only [hU, Set.mem_ofPred_eq, ArtinGaloisProofs.MeanTestUnfolding.absDet_rational_mul k N γ hγ]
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
  obtain ⟨x, hx⟩ := exists_point hN h0 descentField1
  exact (hUo.measure_pos (g.Z N).μ ⟨x, hx⟩).ne' ((g.Z N).fd.measure_zero_of_invariant U hUinv hz)

theorem vec_zero (hF : ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB) {g : GlobalChoices k} {Tw : ArtinGalois.FieldTowers.Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw}
    {τ : ArtinGalois.PW.Mem Tw i} {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ} (hφ : ArtinGalois.AutomorphicHeckeAnalysis.Mz.IsVectorOfMember τ φ) (hp : peterssonProduct g φ φ = 0) : φ = 0 := by
  by_contra h0
  obtain ⟨f, -, hf⟩ := hφ
  exact petersson_self_ne_zero g (Nat.succ_pos _) (good_of_mem hf) h0 (cen_of_mem hf h0) (hF k g _) hp

end ArtinGaloisProofs.PeterssonPositivity

theorem ArtinGalois.AutomorphicHeckeAnalysis.PiB.peterssonNormDefinite_holds₂ : ArtinGalois.AutomorphicHeckeAnalysis.PiB.PeterssonNormDefinite := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PiB.PeterssonNormDefinite ArtinGalois.SliceCentralCharacter.ForallGlobalChoices ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro hF _
  intros
  intro _ _ _ _ _ _ _ _ _ hφ hp
  exact ArtinGaloisProofs.PeterssonPositivity.vec_zero hF hφ hp
