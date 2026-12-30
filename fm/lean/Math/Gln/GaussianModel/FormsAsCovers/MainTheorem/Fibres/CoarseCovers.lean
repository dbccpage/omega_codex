import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.CoverTower

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open GaussianFoundations FormsAsCovers.Close MeasureTheory

variable {F : Type} [Field F] [NumberField F] {Y Z : Flow} {R : Recurrence F} {Fr : Ideles.DegOne F → Z} (p : Motives.Onto Z Y) {Ψ : Y → ℝ} {g : Z → ℝ}

theorem compact_preimage {K : Set Y} (k : IsCompact K) : IsCompact (p.hom ⁻¹' K) :=
  ((k.image (Z.continuous_real.comp Y.continuous_pos)).mul Z.isCompact_ker).of_isClosed_subset (k.isClosed.preimage p.hom.2) fun z m =>
    ⟨_, ⟨_, m, rfl⟩, (Z.real (Z.pos z))⁻¹ * z, by simp, by simp [p.pos_hom]⟩

theorem compact_comp (k : HasCompactSupport Ψ) : HasCompactSupport (Ψ ∘ p.hom) := .intro (compact_preimage p k) fun _ => image_eq_zero_of_notMem_tsupport

theorem holds_mean {K : Subgroup Z} [CompactSpace K] (μ : Measure K) [IsFiniteMeasure μ] (h : R.Holds Fr g) : R.Holds Fr fun z => ∫ k, g (z * k.1) ∂μ := by
  have cont : Continuous fun x : Z × K => g (x.1 * x.2) := h.1.comp (continuous_fst.mul continuous_snd.subtype_val)
  refine ⟨by simpa using continuous_parametric_integral_of_continuous (μ := μ) (f := fun z k => g (z * k.1)) cont isCompact_univ, h.2.mono fun v e θ c σ => ?_⟩
  have int (z : Z) : Integrable (fun k : K => (g (z * k) : ℂ)) μ :=
    (Complex.continuous_ofReal.comp (h.1.comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [Polynomial.sum, ← integral_complex_ofReal, ← integral_const_mul] at e ⊢
  rw [← integral_finsetSum _ fun j _ => (int (θ ^ j * σ)).const_mul _]
  exact integral_eq_zero_of_ae (.of_forall fun k => by simpa only [mul_assoc] using! e θ c (σ * k))

theorem exists_ratio : ∃ c : ℝ, ∀ ⦃Ψ : Y → ℝ⦄, Continuous Ψ → HasCompactSupport Ψ → ∫ z, Ψ (p.hom z) = c * ∫ y, Ψ y := by
  have : (volume.map p.hom).IsHaarMeasure := volume.isHaarMeasure_map p.hom.1 p.hom.2 p.surjective
    (Filter.hasBasis_cocompact.tendsto_right_iff.2 fun _ k => (compact_preimage p k).compl_mem_cocompact)
  exact ⟨(volume.map p.hom).haarScalarFactor volume, fun Ψ c k => (integral_map p.hom.continuous.aemeasurable c.aestronglyMeasurable).symm.trans
    ((Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport (volume.map p.hom) volume c k).trans (integral_smul_nnreal_measure ..))⟩

theorem exists_mean (h : R.Holds Fr g) : ∃ f, R.Holds (p.hom ∘ Fr) f ∧
    ∀ ⦃Ψ⦄, Continuous Ψ → HasCompactSupport Ψ → ∫ z, Ψ (p.hom z) * g z = ∫ z, Ψ (p.hom z) * f (p.hom z) := by
  obtain ⟨K, mem⟩ : ∃ K : Subgroup Z, ∀ z, z ∈ K ↔ p.hom z = 1 := ⟨p.hom.1.ker, fun _ => .rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 (show IsCompact (K : Set Z) by
    rw [show (K : Set Z) = p.hom ⁻¹' {1} from Set.ext mem]; exact compact_preimage p isCompact_singleton)
  obtain ⟨μ, _, _⟩ : ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant := ⟨Measure.haarMeasure ⊤, ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩, inferInstance⟩
  obtain ⟨f, eq⟩ := (Function.factorsThrough_iff (f := p.hom) fun z => ∫ k, g (z * k.1) ∂μ).1 fun a b e => by
    simpa [mul_assoc] using integral_mul_left_eq_self (μ := μ) (fun k => g (b * k.1)) ⟨b⁻¹ * a, by simp [mem, e]⟩
  refine ⟨f, (holds_onto R p.surjective).1 (by rw [← eq]; exact holds_mean μ h), fun Ψ c k => ?_⟩
  have both : HasCompactSupport fun x : Z × K => Ψ (p.hom x.1) * g (x.1 * x.2) :=
    .intro ((compact_preimage p k).prod isCompact_univ) fun x m => by simp [image_eq_zero_of_notMem_tsupport (f := Ψ) (x := p.hom x.1) fun i => m ⟨i, trivial⟩]
  have each (k : K) : ∫ z, Ψ (p.hom z) * g (z * k) = ∫ z, Ψ (p.hom z) * g z := by
    simpa [(mem k).1 k.2] using integral_mul_right_eq_self (μ := volume) (fun z => Ψ (p.hom z) * g z) k.1
  have swap : ∫ z, ∫ k : K, Ψ (p.hom z) * g (z * k.1) ∂μ = ∫ k : K, (∫ z, Ψ (p.hom z) * g (z * k.1)) ∂μ := by
    apply integral_integral_swap_of_hasCompactSupport _ both
    have := h.1; have := map_continuous p.hom
    unfold Function.uncurry; fun_prop
  simp only [each, integral_const_mul, integral_const, probReal_univ, one_smul, congrFun eq] at swap
  exact swap.symm

end FormsAsCovers.Summit.Fibres
