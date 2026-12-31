import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.ComplexMeasureCombination
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureMeasurability

theorem assemble {X Y : Type} [MeasurableSpace X] (Adm : (Y → ℂ) → Prop) (s : Set (Y → ℂ)) (hs : s.Countable)
    (Q : X → Prop) (Rep : (Y → ℂ) → Measure X → (X → ℂ) → Prop)
    (hsA : ∀ e ∈ s, Adm e) (hspan : ∀ h, Adm h → h ∈ Submodule.span ℂ s)
    (hex : ∀ e ∈ s, ∃ ν d, Rep e ν d ∧ IsFiniteMeasure ν ∧ Measurable d ∧ (∀ x, ‖d x‖ ≤ 1) ∧ ∀ᵐ x ∂ν, Q x)
    (hlin : ∀ h, Adm h → ∀ (ι : Type) (u : Finset ι) (e : ι → Y → ℂ) (a : ι → ℂ), (∀ i ∈ u, e i ∈ s) →
      h = ∑ i ∈ u, a i • e i → ∀ (νf : ι → Measure X) (df : ι → X → ℂ),
      (∀ i ∈ u, Rep (e i) (νf i) (df i) ∧ IsFiniteMeasure (νf i) ∧ Measurable (df i) ∧ ∀ x, ‖df i x‖ ≤ 1) →
      ∀ ν d, Rep h ν d → ∀ F : X → ℂ, Measurable F → (∃ M, ∀ x, ‖F x‖ ≤ M) →
        ∫ x, F x * d x ∂ν = ∑ i ∈ u, a i * ∫ x, F x * df i x ∂νf i) :
    ∃ (ν₀ : Measure X) (K : X → (Y → ℂ) →ₗ[ℂ] ℂ), IsFiniteMeasure ν₀ ∧
      (∀ h, Adm h → Measurable fun x => K x h) ∧ (∀ᵐ x ∂ν₀, Q x) ∧
      ∀ h, Adm h → ∀ ν d, Rep h ν d → Integrable (fun x => K x h) ν₀ ∧
        ∀ F : X → ℂ, Measurable F → (∃ M, ∀ x, ‖F x‖ ≤ M) → ∫ x, F x * d x ∂ν = ∫ x, F x * K x h ∂ν₀ := by
  have : Countable s := hs.to_subtype
  choose νs ds hRep hfin hdm hd1 hQ using fun e : s => hex e.1 e.2
  obtain ⟨ν₀, hν₀, hac, hae⟩ := dom νs
  let f : s → X → ℂ := fun e x => ((νs e).rnDeriv ν₀ x).toReal • ds e x
  have hfm : ∀ e, Measurable (f e) := fun e =>
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.smul (hdm e))
  have hdint : ∀ e, Integrable (ds e) (νs e) := fun e =>
    (integrable_const (1:ℝ)).mono' (hdm e).aestronglyMeasurable (Filter.Eventually.of_forall fun x => hd1 e x)
  have hfi : ∀ e, Integrable (f e) ν₀ := fun e => (integrable_rnDeriv_smul_iff (hac e)).2 (hdint e)
  have hfF : ∀ e (F : X → ℂ), Measurable F → (∃ M, ∀ x, ‖F x‖ ≤ M) →
      ∫ x, F x * f e x ∂ν₀ = ∫ x, F x * ds e x ∂νs e := fun e F hF ⟨M, hM⟩ => by
    have : (fun x => F x * f e x) = fun x => ((νs e).rnDeriv ν₀ x).toReal • (F x * ds e x) := funext fun x => by
      simp only [f, Complex.real_smul]; ring
    rw [this, integral_rnDeriv_smul (hac e)]
  obtain ⟨t, hts, hspt, hli⟩ := exists_linearIndependent ℂ s
  let v : t → (Y → ℂ) := Subtype.val
  have hli' : LinearIndependent ℂ v := hli
  let bt := Module.Basis.span hli'
  have hrange : Set.range v = t := Subtype.range_coe
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Submodule.span ℂ (Set.range v)).subtype
    (Submodule.ker_subtype _)
  let g : t → X → ℂ := fun e => f ⟨e.1, hts e.2⟩
  let K : X → (Y → ℂ) →ₗ[ℂ] ℂ := fun x => (bt.constr ℂ fun e => g e x) ∘ₗ π
  have hmemt : ∀ h, Adm h → h ∈ Submodule.span ℂ (Set.range v) := fun h hh => by
    rw [hrange, hspt]; exact hspan h hh
  have hK : ∀ h (hh : Adm h) x, K x h =
      ∑ e ∈ (bt.repr ⟨h, hmemt h hh⟩).support, bt.repr ⟨h, hmemt h hh⟩ e * g e x := fun h hh x => by
    have : π h = ⟨h, hmemt h hh⟩ := by
      have := LinearMap.congr_fun hπ ⟨h, hmemt h hh⟩; simpa using this
    simp only [K, LinearMap.comp_apply, this, Module.Basis.constr_apply, smul_eq_mul]
    rfl
  have hsum : ∀ h (hh : Adm h), h = ∑ e ∈ (bt.repr ⟨h, hmemt h hh⟩).support, bt.repr ⟨h, hmemt h hh⟩ e • v e :=
    fun h hh => by
      have := congrArg Subtype.val (bt.linearCombination_repr ⟨h, hmemt h hh⟩)
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at this
      exact this.symm.trans (Finset.sum_congr rfl fun e _ => by rw [Submodule.coe_smul, Module.Basis.span_apply])
  refine ⟨ν₀, K, hν₀, fun h hh => ?_, hae Q hQ, fun h hh ν d hR => ⟨?_, fun F hF hFb => ?_⟩⟩
  · simp_rw [hK h hh]
    exact Finset.measurable_sum _ fun e _ => measurable_const.mul (hfm _)
  · simp_rw [hK h hh]
    exact integrable_finsetSum _ fun e _ => (hfi _).const_mul _
  · rw [hlin h hh t _ v _ (fun e _ => hts e.2) (hsum h hh) (fun e => νs ⟨e.1, hts e.2⟩) (fun e => ds ⟨e.1, hts e.2⟩)
      (fun e _ => ⟨hRep ⟨e.1, hts e.2⟩, hfin _, hdm _, hd1 _⟩) ν d hR F hF hFb]
    simp_rw [hK h hh, Finset.mul_sum]
    rw [integral_finsetSum _ fun e _ => ?_]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [show (fun x => F x * (bt.repr ⟨h, hmemt h hh⟩ e * g e x)) =
        fun x => bt.repr ⟨h, hmemt h hh⟩ e * (F x * g e x) from funext fun x => by ring,
        integral_const_mul, hfF _ F hF hFb]
    · obtain ⟨M, hM⟩ := hFb
      exact ((hfi _).bdd_mul hF.aestronglyMeasurable (Filter.Eventually.of_forall hM)).const_mul _ |>.congr
        (Filter.Eventually.of_forall fun x => by ring)

end ArtinGaloisProofs.SpectralMeasureMeasurability
