import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.DerivationChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.Residues.RegularFormResidue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Characterisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LogarithmicResiduesDlog
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.TraceDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Additivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.CutoffIndependence

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.Res

theorem valuation_lt_one_iff_mem_and_inv_notMem₂ {F : Type} [Field F] (V : ValuationSubring F) (a : F) :
    V.valuation a < 1 ↔ a ∈ V ∧ (a ≠ 0 → a⁻¹ ∉ V) := by
  constructor
  · intro h
    refine ⟨(V.valuation_le_one_iff a).1 h.le, fun ha hinv => ?_⟩
    have h2 := (V.valuation_le_one_iff _).2 hinv
    rw [map_inv₀] at h2
    have hv : V.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
    have h3 : 1 ≤ V.valuation a := (inv_le_one₀ (zero_lt_iff.2 hv)).1 h2
    exact absurd h (not_lt.2 h3)
  · rintro ⟨h1, h2⟩
    rcases eq_or_ne a 0 with rfl | ha
    · rw [map_zero]; exact zero_lt_one
    · refine lt_of_le_of_ne ((V.valuation_le_one_iff a).2 h1) fun heq => h2 ha ?_
      rw [← V.valuation_le_one_iff, map_inv₀, heq, inv_one]

theorem valuation_le_valuation_iff_div_mem {F : Type} [Field F] (V : ValuationSubring F) (a t : F) (ht : t ≠ 0) :
    V.valuation a ≤ V.valuation t ↔ a / t ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀]
  have hv : V.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  exact (div_le_one₀ (zero_lt_iff.2 hv)).symm

theorem isUnif_map_algEquiv {k : Type} [Field k] [CharZero k]
    {F₁ : Type} [Field F₁] [Algebra k F₁] [Algebra (RatFunc k) F₁]
    [FiniteDimensional (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
    {F₂ : Type} [Field F₂] [Algebra k F₂] [Algebra (RatFunc k) F₂]
    [FiniteDimensional (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
    (e : F₁ ≃ₐ[k] F₂) (V₁ : Place k F₁) (V₂ : Place k F₂)
    (hmem : ∀ x, e x ∈ V₂.1 ↔ x ∈ V₁.1) {t : F₁} (ht : IsUnif V₁ t) : IsUnif V₂ (e t) := by
  obtain ⟨ht0, ht1, htm⟩ := ht
  have hlt : ∀ b, V₂.1.valuation (e b) < 1 ↔ V₁.1.valuation b < 1 := by
    intro b
    rw [valuation_lt_one_iff_mem_and_inv_notMem₂, valuation_lt_one_iff_mem_and_inv_notMem₂, ← map_inv₀, hmem, hmem, map_ne_zero_iff e e.injective]
  have het : e t ≠ 0 := (map_ne_zero_iff e e.injective).2 ht0
  refine ⟨het, (hlt t).2 ht1, fun a ha => ?_⟩
  obtain ⟨b, rfl⟩ := e.surjective a
  rw [valuation_le_valuation_iff_div_mem _ _ _ het, ← map_div₀, hmem, ← valuation_le_valuation_iff_div_mem _ _ _ ht0]
  exact htm b ((hlt b).1 ha)

theorem residueChangeOfVariable_holds : residueChangeOfVariable := by
  intro k _ _ _ F₁ _ _ _ _ _ F₂ _ _ _ _ _ e V₁ V₂ hV f
  set c := dx k F₂ (e (algebraMap (RatFunc k) F₁ RatFunc.X)) with hc
  have hch : ∀ g, dx k F₂ (e g) = e (dx k F₁ g) * c := fun g => presentationChainRule_holds k F₁ F₂ e g
  have hc0 : c ≠ 0 := by
    intro h
    obtain ⟨s, hs⟩ := exists_isUnif_thm V₂
    have h1 := hch (e.symm s)
    rw [AlgEquiv.apply_symm_apply, h, mul_zero] at h1
    exact dx_ne_zero_of_uniformiser V₂ hs h1
  have hmem : ∀ x, e x ∈ V₂.1 ↔ x ∈ V₁.1 := fun x => by rw [← hV]; exact Iff.rfl
  let φ : F₁ →ₗ[k] k :=
    { toFun := fun g => placeResidue V₂ (e g * c)
      map_add' := fun a b => by rw [map_add, add_mul, resF_add_eq]
      map_smul' := fun a g => by
        rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def, smul_mul_assoc,
          resF_smul_eq]; rfl }
  have hφ : ∀ g, φ g = placeResidue V₂ (e g * c) := fun g => rfl
  obtain ⟨t, ht⟩ := exists_isUnif_thm V₁
  have h1 : ∀ g : F₁, IsRegularAt V₁ g → φ g = 0 := by
    rintro g ⟨s, hs, hds, hg⟩
    rw [hφ]
    apply AbsoluteGrothendieck.ResiduesAndForms.P.Res.placeResidue_eq_zero_of_isRegularAt
    refine ⟨e s, isUnif_map_algEquiv e V₁ V₂ hmem hs, ?_, ?_⟩
    · rw [hch]
      exact mul_ne_zero ((map_ne_zero_iff e e.injective).2 hds) hc0
    · rw [hch, mul_div_mul_right _ _ hc0, ← map_div₀, hmem]
      exact hg
  have h2 : ∀ g : F₁, φ (dx k F₁ g) = 0 := by
    intro g
    rw [hφ, ← hch]
    exact resF_dx_eq_zero V₂ _
  have h3 : φ (dx k F₁ t / t) = 1 := by
    rw [hφ]
    have he : e (dx k F₁ t / t) * c = dx k F₂ (e t ^ (1 : ℤ) * 1) / (e t ^ (1 : ℤ) * 1) := by
      rw [zpow_one, mul_one, hch, map_div₀]
      ring
    rw [he, resF_dlog_uniformiser_zpow_mul_unit V₂ (isUnif_map_algEquiv e V₁ V₂ hmem ht) V₂.1.one_mem (map_one _) 1,
      Int.cast_one]
  exact ((eq_resF_of_regular_exact_dlog V₁ φ h1 h2 ht h3 f).symm.trans (hφ f))

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
