import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

private theorem cc_root {Ω : Type} [Field Ω] (φ : Ω →+* ℂ) {z : Ω} (hz : IsOfFinOrder z) : φ z⁻¹ = starRingEnd ℂ (φ z) := by
  rw [map_inv₀]
  exact Complex.inv_eq_conj (φ.toMonoidHom.isOfFinOrder hz).norm_eq_one

theorem thCC : IntermediateFieldCocycleProperty := by
  intro K Ω _ _ _ _ _ F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
  refine ⟨fun [_] [_] => ?_, fun c ζ hc hζ => ?_, fun c ε hc hε => ?_⟩
  · obtain ⟨φ₀⟩ : Nonempty (Ω →+* ℂ) := inferInstance
    have : IsGalois ℚ Ω := {}
    have : IsGalois K Ω := {}
    obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ₀ ((starRingEnd ℂ).comp φ₀) (Subsingleton.elim _ _)
    let c : Ω ≃+* Ω := σ.symm.toRingEquiv
    have h0 : ∀ z, φ₀ (c z) = starRingEnd ℂ (φ₀ z) := fun z => RingHom.congr_fun hσ z
    have h1 : ∀ z, c (c z) = z := fun z => φ₀.injective (by rw [h0, h0, Complex.conj_conj])
    have h2 : ∀ z : F, c z = IsCMField.complexConj F z := fun z => φ₀.injective (by
      rw [h0]; exact (IsCMField.complexEmbedding_complexConj F (φ₀.comp (algebraMap F Ω)) z).symm)
    have h3 : ∀ (φ : Ω →+* ℂ), ∀ z ∈ F, φ (c z) = starRingEnd ℂ (φ z) := fun φ z hz => by
      rw [h2 ⟨z, hz⟩]; exact IsCMField.complexEmbedding_complexConj F (φ.comp (algebraMap F Ω)) ⟨z, hz⟩
    have h4 : ∀ z : Ω, IsOfFinOrder z → c z = z⁻¹ := fun z hz => φ₀.injective (by rw [h0, cc_root φ₀ hz])
    refine ⟨c, ⟨h1, fun z hz => ?_, h3, h4⟩, h1, fun z hz => ?_, fun φ z hz => h3 φ z ((bot_le : ⊥ ≤ F) hz), h4⟩
    · rw [h2 ⟨z, hz⟩]; exact Subtype.prop _
    · have hz' := (InfiniteGalois.mem_bot_iff_fixed z).1 hz
      refine (InfiniteGalois.mem_bot_iff_fixed _).2 fun f => φ₀.injective ?_
      have := h3 (φ₀.comp (f : Ω →+* Ω)) z ((bot_le : ⊥ ≤ F) hz)
      rw [h0, ← congrArg φ₀ (hz' f)]
      exact this
  · obtain ⟨h1, h2, h3, h4⟩ := hc
    let S : Subfield Ω := (F ⊔ IntermediateField.adjoin K {ζ}).toSubfield.comap (c : Ω →+* Ω) ⊓
      ⨅ φ : Ω →+* ℂ, RingHom.eqLocusField (φ.comp (c : Ω →+* Ω)) ((starRingEnd ℂ).comp φ)
    have hS : ∀ z, z ∈ S ↔ c z ∈ F ⊔ IntermediateField.adjoin K {ζ} ∧ ∀ φ : Ω →+* ℂ, φ (c z) = starRingEnd ℂ (φ z) := fun z => by
      rw [Subfield.mem_inf, Subfield.mem_iInf]; rfl
    have hF : ∀ z ∈ F, z ∈ S := fun z hz => (hS z).2 ⟨(le_sup_left : F ≤ _) (h2 z hz), fun φ => h3 φ z hz⟩
    have hle : F ⊔ IntermediateField.adjoin K {ζ} ≤ S.toIntermediateField fun x => hF _ (F.algebraMap_mem x) := by
      refine sup_le hF (IntermediateField.adjoin_simple_le_iff.2 ((hS ζ).2 ?_))
      rw [h4 ζ hζ]
      exact ⟨inv_mem ((le_sup_right : _ ≤ F ⊔ _) (IntermediateField.mem_adjoin_simple_self K ζ)), fun φ => cc_root φ hζ⟩
    exact ⟨h1, fun z hz => ((hS z).1 (hle hz)).1, fun φ z hz => ((hS z).1 (hle hz)).2 φ, h4⟩
  · have hne : ((ε : 𝓞 Ω) : Ω) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ε.ne_zero
    have hi : IsIntegral ℤ (c ((ε : 𝓞 Ω) : Ω) / ((ε : 𝓞 Ω) : Ω)) := by
      have : ((ε : 𝓞 Ω) : Ω)⁻¹ = ((ε⁻¹ : (𝓞 Ω)ˣ) : 𝓞 Ω) := by
        apply inv_eq_of_mul_eq_one_right
        exact congrArg (algebraMap (𝓞 Ω) Ω) ε.mul_inv
      rw [div_eq_mul_inv, this]
      exact (map_isIntegral_int (c : Ω →+* Ω) (RingOfIntegers.isIntegral_coe _)).mul (RingOfIntegers.isIntegral_coe _)
    have hn : ∀ φ : Ω →+* ℂ, ‖φ (c ((ε : 𝓞 Ω) : Ω) / ((ε : 𝓞 Ω) : Ω))‖ = 1 := fun φ => by
      rw [map_div₀, hc.2.2.1 φ _ hε, norm_div, Complex.norm_conj, div_self (by simpa using hne)]
    generalize c ((ε : 𝓞 Ω) : Ω) / ((ε : 𝓞 Ω) : Ω) = η at hi hn
    let L := IntermediateField.adjoin K {η}
    have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral η)
    have : NumberField L := NumberField.of_module_finite K L
    let x : L := ⟨η, IntermediateField.mem_adjoin_simple_self K η⟩
    obtain ⟨n, hn0, h⟩ := Embeddings.pow_eq_one_of_norm_eq_one L ℂ (x := x)
      ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap L Ω).injective).1 hi) fun φ => by
        rw [← ComplexEmbedding.lift_algebraMap_apply Ω φ x]; exact hn _
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn0, congrArg Subtype.val h⟩
end ProPGrothendieck.MeasureValuedCocycles
