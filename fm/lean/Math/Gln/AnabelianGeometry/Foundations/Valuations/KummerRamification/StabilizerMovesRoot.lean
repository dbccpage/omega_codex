import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.RootsOfUnityConstant
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.DistinctValues
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.KummerStep
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.TransitivityOnPlaces

noncomputable section
namespace PadicSections
namespace G
open B

section Gen
variable {K₀ M₀ : Type} [Field K₀] [Field M₀] [Algebra K₀ M₀]

theorem aRes5H5_adj (E : IntermediateField K₀ M₀) (y : M₀) :
    IntermediateField.adjoin K₀ ((E : Set M₀) ∪ {y}) ≤
      (IntermediateField.adjoin E {y}).restrictScalars K₀ := by
  rw [IntermediateField.adjoin_le_iff]
  rintro b (hb | hb)
  · exact (IntermediateField.mem_restrictScalars K₀).2
      (IntermediateField.adjoin.range_algebraMap_subset E {y} ⟨⟨b, hb⟩, rfl⟩)
  · rw [Set.mem_singleton_iff] at hb
    rw [hb]
    exact (IntermediateField.mem_restrictScalars K₀).2 (IntermediateField.mem_adjoin_simple_self E y)

theorem aRes5H5_keep (E : IntermediateField K₀ M₀) (U : ValuationSubring M₀) {l : ℕ} (hl : l.Prime)
    {y : M₀} {f : E} (hy : y ^ l = (f : M₀)) {γ : ValuationSubring.ValueGroup U} (hγ0 : γ ≠ 0)
    (hγ1 : γ < 1) (hc : ∀ c : E, c ≠ 0 → ∃ n : ℤ, U.valuation (c : M₀) = γ ^ n) {m : ℤ}
    (hm : U.valuation y ^ l = γ ^ m) (hlm : ¬ (l : ℤ) ∣ m) (σ : M₀ ≃ₐ[K₀] M₀)
    (hσ : ∀ c : E, σ (c : M₀) = c) {ζ : M₀} (hσy : σ y = ζ * y) (hζ : U.valuation ζ = 1)
    (a : M₀) (ha : a ∈ IntermediateField.adjoin K₀ ((E : Set M₀) ∪ {y})) : σ a ∈ U ↔ a ∈ U := by
  have ha' : a ∈ IntermediateField.adjoin E {y} := aRes5H5_adj E y ha
  have := aRes5H4_inv (L := E) U.valuation hl hy hγ0 hγ1 hc hm hlm σ.toRingHom hσ hσy hζ ha'
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff]
  exact this

end Gen

section Ram
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}

theorem aRes5H5_fix {H : Subgroup (Gal ka K l)} {g : Gal ka K l} (hg : g ∈ H ⊓ Delta ka K l)
    (c : FixedFieldInfDelta H) : g (c : M ka K l) = c :=
  (IntermediateField.mem_fixedField_iff _ _).1 c.2 g hg

theorem aRes5H5_ne_zero {F : Type} [Field F] {V : ValuationSubring F} (hV : V ≠ ⊤) {f : F} {m : ℤ}
    (h : HasOrderAtValuationSubring V f m) : f ≠ 0 := by
  rintro rfl
  obtain ⟨t, -, htm, hv⟩ := h
  rw [map_zero] at hv
  exact zpow_ne_zero m (aRes5H1_unif_ne hV htm) hv.symm

theorem aRes5H5_main (hl : l.Prime) (hlk : (l : ka) ≠ 0) (hK : IsFunField ka K)
    (H : Subgroup (Gal ka K l)) (hH : IsOpenSub H) {ζ : M ka K l} (hζ : IsPrimitiveRoot ζ l)
    (Vt : ValuationSubring (M ka K l)) (hVt : Vt ≠ ⊤) (f : FixedFieldInfDelta H) (y : M ka K l)
    (hy : y ^ l = (f : M ka K l)) (m : ℤ) (hm : HasOrderAtValuationSubring (restrictValuationSubring (FixedFieldInfDelta H) Vt) f m)
    (hlm : ¬ (l : ℤ) ∣ m) : ∃ g ∈ H ⊓ Delta ka K l, galoisImageValuationSubring g Vt = Vt ∧ g y ≠ y := by
  letI := FixedFieldConstantsAlgebra H
  obtain ⟨hac, hF, hk⟩ := aRes5H2_lev ka K l hK H hH
  have hx : restrictValuationSubring (FixedFieldInfDelta H) Vt ≠ ⊤ := fun h => hVt (((tResLeaf ka K l hK H hH).1 Vt).1 h)
  have hf0 : f ≠ 0 := aRes5H5_ne_zero hx hm
  obtain ⟨t, ht1, htm, hvf⟩ := hm
  have ht0 : t ≠ 0 := by
    intro h0; apply aRes5H1_unif_ne hx htm; rw [h0, map_zero]
  have hord : ∀ c : FixedFieldInfDelta H, c ≠ 0 → ∃ n : ℤ,
      (restrictValuationSubring (FixedFieldInfDelta H) Vt).valuation c = (restrictValuationSubring (FixedFieldInfDelta H) Vt).valuation t ^ n := by
    intro c hc
    obtain ⟨n, hn⟩ := aRes5H2_ord hF hk ⟨restrictValuationSubring (FixedFieldInfDelta H) Vt, hx⟩ hc
    exact ⟨n, aRes5H1_ord_of ht1 htm hn⟩
  have hnot : ¬ ∃ c : FixedFieldInfDelta H, c ^ l = f := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; apply hf0; rw [← hc, zero_pow hl.ne_zero]
    obtain ⟨n, hn⟩ := hord c hc0
    have h1 : (restrictValuationSubring (FixedFieldInfDelta H) Vt).valuation t ^ m = (restrictValuationSubring (FixedFieldInfDelta H) Vt).valuation t ^ (n * l) := by
      rw [← hvf, ← hc, map_pow, hn, ← zpow_natCast, ← zpow_mul]
    have := zpow_injective_of_lt_one (aRes5H1_unif_ne hx htm) ht1 h1
    exact hlm ⟨n, by rw [this, mul_comm]⟩
  obtain ⟨hSo, hSeq, hta⟩ := tStepLeaf ka K l hl hlk hK H hH y f hy hnot
  obtain ⟨ta, hta1, hta2⟩ := hta ζ hζ
  have hy0 : y ≠ 0 := by
    rintro rfl; apply hf0; apply Subtype.ext
    rw [← hy, zero_pow hl.ne_zero]; rfl
  set γ := Vt.valuation (t : M ka K l) with hγ
  have hγ0 : γ ≠ 0 := (Valuation.ne_zero_iff _).2 (by simpa using ht0)
  have hγ1 : γ < 1 := (aRes5H1_lt (FixedFieldInfDelta H) Vt t).1 ht1
  have hc : ∀ c : FixedFieldInfDelta H, c ≠ 0 → ∃ n : ℤ, Vt.valuation (algebraMap (FixedFieldInfDelta H) (M ka K l) c) = γ ^ n := by
    intro c hc
    obtain ⟨n, hn⟩ := hord c hc
    exact ⟨n, aRes5H1_val (FixedFieldInfDelta H) Vt ht0 hn⟩
  have hmv : Vt.valuation y ^ l = γ ^ m := by
    rw [← map_pow, hy]; exact aRes5H1_val (FixedFieldInfDelta H) Vt ht0 hvf
  have hζv : Vt.valuation ζ = 1 := by
    have h1 : ζ ∈ AkM ka K l := aRes5H2_root_const hl hlk ζ hζ.pow_eq_one
    have h2 := aRes5H2_const_val Vt ⟨ζ, h1⟩ (by
      intro h0; apply hζ.ne_zero hl.ne_zero; simpa using congrArg Subtype.val h0)
    simpa using h2
  have hσ : ∀ c : FixedFieldInfDelta H, ta.toRingHom (algebraMap (FixedFieldInfDelta H) (M ka K l) c) =
      algebraMap (FixedFieldInfDelta H) (M ka K l) c := fun c => aRes5H5_fix hta1 c
  have hkeep : ∀ a : M ka K l, a ∈ FixedFieldInfDelta (stabIn H y) → (ta a ∈ Vt ↔ a ∈ Vt) := by
    intro a ha
    rw [hSeq] at ha
    exact aRes5H5_keep (FixedFieldInfDelta H) Vt hl hy hγ0 hγ1 hc hmv hlm ta (fun c => aRes5H5_fix hta1 c)
      hta2 hζv a ha
  have hinv : ∀ (g : Gal ka K l) (z : M ka K l), g (g⁻¹ z) = z := fun g z => by
    rw [AlgEquiv.aut_inv]; exact g.apply_symm_apply z
  have hg0 : ta⁻¹ ∈ H ⊓ Delta ka K l := inv_mem hta1
  have heq : restrictValuationSubring (FixedFieldInfDelta (stabIn H y)) Vt = restrictValuationSubring (FixedFieldInfDelta (stabIn H y)) (galoisImageValuationSubring ta⁻¹ Vt) := by
    ext a
    rw [aRes5H1_mem_restrictValuationSubring, aRes5H1_mem_restrictValuationSubring, aRes5H1_mem_galoisImageValuationSubring]
    have e1 : (ta⁻¹).symm (a : M ka K l) = ta a := by rw [AlgEquiv.aut_inv, AlgEquiv.symm_symm]
    rw [e1]
    exact (hkeep a a.2).symm
  obtain ⟨h, hh, hhV⟩ := tTransLeaf ka K l hK (stabIn H y) hSo Vt (galoisImageValuationSubring ta⁻¹ Vt) heq
  have hhS := Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hh).1
  have hhy : h y = y := by
    have := (MulAction.mem_stabilizer_iff).1 hhS.2
    rwa [AlgEquiv.smul_def] at this
  have hh' : h ∈ H ⊓ Delta ka K l := Subgroup.mem_inf.2 ⟨hhS.1, (Subgroup.mem_inf.1 hh).2⟩
  refine ⟨h⁻¹ * ta⁻¹, mul_mem (inv_mem hh') hg0, ?_, ?_⟩
  · rw [aRes5H1_galoisImageValuationSubring_mul, ← hhV, ← aRes5H1_galoisImageValuationSubring_mul, inv_mul_cancel, aRes5H1_galoisImageValuationSubring_one]
  · intro hgy
    rw [AlgEquiv.mul_apply] at hgy
    have h1 : ta⁻¹ y = y := by
      have := congrArg h hgy
      rwa [hinv, hhy] at this
    have h2 : ta y = y := by
      have := congrArg ta h1
      rw [hinv] at this
      exact this.symm
    rw [hta2] at h2
    have h3 : (ζ - 1) * y = 0 := by rw [sub_mul, h2, one_mul, sub_self]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hζ.ne_one hl.one_lt (sub_eq_zero.1 h4)
    · exact hy0 h4

end Ram

end G
end PadicSections
end
