import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.UniformiserDenominators

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open RamifiedWittVectors

theorem exists_uniformizer_pow_valuation_le {p : ℕ} [Fact p.Prime] {ka K : Type} [Field ka] [Finite ka] [Field K] [CharP K p]
    [Algebra ka K] (hK : B.IsFunField ka K) (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤)
    (F : IntermediateField K (HE.Cl K)) (hF : FiniteDimensional K F) {u : HE.Cl K}
    (hu : IsUniformiserOfSubfield F.toSubfield w u) {b : HE.Cl K} (hbw : b ∈ w) (hb0 : b ≠ 0) :
    ∃ n : ℕ, w.valuation u ^ n ≤ w.valuation b := by
  let L : IntermediateField K (HE.Cl K) := F ⊔ IntermediateField.adjoin K {b}
  have : FiniteDimensional K (IntermediateField.adjoin K {b}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral b)
  have hL : FiniteDimensional K L := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨t, ht⟩ := exists_uniformizer_of_finiteDimensional hK w hw L hL
  have huL : u ∈ L.toSubfield := (le_sup_left : F ≤ L) hu.1
  have hbL : b ∈ L.toSubfield :=
    (le_sup_right : IntermediateField.adjoin K {b} ≤ L) (IntermediateField.mem_adjoin_simple_self K b)
  obtain ⟨e, he⟩ := ht.2.2.2 u huL hu.2.1
  obtain ⟨m, hm⟩ := ht.2.2.2 b hbL hb0
  have ht0 : w.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht.2.1
  have he1 : 1 ≤ e := by
    by_contra hlt
    have h1 := UniformiserDigits.zpow_le_zpow_of_lt_one_of_le₂ ht0 ht.2.2.1 (a := e) (b := 0) (by omega)
    rw [zpow_zero, ← he] at h1
    exact absurd (lt_of_lt_of_le hu.2.2.1 h1) (lt_irrefl _)
  have hm0 : 0 ≤ m := by
    by_contra hlt
    have h1 := UniformiserDigits.zlt ht0 ht.2.2.1 (a := m) (b := 0) (by omega)
    rw [zpow_zero, ← hm] at h1
    exact absurd ((w.valuation_le_one_iff b).2 hbw) (not_le.2 h1)
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  refine ⟨k, ?_⟩
  rw [hm, he, ← zpow_natCast, ← zpow_mul]
  exact UniformiserDigits.zpow_le_zpow_of_lt_one_of_le₂ ht0 ht.2.2.1 (by nlinarith)

theorem constants_unramified {p : ℕ} [Fact p.Prime] {ka K : Type} [Field ka] [Finite ka] [Field K] [CharP K p]
    [CharP (HE.Cl K) p] [Algebra ka K] (hK : B.IsFunField ka K) (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤)
    (F : IntermediateField K (HE.Cl K)) (hF : FiniteDimensional K F)
    (hres : ∀ x ∈ w, ∃ c ∈ HE.kSet (K := K) p, w.valuation (x - c) < 1) (u : HE.Cl K)
    (hu : IsUniformiserOfSubfield F.toSubfield w u) :
    IsUniformiserOfSubfield (Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) w u := by
  have hu0 : w.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu.2.1
  refine ⟨Subfield.subset_closure (Or.inl hu.1), hu.2.1, hu.2.2.1, ?_⟩
  have key : ∀ y ∈ Subring.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p), y ≠ 0 →
      ∃ m : ℤ, w.valuation y = w.valuation u ^ m := by
    intro y hy hy0
    obtain ⟨k, hk⟩ := exists_uniformizer_pow_mul_mem₂ F.toSubfield w hu hy
    have hk0 : u ^ k * y ≠ 0 := mul_ne_zero (pow_ne_zero _ hu.2.1) hy0
    obtain ⟨n, hn⟩ := exists_uniformizer_pow_valuation_le hK w hw F hF hu (mem_of_mem_integralConstantSubring _ w hk) hk0
    obtain ⟨m, hm⟩ := valuation_eq_uniformizer_pow_of_lower_bound F.toSubfield w hu hres n _ hk hk0 hn
    refine ⟨(m : ℤ) - k, ?_⟩
    rw [map_mul, map_pow] at hm
    rw [zpow_sub₀ hu0, zpow_natCast, zpow_natCast, ← hm, mul_div_cancel_left₀ _ (pow_ne_zero _ hu0)]
  intro x hx hx0
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  have hz0 : z ≠ 0 := by rintro rfl; simp at hx0
  have hy0 : y ≠ 0 := by rintro rfl; simp at hx0
  obtain ⟨a, ha⟩ := key y hy hy0
  obtain ⟨b, hb⟩ := key z hz hz0
  exact ⟨a - b, by rw [map_div₀, ha, hb, zpow_sub₀ hu0]⟩

theorem discreteAndConstantsUnramified_holds : DiscreteAndConstantsUnramified := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK w hw F hF
  have : CharP ka p := (algebraMap ka K).charP (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  exact ⟨exists_uniformizer_of_finiteDimensional hK w hw F hF, fun u hu => constants_unramified hK w hw F hF (exists_constant_residue hK w hw) u hu⟩

theorem decompositionGroupBasics_holds : DecompositionGroupBasics := decompositionGroupBasics_of_discreteAndConstantsUnramified discreteAndConstantsUnramified_holds

end AffineCurveCorrespondences
end G
end PadicSections
