import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.NonGenericPoints
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace UniformizerCriterion

theorem inf_K {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (hK : IsSepClosed K) : Infinite K := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have : Fintype K := Fintype.ofFinite K
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
  have : Algebra.IsSeparable K k := inferInstance
  have hs := IsPurelyInseparable.surjective_algebraMap_of_isSeparable K k
  have : Finite k := Finite.of_surjective _ hs
  exact not_finite k

theorem const_val {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {C : Cv k Ω} (W : C.CurvePlace₂) (a : Ω)
    (h : W.1.valuation (algebraMap Ω C.F a) < 1) : a = 0 := by
  by_contra ha
  have h3 : W.1.valuation (algebraMap Ω C.F a⁻¹) ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 (W.2.1 a⁻¹)
  have h4 : W.1.valuation (algebraMap Ω C.F a * algebraMap Ω C.F a⁻¹) < 1 := by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le h h3
  rw [← map_mul, mul_inv_cancel₀ ha, map_one, map_one] at h4
  exact lt_irrefl _ h4

theorem exists_derivation_ne_zero₂ {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K : Type} [Field K] [Algebra K k]
    (C : Cv k Ω) (Δ : CoordinateDerivation₂ C) (F₁ : Subfield C.F) (hF : IsFormOver₂ C (algebraMap K k).fieldRange F₁) :
    ∃ t ∈ F₁, Δ.dr t ≠ 0 := by
  by_contra h
  push_neg at h
  let S : Subfield C.F :=
    { carrier := {x | Δ.dr x = 0}
      mul_mem' := fun {a b} ha hb => by
        show Δ.dr (a * b) = 0
        rw [Derivation.leibniz]; simp [show Δ.dr a = 0 from ha, show Δ.dr b = 0 from hb]
      one_mem' := by show Δ.dr 1 = 0; exact Δ.dr.map_one_eq_zero
      add_mem' := fun {a b} ha hb => by
        show Δ.dr (a + b) = 0
        rw [map_add]; simp [show Δ.dr a = 0 from ha, show Δ.dr b = 0 from hb]
      zero_mem' := by show Δ.dr 0 = 0; exact map_zero _
      neg_mem' := fun {a} ha => by
        show Δ.dr (-a) = 0
        rw [map_neg]; simp [show Δ.dr a = 0 from ha]
      inv_mem' := fun a ha => by
        show Δ.dr a⁻¹ = 0
        rw [Derivation.leibniz_inv]; simp [show Δ.dr a = 0 from ha] }
  have hle : C.FunctionSubfieldOver (k0 k k Ω) ≤ S := by
    rw [← hF.2.1, Subfield.closure_le]
    rintro x (⟨a, _, rfl⟩ | hx)
    · show Δ.dr (algebraMap Ω C.F a) = 0
      exact Δ.dr.map_algebraMap a
    · exact h x hx
  have h1 : Δ.dr Δ.t₀ = 0 := hle (Subfield.subset_closure (Or.inl Δ.h₀))
  rw [Δ.h₁] at h1
  exact one_ne_zero h1

theorem choose_c {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (hK : IsSepClosed K) (C : Cv k Ω)
    (bad : Finset C.CurvePlace₂) (t : C.F) :
    ∃ c : K, ∀ V ∈ bad, ¬ V.1.valuation (t - algebraMap Ω C.F (algebraMap K Ω c)) < 1 := by
  have : Infinite K := inf_K hU hK
  let S : Set K := ⋃ V ∈ bad, {c | V.1.valuation (t - algebraMap Ω C.F (algebraMap K Ω c)) < 1}
  have hS : S.Finite := by
    refine Set.Finite.biUnion bad.finite_toSet fun V _ => Set.Subsingleton.finite ?_
    intro c₁ h₁ c₂ h₂
    have h3 : V.1.valuation (algebraMap Ω C.F (algebraMap K Ω (c₂ - c₁))) < 1 := by
      have : algebraMap Ω C.F (algebraMap K Ω (c₂ - c₁)) =
          (t - algebraMap Ω C.F (algebraMap K Ω c₁)) - (t - algebraMap Ω C.F (algebraMap K Ω c₂)) := by
        rw [map_sub, map_sub]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h₁ h₂)
    have h4 := const_val V _ h3
    rw [map_sub, sub_eq_zero] at h4
    exact ((algebraMap K Ω).injective h4).symm
  obtain ⟨c, hc⟩ := hS.infinite_compl.nonempty
  refine ⟨c, fun V hV h => hc ?_⟩
  exact Set.mem_biUnion hV h

theorem coeff_zero_ne_zero_of_valuation_eq_one (hCf : CurveWithFormSecondClause) {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (hp : p.Prime)
    (hU' : IsUniversalDomain p k k Ω) (C : Cv k Ω) (hC : C.IsCurveModel) (v : C.CurvePlace₂) (τ : C.F) (hτ : B.IsUnif v τ)
    (u : C.F) (hu : v.1.valuation u = 1) : C.cf v τ 0 u ≠ 0 := by
  obtain ⟨-, -, h3, -⟩ := hCf p k k Ω hp hU' C hC v τ hτ
  intro h0
  have hA := (h3 u 0).1 (by rw [hu, neg_zero, zpow_zero])
  have hle : v.1.valuation u ≤ v.1.valuation τ ^ (-(-1 : ℤ)) := (h3 u (-1)).2 fun j hj => by
    rcases eq_or_lt_of_le (show (0 : ℤ) ≤ j by omega) with h | h
    · rw [← h]; exact h0
    · exact hA j h
  rw [neg_neg, zpow_one, hu] at hle
  exact absurd hτ.1 (not_lt.2 hle)

theorem unif_s (hCf : CurveWithFormSecondClause) {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (hp : p.Prime)
    (hU' : IsUniversalDomain p k k Ω) (C : Cv k Ω) (hC : C.IsCurveModel) (v : C.CurvePlace₂) (τ : C.F) (hτ : B.IsUnif v τ)
    (s : C.F) (hs0 : s ≠ 0) (hs1 : v.1.valuation s < 1) (hcf : C.cf v τ (-1) s ≠ 0) :
    B.IsUnif v s := by
  obtain ⟨-, -, h3, -⟩ := hCf p k k Ω hp hU' C hC v τ hτ
  obtain ⟨D, hD⟩ := PadicSections.G.CapCntZ.div_exists hC.1 hs0
  have hv := hD v τ hτ
  have h2 : ¬ v.1.valuation s ≤ v.1.valuation τ ^ (-(-2 : ℤ)) := fun h =>
    hcf ((h3 s (-2)).1 h (-1) (by norm_num))
  have hτ0 : τ ≠ 0 := by
    have := NongenericPointRational.unif_ne_const hτ 0
    rwa [map_zero] at this
  have hpos : 0 < v.1.valuation τ := by
    rw [zero_lt_iff, Ne, map_eq_zero]; exact hτ0
  have hm1 : 1 ≤ D v := by
    by_contra h
    push_neg at h
    have : (1 : _) ≤ v.1.valuation τ ^ D v := by
      have := zpow_le_zpow_right_of_le_one₀ hpos hτ.1.le (show D v ≤ 0 by omega)
      rwa [zpow_zero] at this
    rw [← hv] at this
    exact absurd hs1 (not_lt.2 this)
  have hm2 : D v ≤ 1 := by
    by_contra h
    push_neg at h
    apply h2
    rw [hv, neg_neg]
    exact zpow_le_zpow_right_of_le_one₀ hpos hτ.1.le (show (2 : ℤ) ≤ D v by omega)
  have hm : D v = 1 := le_antisymm hm2 hm1
  rw [hm, zpow_one] at hv
  exact ⟨hs1, fun a ha => (hτ.2 a ha).trans (le_of_eq hv.symm)⟩

end UniformizerCriterion

end PadicSections.G.Mv
