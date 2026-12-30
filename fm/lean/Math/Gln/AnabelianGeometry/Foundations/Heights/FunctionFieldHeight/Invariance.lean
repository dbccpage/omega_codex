import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.BasePointFreeFamily

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem constants_le_restrictScalars {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (E : IntermediateField k Ω) :
    k0 K k Ω ≤ E.restrictScalars K := by
  rintro x ⟨d, rfl⟩
  exact E.algebraMap_mem d

theorem exists_family_value_eq_mul_of_fieldOfDefinition_le (hC0 : C0) (hS0a : S0a) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) {n N : ℕ} {A : T.M} {ψ : Fin N → T.M → Ω}
    (hB : IsBasePointFreeFamily k T n A ψ) (y : T.M) (E : IntermediateField k Ω) (hfl : ∀ a ∈ T.fl y, a ∈ E) :
    ∃ (c : Ω) (a : Fin N → E), (∀ j, ψ j y = c * a j) ∧ a ≠ 0 := by
  set L := k0 K k Ω
  have hCl : IsAlgClosedFiniteTrdeg L := (hC0 p K k Ω hp hU).1
  have hS := hS0a p K k Ω hp hU h T hT L hCl
  obtain ⟨B, hBf, hsum, hne⟩ := hS.2.2.2 n A {y} hB.1 hB.2.1
  have hc : T.ThetaTranslateProduct B y ≠ 0 := hne y (Finset.mem_singleton_self y)
  have hmem : ∀ j, ψ j y / T.ThetaTranslateProduct B y ∈ E := by
    intro j
    have hR := hB.2.2.1 j B hBf hsum
    have h1 := (hR.1 y hc).1
    have hle : L ⊔ T.fl y ≤ E.restrictScalars K :=
      sup_le (constants_le_restrictScalars E) (fun b hb => hfl b hb)
    exact hle h1
  refine ⟨T.ThetaTranslateProduct B y, fun j => ⟨ψ j y / T.ThetaTranslateProduct B y, hmem j⟩, ?_, ?_⟩
  · intro j
    show ψ j y = T.ThetaTranslateProduct B y * (ψ j y / T.ThetaTranslateProduct B y)
    field_simp
  · intro h0
    obtain ⟨j, hj⟩ := hB.2.2.2 y
    have := congrFun h0 j
    have h2 : ψ j y / T.ThetaTranslateProduct B y = 0 := by
      have := congrArg (fun z : E => (z : Ω)) this
      simpa using this
    rcases div_eq_zero_iff.1 h2 with h3 | h3
    · exact hj h3
    · exact hc h3

theorem height_invariance_of (hC0 : C0) (hS0a : S0a) (hPj : PolarDivisorStatement) : HtI := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT τ hτ y hy x hx E hE hτE hfl
  have hA0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  obtain ⟨N, ψ, hB⟩ := exists_basePointFree_family hC0 hS0a hp hU T hT 2 0 le_rfl hA0
  obtain ⟨c, a, hψ, ha⟩ := exists_family_value_eq_mul_of_fieldOfDefinition_le hC0 hS0a hp hU T hT hB y E hfl
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  obtain ⟨D, ⟨hD, -⟩, -⟩ := hPj k Ω E E le_rfl (Fin N) a hE hE ha
  have := hx E hE hτE hfl 2 0 N ψ c a D hB hψ hD
  refine ⟨D.deg, ?_⟩
  push_cast at this ⊢
  linarith

end PadicSections.G.ZarhinThetaJacobians
