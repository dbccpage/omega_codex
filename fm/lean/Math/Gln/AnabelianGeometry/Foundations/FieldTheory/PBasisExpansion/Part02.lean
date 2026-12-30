import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.PBasisExpansion.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.PBasisExpansionPart02

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem q_holds : PadicSections.G.PBasisExpansionStatement.Q := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT C₁ C₂ S hS σ x x' hσ hx' c hc
  set L := k0 K k Ω
  have hmk : ZarhinThetaJacobians.cl T (S.rep x') = ZarhinThetaJacobians.cl T (σ • S.rep x) := by
    rw [← hx']; exact QuotientAddGroup.out_eq' x'.1
  have hΛ : S.rep x' - σ • S.rep x ∈ T.Λ := by
    have := (QuotientAddGroup.eq).mp hmk
    have h2 := T.Λ.neg_mem this
    simpa [sub_eq_add_neg, add_comm] using h2
  have hfl : T.fl (σ • S.rep x) ≤ T.fl (S.rep x') := by
    have e : σ • S.rep x = S.rep x' - (S.rep x' - σ • S.rep x) := by abel
    rw [e]
    refine (hT.o5d _ _).trans ?_
    rw [hT.o5c _ hΛ, sup_bot_eq]
  let M : IntermediateField K Ω := (S.E L x').map σ.symm.toAlgHom
  have hle : S.E L x ≤ M := by
    refine sup_le ?_ ?_
    · intro d hd
      refine (IntermediateField.mem_map _).mpr ⟨σ d, ?_, ?_⟩
      · rw [hσ d hd]; exact (le_sup_left : S.E₀ L ≤ S.E L x') hd
      · simp
    · intro d hd
      refine (IntermediateField.mem_map _).mpr ⟨σ d, ?_, ?_⟩
      · have h1 : σ d ∈ T.fl (σ • S.rep x) := by
          rw [(hT.o4 σ).2.1]
          exact (IntermediateField.mem_map _).mpr ⟨d, hd, rfl⟩
        exact (le_sup_right : T.fl (S.rep x') ≤ S.E L x') (hfl h1)
      · simp
  obtain ⟨d, hd, rfl⟩ := (IntermediateField.mem_map _).mp (hle hc)
  simpa using hd

theorem r_holds (hGv : GenericValuesStatement) : PadicSections.G.PBasisExpansionStatement.R := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT C₁ C₂ S hS
  set L := k0 K k Ω
  obtain ⟨h1, h2, -, -, -, hG, -⟩ := hS
  have m1 : S.Δ₁.t₀ ∈ C₁.FunctionSubfieldOver (C₂.ptF L S.P₂) := Subfield.subset_closure (Or.inl S.Δ₁.h₀)
  have m2 : S.Δ₂.t₀ ∈ C₂.FunctionSubfieldOver L := Subfield.subset_closure (Or.inl S.Δ₂.h₀)
  have v1 := ((hGv p K k Ω hp hUm C₁ h1 (C₂.ptF L S.P₂)).2 S.P₁).1.mp hG.2 _ m1
  have v2 := ((hGv p K k Ω hp hUm C₂ h2 L).2 S.P₂).1.mp hG.1 _ m2
  have m1' : S.Δ₁.t₀ ∈ C₁.FunctionSubfieldOver L := Subfield.subset_closure (Or.inl S.Δ₁.h₀)
  constructor
  · refine (le_sup_left : C₁.ptF L S.P₁ ≤ S.E₀ L) ?_
    exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨_, m1', v1, rfl⟩)
  · refine (le_sup_right : C₂.ptF L S.P₂ ≤ S.E₀ L) ?_
    exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨_, m2, v2, rfl⟩)

end PadicSections.G.PBasisExpansionPart02
