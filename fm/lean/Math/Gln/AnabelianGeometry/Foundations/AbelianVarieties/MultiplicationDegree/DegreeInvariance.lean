import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.RatioTransport
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

namespace PadicSections.G.QuotientFieldDegreeEquality

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.SectionQuotientSetAction IntermediateField

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem point_field_smul_eq_map {p h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ a ∈ k0 K k Ω, σ a = a) (X : T.M) :
    PointFieldOverBase K k Ω T (σ • X) = (PointFieldOverBase K k Ω T X).map σ.toAlgHom := by
  unfold PointFieldOverBase
  rw [(hT.o4 σ).2.1 X, IntermediateField.map_sup, map_k0 σ hσ]

theorem ratioField_smul (T : ThetaVarietyData K Ω) (hS : ∀ (N : ℕ) (F : Finset T.M), 2 ≤ N →
      ∃ B : Fin N → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) ∧ ∑ i, B i = 0 ∧ ∀ X ∈ F, T.ThetaTranslateProduct B X ≠ 0)
    (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ a ∈ k0 K k Ω, σ a = a) (X : T.M) :
    SectionRatioField K k Ω T (σ • X) = (SectionRatioField K k Ω T X).map σ.toAlgHom := by
  unfold SectionRatioField
  rw [IntermediateField.map_sup, map_k0 σ hσ, adjoin_map, qs_smul_eq_image T hS σ hσ X]
  rfl

theorem sectionField_add {p h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (X y : T.M) (hy : y ∈ T.Λ) :
    PointFieldOverBase K k Ω T (X + y) = PointFieldOverBase K k Ω T X := by
  unfold PointFieldOverBase
  have h1 : T.fl (X + y) ≤ T.fl X := by
    have := hT.o5d X (-y)
    rw [sub_neg_eq_add, hT.o5c (-y) (T.Λ.neg_mem hy), sup_bot_eq] at this
    exact this
  have h2 : T.fl X ≤ T.fl (X + y) := by
    have := hT.o5d (X + y) y
    rw [add_sub_cancel_right, hT.o5c y hy, sup_bot_eq] at this
    exact this
  rw [le_antisymm h1 h2]

theorem ratioField_add_of_mem_lattice (T : ThetaVarietyData K Ω) (hS : ∀ (N : ℕ) (F : Finset T.M), 2 ≤ N →
      ∃ B : Fin N → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) ∧ ∑ i, B i = 0 ∧ ∀ X ∈ F, T.ThetaTranslateProduct B X ≠ 0)
    (X y : T.M) (hy : y ∈ T.Λ) : SectionRatioField K k Ω T (X + y) = SectionRatioField K k Ω T X := by
  unfold SectionRatioField
  rw [ratioSet_add_of_mem_lattice T hS X y hy]

theorem degreeEquality_of : DegreeEquality := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT X Y hX hY
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hS : ∀ (N : ℕ) (F : Finset T.M), 2 ≤ N →
      ∃ B : Fin N → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) ∧ ∑ i, B i = 0 ∧ ∀ X ∈ F, T.ThetaTranslateProduct B X ≠ 0 :=
    fun N F hN => (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hC).2.2.2 N 0 F hN hF0
  obtain ⟨s, -, -, hGY⟩ := (hT.o6d (k0 K k Ω) hC X hX).2 Y
  obtain ⟨σ, hσ, hy⟩ := hGY hY
  have hy' : Y - σ • X ∈ T.Λ := by
    have := T.Λ.neg_mem hy
    rwa [neg_sub] at this
  have hYe : Y = σ • X + (Y - σ • X) := by abel
  rw [hYe, ratioField_add_of_mem_lattice T hS _ _ hy', sectionField_add T hT _ _ hy', ratioField_smul T hS σ hσ X, point_field_smul_eq_map T hT σ hσ X,
    relfinrank_map_map]

end PadicSections.G.QuotientFieldDegreeEquality
