import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorSpan.ChangeOfData
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.TensorProjection
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.EvaluationMultiplicative
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.KummerPairing.RationalNormalization
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.RationalSpan

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ReferenceSpanOfBasis

def Bas : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ (R J n₀ : ℕ) (A : T.M) (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F)
    (f : Fin J → Fin R → T.M → Ω) (w : T.M → Ω),
    2 ≤ n₀ ∧ T.IsFixedOverSubfield (k0 K k Ω) A ∧ (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (b₁ i) ∧ T.IsFixedOverSubfield (k0 K k Ω) (b₂ i)) ∧
    (∀ i, r₁ i ∈ C₁.FunctionSubfieldOver (k0 K k Ω) ∧ r₂ i ∈ C₂.FunctionSubfieldOver (k0 K k Ω)) ∧
    (∀ j i, f j i ∈ T.Sec (k0 K k Ω) n₀ (A - b₁ i - b₂ i)) ∧
    (∀ i (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₁ i) ≠ 0) ∧
    (∀ i (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₂ i) ≠ 0) ∧
    (∀ (L : IntermediateField K Ω) (a : T.M), IsAlgClosedFiniteTrdeg L → T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a → w a ∈ L ∧ w a ≠ 0) ∧
    (∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D → J ≤ Module.finrank Ω (U a D)) ∧
    ∀ (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F) (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
      (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ), T.Gen h (k0 K k Ω) a → Kvc C₁ T π₁ a D.1 e₁ c₁ → Kvc C₂ T π₂ a D.2 e₂ c₂ →
      ∀ t ∈ U a D, w a • t ∈ Submodule.span Ω (Set.range fun j : Fin J =>
        ∑ i, f j i a • ((r₁ i * e₁ (b₁ i)) ⊗ₜ[Ω] (r₂ i * e₂ (b₂ i))))

theorem smul_mem_rationalTensorSubgroup {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C₁ C₂ : Cv K Ω}
    (L : IntermediateField K Ω) {c : Ω} (hc : c ∈ L) {x : TensorFunctionField C₁ C₂} (hx : x ∈ RationalTensorSubgroup C₁ C₂ L) :
    c • x ∈ RationalTensorSubgroup C₁ C₂ L := by
  rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]
  exact tmul_mul_mem_rationalTensors C₁ C₂ L (Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)) (one_mem _) hx

theorem reference_span_of_basis (hB : Bas) : SpanReferenceTransfer.Ref := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG
  obtain ⟨R, J, n₀, A, b₁, b₂, r₁, r₂, f, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, hsp⟩ :=
    hB p K k Ω hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG
  refine ⟨R, J, n₀, A, b₁, b₂, r₁, r₂, f, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  rintro L hL a hGen hFa ⟨D, e₁, e₂, c₁, c₂, hk1, hk2, he⟩
  refine ⟨D, e₁, e₂, c₁, c₂, hk1, hk2, he, ?_⟩
  intro t ht htL
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hsp a D e₁ e₂ c₁ c₂ hGen hk1 hk2 t ht)
  have hk0 := baseField_le_of_closed hU hL
  have hu : ∀ j, (∑ i, f j i a • ((r₁ i * e₁ (b₁ i)) ⊗ₜ[Ω] (r₂ i * e₂ (b₂ i)))) ∈ RationalTensorSubgroup C₁ C₂ L := by
    intro j
    refine AddSubgroup.sum_mem _ (fun i _ => ?_)
    have hA' : T.IsFixedOverSubfield (k0 K k Ω) (A - b₁ i - b₂ i) := fun σ hσ => by
      rw [smul_sub, smul_sub, h2 σ hσ, (h3 i).1 σ hσ, (h3 i).2 σ hσ]
    refine smul_mem_rationalTensorSubgroup L (section_value_mem_of_rational_point hp hU hT hL n₀ _ h1 hA' (f j i) (h5 j i) a hFa) ?_
    exact AddSubgroup.subset_closure ⟨_, mul_mem (FL_le_of_le hk0 (h4 i).1)
      (he (b₁ i) (fixed_of_fixed_baseField hk0 (h3 i).1)).1, _, mul_mem (FL_le_of_le hk0 (h4 i).2)
      (he (b₂ i) (fixed_of_fixed_baseField hk0 (h3 i).2)).2, rfl⟩
  have htw := smul_mem_rationalTensorSubgroup L (h8 L a hL hGen hFa).1 htL
  obtain ⟨l, hl⟩ := coeffProjectionRationalPart_holds p K k Ω hp hU C₁ C₂ hM1 hM2 L hL J g
    (fun j => ∑ i, f j i a • ((r₁ i * e₁ (b₁ i)) ⊗ₜ[Ω] (r₂ i * e₂ (b₂ i)))) (w a • t) htw hu hg.symm
  exact ⟨fun j => (l j : Ω), fun j => (l j).2, hl⟩

theorem thetaSectionEvaluation_of_basis (hB : Bas) (hZ : ThetaZeroPlacesFinite) : ThetaSectionEvaluation.TensorExpansion :=
  SpanReferenceTransfer.thetaSectionEvaluation_of_move (reference_span_of_basis hB) (SpanTransferProof.move_holds hZ)

end ReferenceSpanOfBasis

end PadicSections.G.Mv
