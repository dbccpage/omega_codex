import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.FixedShapes
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.FinitelyManyClasses

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaFormFiniteClasses

def ThetaFormShapeFiniteClasses : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ n : ℕ, 1 ≤ n → ∀ 𝔅 : Finset T.M, (∀ β ∈ 𝔅, T.IsFixedOverSubfield (k0 K k Ω) β) →
  ∃ (N q r : ℕ) (A₀ : Fin q → T.M) (cls : Fin r → Fin q) (G : Fin r → S.X → T.M → Ω),
    2 ≤ N ∧ (∀ s, T.IsFixedOverSubfield (k0 K k Ω) (A₀ s)) ∧
    (∀ i x, ∃ L' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L' ∧ G i x ∈ T.Sec L' N (A₀ (cls i))) ∧
    (∀ i (β : T.M), T.IsFixedOverSubfield (k0 K k Ω) β → S.IsEquivariantFamily₃ (k0 K k Ω) (fun x => G i x β)) ∧
    ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → G2 C₁ C₂ L S.P₁ S.P₂ →
    ∀ (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F)
      (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (B : Fin n → T.M) (t : TensorFunctionField C₁ C₂),
      T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a → (∀ j, T.IsFixedOverSubfield L (B j)) → (∀ j, j.val ≠ 0 → B j ∈ 𝔅) →
      Kvc C₁ T S.π₁ a D.1 e₁ c₁ → Kvc C₂ T S.π₂ a D.2 e₂ c₂ →
      (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) →
      t ∈ U a D → t ∈ RationalTensorSubgroup C₁ C₂ L → ∑ j, B j = n • S.b₀ - S.m • a →
      ∃ c : Fin r → Ω, (∀ i, c i ∈ L) ∧ ∀ (x : S.X) (y₁ y₂ : T.M), ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ →
        ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ → y₁ + y₂ = S.m • S.rep x →
        S.ev t / ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω)) * T.ThetaTranslateProduct B (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ n =
          ∑ i, c i * G i x a

theorem finiteClassesFormula_of_shape (hIp : TensorSubspaceFirstProperty) (hS : ThetaFormShapeFiniteClasses) : FamilyOfThetaForm.FinitelyManyClassesFormula := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS' hG n hn
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨𝔅, h𝔅, hIpL⟩ := hIp p K k Ω hp hU h T hT
  obtain ⟨N, q, r, A₀, cls, G, hN, hA, hsec, hEq, hrep⟩ := hS p K k Ω hp hU h T hT C₁ C₂ S U hS' hG (n' + 1) hn 𝔅 h𝔅
  refine ⟨N, q, r, A₀, cls, G, hN, hA, hsec, hEq, fun L Ψ hΨ => ?_⟩
  obtain ⟨hCl, hG2, a, D, e₁, e₂, c₁, c₂, B, t, hGen, hFa, hFB, hK1, hK2, he, htU, htL, hsum, hΨx⟩ := hΨ
  have hkL := MinimalSubspaceStatements.k0_le hU L hCl
  have h0 : T.IsFixedOverSubfield L (0 : T.M) := fun σ _ => smul_zero σ
  have hmem := hIpL L n' B (fun _ => 0) hCl (fun j => ⟨hFB j, h0⟩)
  obtain ⟨M, f, g, hfg⟩ := Submodule.mem_span_set'.1 hmem
  choose B' hB'𝔅 hB'sum hB'eq using fun k => (g k).2
  have hFB' : ∀ k j, T.IsFixedOverSubfield L (B' k j) := by
    intro k j
    by_cases hj : j = 0
    · subst hj
      have e1 : B' k 0 = ∑ j, B' k j - ∑ i : Fin n', B' k i.succ := by
        rw [Fin.sum_univ_succ]; abel
      rw [e1, hB'sum k]
      exact ThetaFormShape.fixedBy_sub₂ L (ThetaFormShape.fixedBy_sum L B hFB)
        (ThetaFormShape.fixedBy_sum L _ fun i => fun σ hσ => by
          have := h𝔅 _ (by simpa using hB'𝔅 k i.succ (Fin.succ_ne_zero i))
          exact this σ fun c hc => hσ c (hkL hc))
    · have hb := hB'𝔅 k j hj
      rw [sub_zero] at hb
      exact fun σ hσ => h𝔅 _ hb σ fun c hc => hσ c (hkL hc)
  have hc := fun k => hrep L hCl hG2 a D e₁ e₂ c₁ c₂ (B' k) t hGen hFa (hFB' k)
    (fun j hj => by simpa using hB'𝔅 k j (fun h => hj (by rw [h]; rfl))) hK1 hK2 he htU htL
    (by rw [hB'sum k, hsum])
  choose c hcL hceq using hc
  refine ⟨a, fun i => ∑ k, (f k : Ω) * c k i, fun i => sum_mem fun k _ => mul_mem (f k).2 (hcL k i), hFa,
    fun x => ?_⟩
  obtain ⟨y₁, y₂, hy₁, hy₂, hy⟩ := ThetaFormShape.ys S x
  rw [hΨx x y₁ y₂ hy₁ hy₂ hy]
  have hD : T.ThetaTranslateProduct B (S.rep x) = ∑ k, (f k : Ω) * T.ThetaTranslateProduct (B' k) (S.rep x) := by
    have := congrFun hfg (S.rep x)
    rw [← this, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, ← hB'eq k]
    rfl
  have hE : ∀ k, S.ev t / ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω)) * T.ThetaTranslateProduct (B' k) (S.rep x) /
      T.ϑ (S.rep x + S.b₀) ^ (n' + 1) = ∑ i, c k i * G i x a := fun k => hceq k x y₁ y₂ hy₁ hy₂ hy
  rw [hD, Finset.mul_sum, Finset.sum_div]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_congr rfl fun i _ => (mul_assoc (f k : Ω) (c k i) (G i x a)).symm, ← Finset.mul_sum, ← hE k]
  ring


theorem n0a_of_thetaFormShapeFiniteClasses (hL2 : L2) (hIp : TensorSubspaceFirstProperty) (hS : ThetaFormShapeFiniteClasses) (hSn : JacobianBaseChangeAuxiliary) (hSb0 : TensorDifferentialAuxiliaryD) (hLp : ProductSectionSlices.NonzeroSectionNonzeroAtFixedPoint) : N0a :=
  minimalSubspace_of_existence hL2 (SpanningFamilyExistsBound.existence_of_spanningFamily (FamilyOfThetaForm.spanningFamily_of_finitelyManyClasses (finiteClassesFormula_of_shape hIp hS) (ThetaSectionBasis.sectionBasis_of_productSectionSlices hSn hSb0 hLp)))

theorem tensorSubspaceSecondProperty_of_sectionForm (hF : ThetaSectionForm.FoB) (hSn : JacobianBaseChangeAuxiliary) (hSb0 : TensorDifferentialAuxiliaryD) (hLp : ProductSectionSlices.NonzeroSectionNonzeroAtFixedPoint) : TensorSubspaceSecondProperty :=
  ThetaSectionForm.tensorSubspaceSecondProperty_of_formula_of_basis hF (ThetaSectionBasis.sectionBasis_of_productSectionSlices hSn hSb0 hLp)

end ThetaFormFiniteClasses

end PadicSections.G.Mv
