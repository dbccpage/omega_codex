import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.QuadraticSectionValues.GeneratorReduction
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.TelescopedSections

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace TensorMulRiemannRoch

def GFn : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C : Cv K Ω) (S : Sf T C C) (U : T.M → C.Dv × C.Dv → Submodule Ω (TensorFunctionField C C)),
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → S.m = 1 → T.ϑ S.b₀ ≠ 0 →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (a : T.M) (D : C.Dv × C.Dv) (e₁ e₂ : T.M → C.F)
    (c₁ c₂ : C.CurvePlace₂ → T.M → Ωˣ) (Bs : Fin n → T.M) (t : TensorFunctionField C C), IsAlgClosedFiniteTrdeg L → G2 C C L S.P₁ S.P₂ →
    T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a → (∀ j, T.IsFixedOverSubfield L (Bs j)) → Kvc C T S.π₁ a D.1 e₁ c₁ →
    Kvc C T S.π₂ a D.2 e₂ c₂ → (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C.FunctionSubfieldOver L ∧ e₂ b ∈ C.FunctionSubfieldOver L) →
    t ∈ U a D → t ∈ RationalTensorSubgroup C C L → ∑ j, Bs j = n • S.b₀ - S.m • a →
    ∃ (u : C.F) (κ : Ω), u ∈ C.FunctionSubfieldOver L ∧ u ≠ 0 ∧ B.IsDivOf Ω C.F u (D.1 + D.2) ∧ κ ∈ L ∧
      LinearMap.mul' Ω C.F t * u ∈ S.P₂.1 ∧
      ∀ (x : S.X) (s : Sp Ω), s.IsSpecializationOver (C.ptF L S.P₂) → PlaceSpecializesTo C L s S.P₁ S.P₂ → ∀ (y₁ y₂ : T.M),
        ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ → ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ → y₁ + y₂ = S.m • S.rep x →
        s.SpecializesTo₂ (S.ev t / ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω)) * T.ThetaTranslateProduct Bs (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ n)
          (κ * C.vl S.P₂ (LinearMap.mul' Ω C.F t * u))

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem mul'_one_tmul (C : Cv K Ω) (u : C.F) (t : TensorFunctionField C C) :
    LinearMap.mul' Ω C.F (((1 : C.F) ⊗ₜ[Ω] u) * t) = u * LinearMap.mul' Ω C.F t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply, one_mul]; ring
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]

theorem tensorMul_mem_rationalFunctions (C : Cv K Ω) (L : IntermediateField K Ω) {t : TensorFunctionField C C} (ht : t ∈ RationalTensorSubgroup C C L) :
    LinearMap.mul' Ω C.F t ∈ C.FunctionSubfieldOver L := by
  induction ht using AddSubgroup.closure_induction with
  | mem x hx =>
      obtain ⟨f, hf, f', hf', rfl⟩ := hx
      rw [LinearMap.mul'_apply]; exact mul_mem hf hf'
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

theorem mem_LSp_of_div (C : Cv K Ω) {u : C.F} {E : C.Dv} (hu : B.IsDivOf Ω C.F u E) : u ∈ B.LSp (-E) :=
  Submodule.subset_span fun V τ hτ => by
    rw [hu V τ hτ, Finsupp.neg_apply, neg_neg]

theorem tensorMul_mul_mem_bicanonical (C : Cv K Ω) (Δ : CoordinateDerivation₂ C) (D : C.Dv × C.Dv) {u : C.F}
    (hu : B.IsDivOf Ω C.F u (D.1 + D.2)) {t : TensorFunctionField C C} (ht : t ∈ TensorDifferentials Δ Δ D) :
    LinearMap.mul' Ω C.F t * u ∈ B.LSp (2 • Δ.K₀) := by
  have huL := mem_LSp_of_div C hu
  have hdiv : Δ.K₀ + D.1 + ((Δ.K₀ + D.2) + -(D.1 + D.2)) = 2 • Δ.K₀ := by
    rw [two_nsmul]; abel
  induction ht using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨f, hf, f', hf', rfl⟩ := hx
      rw [LinearMap.mul'_apply, mul_assoc, ← hdiv]
      exact RiemannRochSpaceMul.riemannRochSpace_mul_mem hf (RiemannRochSpaceMul.riemannRochSpace_mul_mem hf' huL)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ c hx

end TensorMulRiemannRoch

theorem rationalGenerator_of_tensorMulRiemannRoch (hGF : TensorMulRiemannRoch.GFn) : GeneratorDescentComponents.RationalGeneratorProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C S U hΔ hπ hOK hm hϑ hGd ks hka hks hkk hk0 n hn L Ψ hΨ
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hOK.1.1
  obtain ⟨hCl, hG2, a, D, e₁, e₂, c₁, c₂, Bs, t, hgen, hFa, hFB, hk₁, hk₂, hFL, htU, htL, hsum, hform⟩ := hΨ
  obtain ⟨u, κ, huL, hu0, hud, hκ, hqV, hval⟩ := hGF p K k Ω hp hU h T hT C S U hΔ hπ hOK hm hϑ hGd n hn
    L a D e₁ e₂ c₁ c₂ Bs t hCl hG2 hgen hFa hFB hk₁ hk₂ hFL htU htL hsum
  have hK2 : K2 T S.π₁ S.π₂ a D := ⟨⟨e₁, c₁, hk₁⟩, ⟨e₂, c₂, hk₂⟩⟩
  have hfam := hGd.1 a D hgen hK2
  have htO : t ∈ TensorDifferentials S.Δ₁ S.Δ₁ D := by rw [hΔ] at hfam ⊢; exact hfam.1 htU
  have hqL : LinearMap.mul' Ω C.F t * u ∈ B.LSp (2 • S.Δ₁.K₀) := TensorMulRiemannRoch.tensorMul_mul_mem_bicanonical C S.Δ₁ D hud htO
  have hd1 : B.IsDivOf Ω C.F (1 : C.F) (0 : C.Dv) := fun V τ _ => by simp
  have ht' := hfam.2.2.1 1 u (0, D.1 + D.2) one_ne_zero hu0 hd1 hud t htU
  have hDe : D - (0, D.1 + D.2) = (D.1, -D.1) := by
    ext V <;> simp
  rw [hDe] at ht'
  have hks0 := hk0 a D.1 hgen ⟨e₁, c₁, hk₁⟩ _ ht'
  rw [TensorMulRiemannRoch.mul'_one_tmul, mul_comm] at hks0
  refine ⟨κ • (LinearMap.mul' Ω C.F t * u), Submodule.smul_mem _ _ hqL, ?_, ?_, ?_, fun x s hs hct => ?_⟩
  · rw [Algebra.smul_def]
    exact mul_mem (SpecializationVanishing.algebraMap_mem_rationalFunctions C L hκ) (mul_mem (TensorMulRiemannRoch.tensorMul_mem_rationalFunctions C L htL) huL)
  · rw [Algebra.smul_def]; exact mul_mem (S.P₂.2.1 _) hqV
  · rw [hks κ _ hqL, hks0, mul_zero]
  · obtain ⟨y₁, y₂, hy₁, hy₂, hy⟩ := exists_lifts_add_eq_smul_rep S x
    rw [hform x y₁ y₂ hy₁ hy₂ hy, PlaceValueLinearity.value_smul₂ C hF S.P₂ κ _ hqV]
    exact hval x s hs hct y₁ y₂ hy₁ hy₂ hy

end PadicSections.G.Mv
