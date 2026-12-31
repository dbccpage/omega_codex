import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorSpan.SpanCondition

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SpanTransferFunction

def Fine {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} (C : Cv K Ω)
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (L0 : IntermediateField K Ω) (b : T.M) : Prop :=
  T.IsFixedOverSubfield L0 b ∧ ∀ (V : C.CurvePlace₂) (y : T.M), ¬ C.IsRationalPointOver L0 V → π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) ≠ 0

def Phi : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
    ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → ∀ (a : T.M), T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a →
    ∀ (D D' : C₁.Dv × C₂.Dv) (e₁ e₁' : T.M → C₁.F) (e₂ e₂' : T.M → C₂.F) (c₁ c₁' : C₁.CurvePlace₂ → T.M → Ωˣ)
      (c₂ c₂' : C₂.CurvePlace₂ → T.M → Ωˣ), Kvc C₁ T π₁ a D.1 e₁ c₁ ∧ Kvc C₂ T π₂ a D.2 e₂ c₂ ∧ (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) → Kvc C₁ T π₁ a D'.1 e₁' c₁' ∧ Kvc C₂ T π₂ a D'.2 e₂' c₂' ∧ (∀ b, T.IsFixedOverSubfield L b → e₁' b ∈ C₁.FunctionSubfieldOver L ∧ e₂' b ∈ C₂.FunctionSubfieldOver L) →
    ∃ (φ₁ : C₁.F) (φ₂ : C₂.F) (E : C₁.Dv × C₂.Dv), φ₁ ≠ 0 ∧ φ₂ ≠ 0 ∧ φ₁ ∈ C₁.FunctionSubfieldOver L ∧ φ₂ ∈ C₂.FunctionSubfieldOver L ∧
      B.IsDivOf Ω C₁.F φ₁⁻¹ E.1 ∧ B.IsDivOf Ω C₂.F φ₂⁻¹ E.2 ∧ D' - E = D ∧
      (∀ b, Fine C₁ π₁ (k0 K k Ω) b → e₁' b = φ₁ * e₁ b) ∧ (∀ b, Fine C₂ π₂ (k0 K k Ω) b → e₂' b = φ₂ * e₂ b)

section S

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C₁ C₂ : Cv K Ω}

theorem tmul_mul_mem_rationalTensorSubgroup (L : IntermediateField K Ω) {g : C₁.F} {g' : C₂.F} (hg : g ∈ C₁.FunctionSubfieldOver L) (hg' : g' ∈ C₂.FunctionSubfieldOver L)
    {x : TensorFunctionField C₁ C₂} (hx : x ∈ RationalTensorSubgroup C₁ C₂ L) : (g ⊗ₜ[Ω] g') * x ∈ RationalTensorSubgroup C₁ C₂ L := by
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨f, hf, f', hf', rfl⟩ := hz
    refine AddSubgroup.subset_closure ⟨g * f, mul_mem hg hf, g' * f', mul_mem hg' hf', ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul]
  | zero => rw [mul_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
  | neg u _ hu => rw [mul_neg]; exact neg_mem hu

end S

end SpanTransferFunction

namespace SpanTransferFunction

theorem move_of (hP : Phi) : SpanReferenceTransfer.Move := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG R J n₀ A b₁ b₂ r₁ r₂ f w
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ L hL a hGen hFa D D' e₁ e₁' e₂ e₂' c₁ c₁' c₂ c₂' hk hk' hS t' ht' htL'
  obtain ⟨φ₁, φ₂, E, hφ1, hφ2, hL1, hL2, hd1, hd2, hDE, he1, he2⟩ :=
    hP p K k Ω hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG L hL a hGen hFa D D' e₁ e₁' e₂ e₂'
      c₁ c₁' c₂ c₂' hk hk'
  have hK2 : K2 T π₁ π₂ a D' := ⟨⟨e₁', c₁', hk'.1⟩, ⟨e₂', c₂', hk'.2.1⟩⟩
  set t : TensorFunctionField C₁ C₂ := (φ₁⁻¹ ⊗ₜ[Ω] φ₂⁻¹) * t' with ht_def
  have ht : t ∈ U a D := by
    have := (hG.1 a D' hGen hK2).2.2.1 φ₁⁻¹ φ₂⁻¹ E (inv_ne_zero hφ1) (inv_ne_zero hφ2) hd1 hd2 t' ht'
    rwa [hDE] at this
  have htL : t ∈ RationalTensorSubgroup C₁ C₂ L := SpanTransferFunction.tmul_mul_mem_rationalTensorSubgroup L (inv_mem hL1) (inv_mem hL2) htL'
  obtain ⟨c, hc, heq⟩ := hS t ht htL
  refine ⟨c, hc, ?_⟩
  have hback : t' = (φ₁ ⊗ₜ[Ω] φ₂) * t := by
    rw [ht_def, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hφ1, mul_inv_cancel₀ hφ2,
      ← Algebra.TensorProduct.one_def, one_mul]
  rw [hback, ← mul_smul_comm, heq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_smul_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl (fun i _ => ?_))
  rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, he1 (b₁ i) ⟨(h3 i).1, h6 i⟩,
    he2 (b₂ i) ⟨(h3 i).2, h7 i⟩]
  congr 2 <;> ring

end SpanTransferFunction

end PadicSections.G.Mv
