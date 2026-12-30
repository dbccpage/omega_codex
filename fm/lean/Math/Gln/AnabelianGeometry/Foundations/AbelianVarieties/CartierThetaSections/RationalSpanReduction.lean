import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.TelescopedSections
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.TensorProduct
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.Nonvanishing

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def SectionsSpannedByRationalPart : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U → ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    G2 C₁ C₂ L S.P₁ S.P₂ → ∀ (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F)
    (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ), T.Gen h (k0 K k Ω) a → T.IsFixedOverSubfield L a →
    Kvc C₁ T S.π₁ a D.1 e₁ c₁ → Kvc C₂ T S.π₂ a D.2 e₂ c₂ →
    (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) →
    U (p • a) (p • D) = Submodule.span Ω ((U (p • a) (p • D) : Set (TensorFunctionField C₁ C₂)) ∩ RationalTensorSubgroup C₁ C₂ L)

def CartierPreservesRationalPart : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel →
  ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L →
    ∀ t ∈ RationalTensorSubgroup C₁ C₂ L, C2 p Δ₁ Δ₂ t ∈ RationalTensorSubgroup C₁ C₂ L

def CoeffProjectionRationalPart : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → ∀ (r : ℕ) (e : Fin r → Ω) (u : Fin r → TensorFunctionField C₁ C₂)
    (t : TensorFunctionField C₁ C₂), t ∈ RationalTensorSubgroup C₁ C₂ L → (∀ i, u i ∈ RationalTensorSubgroup C₁ C₂ L) → t = ∑ i, e i • u i →
    ∃ l : Fin r → L, t = ∑ i, (l i : Ω) • u i

theorem tensorCartier_pow_smul (hDe2 : DerivationStatementTwo) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C₁ C₂ : Cv K Ω) (hC₁ : C₁.IsCurveModel) (hC₂ : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (ρ : Ω) :
    ∀ t : TensorFunctionField C₁ C₂, C2 p Δ₁ Δ₂ (ρ ^ p • t) = ρ • C2 p Δ₁ Δ₂ t := by
  have hCa := cartierOperatorStatement_of_derivation hDe2
  have hTn := tensorDifferentialAuxiliaryA_of_cartierOperator hCa
  have hm := (hCa p K k Ω hp hU C₁ hC₁ Δ₁).2.1.2.1
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x x' =>
    rw [TensorProduct.smul_tmul', cartierTensor_tmul hTn hp hU C₁ C₂ hC₁ hC₂ Δ₁ Δ₂,
      cartierTensor_tmul hTn hp hU C₁ C₂ hC₁ hC₂ Δ₁ Δ₂, TensorProduct.smul_tmul', Algebra.smul_def,
      Algebra.smul_def, map_pow, hm]
  | add t t' h1 h2 => rw [smul_add, map_add, map_add, h1, h2, smul_add]

theorem sectionIsCartierCombination_of_rationalPart (hDe2 : DerivationStatementTwo) (hs : SectionsSpannedByRationalPart) (hc : CartierPreservesRationalPart) (hpj : CoeffProjectionRationalPart) :
    SectionIsCartierCombination := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS hG L hL hG2 a D e₁ e₂ c₁ c₂ hgen fa hk₁ hk₂
    hFL t htU htL
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hC₁ : C₁.IsCurveModel := hS.1
  have hC₂ : C₂.IsCurveModel := hS.2.1
  have hK2 : K2 T S.π₁ S.π₂ a D := ⟨⟨e₁, c₁, hk₁⟩, ⟨e₂, c₂, hk₂⟩⟩
  obtain ⟨t₀, ht₀, rfl⟩ := (hG.2 a hgen).1 D hK2 |>.2.2 t htU
  have hspan := hs p K k Ω hp hU h T hT C₁ C₂ S U hS hG L hL hG2 a D e₁ e₂ c₁ c₂ hgen fa hk₁ hk₂ hFL
  have ht₀' : t₀ ∈ Submodule.span Ω ((U (p • a) (p • D) : Set (TensorFunctionField C₁ C₂)) ∩ RationalTensorSubgroup C₁ C₂ L) := by
    rw [← hspan]; exact ht₀
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 ht₀'
  choose ρ hρ using fun i => IsAlgClosed.exists_pow_nat_eq (f i) hp.pos
  have hsum : C2 p S.Δ₁ S.Δ₂ t₀ = ∑ i, ρ i • C2 p S.Δ₁ S.Δ₂ (g i : TensorFunctionField C₁ C₂) := by
    rw [← hfg, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hρ i, tensorCartier_pow_smul hDe2 hp hU C₁ C₂ hC₁ hC₂ S.Δ₁ S.Δ₂]
  obtain ⟨l, hl⟩ := hpj p K k Ω hp hU C₁ C₂ hC₁ hC₂ L hL r ρ (fun i => C2 p S.Δ₁ S.Δ₂ (g i)) _
    htL (fun i => hc p K k Ω hp hU C₁ C₂ hC₁ hC₂ S.Δ₁ S.Δ₂ L hL _ (g i).2.2) hsum
  exact ⟨r, l, fun i => g i, fun i => ⟨(g i).2.1, (g i).2.2⟩, hl⟩

end PadicSections.G.Mv
