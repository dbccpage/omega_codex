import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.FamilyProperty
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.TwoForms

noncomputable section

open Classical

namespace PadicSections.G.BiformFamilyDimension

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.DoubleCartierSemilinear PadicSections.G.GaloisActionBiforms PadicSections.G.CartierIterateStablePart PadicSections.G.StablePartMultiplication

def FamilyDimensionConstant : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ (G : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ G →
  ∀ (b b' : T.M) (D D' : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) b → T.Gen h (k0 K k Ω) b' →
    K2 T π₁ π₂ b D → K2 T π₁ π₂ b' D' → Module.finrank Ω (G b D) = Module.finrank Ω (G b' D')

def Mst : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂)
    (D : C₁.Dv × C₂.Dv), ∀ t ∈ StableTensorDifferentials p Δ₁ Δ₂ D, ∃ t' ∈ StableTensorDifferentials p Δ₁ Δ₂ (p • D), C2 p Δ₁ Δ₂ t' = t

def CartierSurjectiveIffInjective : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂)
    (W W' : Submodule Ω (TensorFunctionField C₁ C₂)), FiniteDimensional Ω W → FiniteDimensional Ω W' →
    (∀ t ∈ W, C2 p Δ₁ Δ₂ t ∈ W') → Module.finrank Ω W = Module.finrank Ω W' →
    ((∀ t ∈ W', ∃ t' ∈ W, C2 p Δ₁ Δ₂ t' = t) ↔ (∀ t ∈ W, C2 p Δ₁ Δ₂ t = 0 → t = 0))

def Mnz : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T),
  ∀ (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D → ¬ DichotomyFirstCase p Δ₁ Δ₂ T U a D →
    U a D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D) ≠ ⊥

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem fam_meet (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hDe2 : DerivationStatementTwo) (hp : p.Prime) (hUm : IsUniversalDomain p K k Ω)
    {h : ℕ} {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂)
    {π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)}
    (hU : Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U) :
    Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ (fun a D => U a D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) := by
  intro a D hG hK
  obtain ⟨c1, c2, c3, c4, c5⟩ := hU a D hG hK
  have sp := fun {D : C₁.Dv × C₂.Dv} {t : TensorFunctionField C₁ C₂} (ht : t ∈ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) =>
    mem_stablePart_of_mem_span hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ D ht
  refine ⟨inf_le_left.trans c1, fun y hy => ?_, ?_, ?_, ?_⟩
  · exact congrArg (· ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) (c2 y hy)
  · intro f f' E hf hf' hE₁ hE₂ t ht
    rw [Submodule.mem_inf] at ht ⊢
    exact ⟨c3 f f' E hf hf' hE₁ hE₂ t ht.1, Submodule.subset_span
      (tmul_mul_mem_stablePart hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ D E f f' hE₁ hE₂ (sp ht.2))⟩
  · intro σ hσ t ht
    rw [Submodule.mem_inf] at ht ⊢
    exact ⟨c4 σ hσ t ht.1, Submodule.subset_span
      (tensorGalois_mem_stablePart hTn2 hDe2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ σ D (sp ht.2))⟩
  · intro t ht
    rw [Submodule.mem_inf] at ht ⊢
    exact ⟨c5 t ht.1, Submodule.subset_span (tensorCartier_mem_stablePart hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ D (sp ht.2))⟩

theorem unramifiedTowerFamily_biforms (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hDe2 : DerivationStatementTwo) (hp : p.Prime) (hUm : IsUniversalDomain p K k Ω)
    {h : ℕ} {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂)
    (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) :
    Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ (fun _ D => TensorDifferentials Δ₁ Δ₂ D) := by
  intro a D _ _
  refine ⟨le_refl _, fun _ _ => rfl, fun f f' E _ _ hE₁ hE₂ t ht => tmul_mul_mem_biforms Δ₁ Δ₂ D E f f' hE₁ hE₂ t ht,
    fun σ _ t ht => tensorGalois_mem_biforms hTn2 hDe2 hp hUm h1 h2 Δ₁ Δ₂ σ D t ht,
    fun t ht => tensorCartier_mem_biforms hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ D t ht⟩

theorem point_divisor_relation_nsmul (hKtc : Ktc) (hp : p.Prime) (hUm : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π)
    {b : T.M} {D : C.Dv} (hK : HasThetaPullbackDatum C T π b D) : ∀ n : ℕ, 1 ≤ n → HasThetaPullbackDatum C T π (n • b) (n • D) := by
  obtain ⟨e, c, hc⟩ := hK
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [zero_add, one_smul, one_smul]
      exact ⟨e, c, hc⟩
    · obtain ⟨e', c', hc'⟩ := ih hpos
      obtain ⟨e'', hc''⟩ := hKtc p K k Ω hp hUm C hC h T hT π hπ _ _ _ _ _ _ _ _ hc' hc
      refine ⟨e'', c' * c, ?_⟩
      rw [succ_nsmul, succ_nsmul]
      exact hc''

end PadicSections.G.BiformFamilyDimension
