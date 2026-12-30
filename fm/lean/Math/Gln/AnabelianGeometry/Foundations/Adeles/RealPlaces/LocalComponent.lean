import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.RealPlaces.CongruenceSubgroup
noncomputable section
open Classical Matrix NumberField TensorProduct
namespace PadicSections.G.HilbertFormsSmallSlope
open PadicSections.G.HilbertFormsHodgeTate hiding G1 IsSmallSlopeEigenform HeckeSemisimplicity
open QuaternionEmbeddingHasseTheta (FiniteAdeles₁₀ IntegralFiniteAdeles₇ ih)
open CuspFormModules (AdelicGLTwo₃ Au mk an lo IsRayCharacter₂)
open CompatibleSystemConstruction (FinitePrime₆ od)
section A
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime]
def IsLocalComponentEmbedding (j : Qc →+* ℂ_[l]) (t : HilbertQuasimodularForms.T F → FiniteAdeles₁₀ F →+* ℂ_[l]) : Prop := ∀ τ, (∀ (c : F) (b : Qc), (b : ℂ) = (τ c : ℝ) → t τ (algebraMap F _ c) = j b) ∧
  ∀ z, t τ ((1 : F) ⊗ₜ[ℤ] z) = SectionDatumSenTheory.zc (z ⟨l, Fact.out⟩)
def IsRootAndCentralCharacter (j : Qc →+* ℂ_[l]) (t : HilbertQuasimodularForms.T F → FiniteAdeles₁₀ F →+* ℂ_[l]) (V : HilbertQuasimodularForms.T F → ℤ) (M : ℕ) (e : (FiniteAdeles₁₀ F)ˣ →* ℂ_[l]ˣ) (w : (FiniteAdeles₁₀ F)ˣ →* Qcˣ) : Prop := IsLocalComponentEmbedding j t ∧ ∀ y : (FiniteAdeles₁₀ F)ˣ,
  j (w y) * e y ^ 2 = ∏ τ, t τ y ^ (V τ - 2) ∧ (∀ (c : F) (b : Qc), HilbertQuasimodularForms.IsTotallyPositiveElement c → (y : FiniteAdeles₁₀ F) = algebraMap F _ c → (b : ℂ) = Cv.hp V 2 c → (e y : ℂ_[l]) = j b) ∧
  (CuspFormModules.MemPrincipalCongruenceGLTwo M (an (y : FiniteAdeles₁₀ F)) → ‖(e y : ℂ_[l]) - 1‖ < 1) ∧ (CuspFormModules.MemPrincipalCongruenceGLTwo M (an ((y : FiniteAdeles₁₀ F) ^ 2)) → w y = 1)
def K1 (M : ℕ) (g : AdelicGLTwo₃ F) : Prop := CuspFormModules.MemPrincipalCongruenceGLTwo 1 g ∧ ∀ x ∈ [g.1 0 0 - 1, g.1 1 0, g.1 1 1 - 1], x ∈ ih (Ideal.span {(M : 𝓞 F)})
def IsUniformizerResidueSystem (𝔭 : FinitePrime₆ F) (ϖ : Fˣ) (R : Finset (𝓞 F)) : Prop := od 𝔭 ϖ = 1 ∧ ∀ b : 𝓞 F, ∃! r, r ∈ R ∧ b - r ∈ 𝔭.asIdeal
variable {X : Type} [AddCommGroup X] (ρ : AdelicGLTwo₃ F → X → X)
def AdelicUOperator (𝔭 : FinitePrime₆ F) (ϖ : Fˣ) (R : Finset (𝓞 F)) (x : X) : X := ∑ b ∈ R, ρ (lo 𝔭 (Sk.mk !![ϖ, b; 0, 1])) x
def IsEigenvectorOfLevel [Module ℂ X] (M : ℕ) (w : (FiniteAdeles₁₀ F)ˣ →* Qcˣ) (v : FinitePrime₆ F) (ϖ : Fˣ) (y : FinitePrime₆ F → ℂ) (u : ℂ) (x : X) : Prop := x ≠ 0 ∧ (∀ g, K1 M g → ρ g x = x) ∧
  (∀ z : (FiniteAdeles₁₀ F)ˣ, ρ (mk ((z : FiniteAdeles₁₀ F) • 1)) x = ((w z : Qc) : ℂ) • x) ∧ (∀ R, IsUniformizerResidueSystem v ϖ R → AdelicUOperator ρ v ϖ R x = u • x) ∧ ∀ 𝔭 p R, (M : 𝓞 F) ∉ 𝔭.asIdeal → IsUniformizerResidueSystem 𝔭 p R →
    ‖y 𝔭‖ < Ideal.absNorm 𝔭.asIdeal + 1 ∧ AdelicUOperator ρ 𝔭 p R x + ρ (lo 𝔭 (Sk.mk !![1, 0; 0, p])) x = y 𝔭 • x
end A
def E1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) (F : Type) [Field F] [NumberField F] V, l ≠ 2 → IsTotallyReal F → EvenDegreeTwoPrimesParity (F := F) j V →
  ∃ (t : _) (e : _) (w : _) (M₁ : ℕ), M₁ ≠ 0 ∧ ∀ M, M₁ ∣ M → IsRootAndCentralCharacter j t V M e w ∧
    ∀ (c : F) (z u : (FiniteAdeles₁₀ F)ˣ), CuspFormModules.MemPrincipalCongruenceGLTwo M (an (u : FiniteAdeles₁₀ F)) → algebraMap F _ c = ((z ^ 2 * u : (FiniteAdeles₁₀ F)ˣ) : FiniteAdeles₁₀ F) → IsSquare c
def UOperatorSemisimple : Prop := CuspFormModules.ForAllCuspFormModules fun F _ _ V X _ _ A => ∀ (M a : ℕ) v ϖ R (μ : ℂ) x, M ≠ 0 → (M : 𝓞 F) ∈ v.asIdeal → IsUniformizerResidueSystem v ϖ R → (∀ g, K1 M g → A.ρ g x = x) → μ ≠ 0 →
  ¬ IsOfFinOrder (μ ^ 2 / (Ideal.absNorm v.asIdeal : ℂ) ^ a) → ∀ x', x' = (AdelicUOperator (A.ρ · ·) v ϖ R)^[a] x - μ • x → (AdelicUOperator (A.ρ · ·) v ϖ R)^[a] x' = μ • x' → x' = 0
def ClassicalAdelicDictionary : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) (F : Type) [Field F] [NumberField F] V t e w (M m : ℕ), IsTotallyReal F → MultivariableSenOperator V → IsAdmissibleLevel₄ F l M →
  IsRootAndCentralCharacter j t V M e w → (∀ (c : F) (z u : (FiniteAdeles₁₀ F)ˣ), CuspFormModules.MemPrincipalCongruenceGLTwo M (an (u : FiniteAdeles₁₀ F)) → algebraMap F _ c = ((z ^ 2 * u : (FiniteAdeles₁₀ F)ˣ) : FiniteAdeles₁₀ F) → IsSquare c) →
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (A : Au F (fun τ => V τ + 2 * m) X) (φ : (𝓞 F → Qc) → X),
    ∀ B, IsHilbertModularFormCoeffs (G1 F M) (fun τ => V τ + 2 * m) B → (φ B = 0 → B = 0) ∧ (∀ g, K1 M g → A.ρ g (φ B) = φ B) ∧
      (∀ z : (FiniteAdeles₁₀ F)ˣ, A.ρ (mk ((z : FiniteAdeles₁₀ F) • 1)) (φ B) = ((w z : Qc) : ℂ) • φ B) ∧
      (∀ (c : Qc) B', IsHilbertModularFormCoeffs (G1 F M) (fun τ => V τ + 2 * m) B' → φ (c • B + B') = (c : ℂ) • φ B + φ B') ∧
      (∀ π 𝔭 p R, IsPositiveDegreeOnePrimeOneMod M π → π ∈ 𝔭.asIdeal → IsUniformizerResidueSystem 𝔭 p R → φ (HeckeTOperator (fun τ => V τ + 2 * m) π B) = Cv.hp (fun τ => V τ + 2 * m) 2 π •
        (AdelicUOperator (A.ρ · ·) 𝔭 p R (φ B) + A.ρ (lo 𝔭 (Sk.mk !![1, 0; 0, p])) (φ B))) ∧
      ∀ (ω : 𝓞 F) (a : ℕ) v ϖ R, HilbertQuasimodularForms.Pos ω → (l : 𝓞 F) ∈ v.asIdeal → IsUniformizerResidueSystem v ϖ R → CuspFormModules.MemPrincipalCongruenceGLTwo M (an (QuaternionEmbeddingHasseTheta.up ω) * (lo v (Sk.an ϖ) ^ a)⁻¹) →
        φ (HeckeUOperator ω B) = Cv.hp (fun τ => V τ + 2 * m) 2 ω • (AdelicUOperator (A.ρ · ·) v ϖ R)^[a] (φ B)
def ExistsJointEigenvector : Prop := CuspFormModules.ForAllCuspFormModules fun F _ _ V X _ _ A => ∀ (M a : ℕ) w v ϖ R (S : Set (FinitePrime₆ F)) (y₀ : FinitePrime₆ F → ℂ) (μ : ℂ) x, M ≠ 0 → (M : 𝓞 F) ∈ v.asIdeal → IsUniformizerResidueSystem v ϖ R → x ≠ 0 →
  (∀ g, K1 M g → A.ρ g x = x) → (∀ z : (FiniteAdeles₁₀ F)ˣ, A.ρ (mk ((z : FiniteAdeles₁₀ F) • 1)) x = ((w z : Qc) : ℂ) • x) → (AdelicUOperator (A.ρ · ·) v ϖ R)^[a] x = μ • x →
  (∀ 𝔭 ∈ S, ∀ p R', (M : 𝓞 F) ∉ 𝔭.asIdeal → IsUniformizerResidueSystem 𝔭 p R' → AdelicUOperator (A.ρ · ·) 𝔭 p R' x + A.ρ (lo 𝔭 (Sk.mk !![1, 0; 0, p])) x = y₀ 𝔭 • x) →
  ∃ y u x', IsEigenvectorOfLevel (A.ρ · ·) M w v ϖ y u x' ∧ u ^ a = μ ∧ ∀ 𝔭 ∈ S, y 𝔭 = y₀ 𝔭
end PadicSections.G.HilbertFormsSmallSlope
