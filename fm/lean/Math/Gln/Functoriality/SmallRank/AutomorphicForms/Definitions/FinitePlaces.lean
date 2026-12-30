import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinDefs
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {v : Pl K}
section gen
variable {H : Type} [Group H]
def IsIsomorphicRep (ρ ρ' : Rp H) : Prop := ∃ e : ρ.Y ≃ₗ[ℂ] ρ'.Y, ∀ g y, e (ρ.π g y) = ρ'.π g (e y)
def IsDual (ρ ρ' : Rp H) : Prop :=
  ∃ B : ρ.Y →ₗ[ℂ] ρ'.Y →ₗ[ℂ] ℂ, B ≠ 0 ∧ ∀ g y y', B (ρ.π g y) (ρ'.π g y') = B y y'
def twC (ρ : Rp H) (c : H →* ℂˣ) : Rp H where
  Y := ρ.Y
  π := { toFun := fun g => (c g : ℂ) • ρ.π g
         map_one' := by simp
         map_mul' := fun g h => by simp [smul_smul, mul_comm] }
def Fixes (ρ : Rp H) (J : Subgroup H) : Prop := ∃ y : ρ.Y, y ≠ 0 ∧ ∀ k ∈ J, ρ.π k y = y
end gen
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def IsLocalCentralCharacter (ρ : Rp (GLv ι v)) (ω : (Fv K v)ˣ →* ℂˣ) : Prop :=
  ∀ z, ρ.π (GeneralLinearGroup.scalar ι z) = (ω z : ℂ) • 1
def centralCharacterNegOne (ρ : Rp (GLv ι v)) : ℂ :=
  Classical.epsilon fun c : ℂ => ρ.π (GeneralLinearGroup.scalar ι (-1)) = c • 1
def SCusp [LinearOrder ι] (ρ : Rp (GLv ι v)) : Prop := ∀ c : ι, (∃ b, c < b) → ∀ y : ρ.Y,
  y ∈ Submodule.span ℂ {x | ∃ u ∈ SymplecticTransfer.unipotentRadicalGL (fun a => if a ≤ c then 1 else 0) (Fv K v), ∃ y',
    x = ρ.π u y' - y'}
def Iw (v : Pl K) (n : ℕ) : Subgroup (GLv (Fin n) v) := Subgroup.closure
  {g | g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ ∀ a b, b < a → ‖g.val a b‖ < 1}
variable {n m : ℕ}
def Wh (ρ : Rp (GLv (Fin n) v)) (ψ : AddChar (Fv K v) Circle) : Set (GLv (Fin n) v → ℂ) :=
  {W | ∃ Λ : ρ.Y →ₗ[ℂ] ℂ, (∀ u, SymplecticTransfer.UniT u → ∀ y, Λ (ρ.π u y) = (ψ (SymplecticTransfer.supA u.val) : ℂ) * Λ y) ∧
    ∃ y, W = fun g => Λ (ρ.π g y)}
def Generic (ρ : Rp (GLv (Fin n) v)) (ψ : AddChar (Fv K v) Circle) : Prop := ∃ W ∈ Wh ρ ψ, W ≠ 0
def toGL {A : Type} [CommRing A] (M : Matrix (Fin n) (Fin n) A) : GL (Fin n) A :=
  Classical.epsilon fun g => g.val = M
def tilde (W : GLv (Fin n) v → ℂ) (g : GLv (Fin n) v) : ℂ := W (SymplecticTransfer.Jn n _ * toGL (g⁻¹).valᵀ)
def intN (f : GLv (Fin m) v → ℂ) : ℂ := ∑' μ : Fin m → ℤ, ((SymplecticTransfer.δnh v μ ^ 2)⁻¹ : ℝ) *
  ∫ k : SymplecticTransfer.IntegralGLSubgroup v (Fin m), f (SymplecticTransfer.tμ m v μ * k.1) ∂SymplecticTransfer.normalizedHaar (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) Set.univ
def selfDualVolume₂ (ψ : AddChar (Fv K v) Circle) : ℝ :=
  (sSup {r : ℝ | ∃ x : Fv K v, ‖x‖ = r ∧ ∀ y, ‖y‖ ≤ r → ψ y = 1}) ^ (-1 / 2 : ℝ)
instance (priority := high) matrixMeasurableSpace {a b : ℕ} : MeasurableSpace (Fin a → Fin b → Fv K v) := borel _
def blk (n : ℕ) {j : ℕ} (h : GLv (Fin m) v) (x : Fin j → Fin m → Fv K v) : GLv (Fin n) v :=
  toGL (of fun a b => if hb : b.val < m then
      (if ha : a.val < m then h.val ⟨a, ha⟩ ⟨b, hb⟩ else
        if hj : a.val - m < j then x ⟨a - m, hj⟩ ⟨b, hb⟩ else 0)
    else if a = b then 1 else 0)
def partialLongWeylElement₂ (n m : ℕ) (v : Pl K) : GLv (Fin n) v := toGL (of fun a b =>
  if a.val < m then (if a = b then 1 else 0) else if a.val + b.val + 1 = n + m then 1 else 0)
def PsiJ (ψ : AddChar (Fv K v) Circle) (j : ℕ) (W : GLv (Fin n) v → ℂ) (W' : GLv (Fin m) v → ℂ)
    (s : ℂ) : ℂ := intN fun h => ((selfDualVolume₂ ψ ^ (j * m) : ℝ) *
      ∫ x : Fin j → Fin m → Fv K v, W (blk n h x) ∂SymplecticTransfer.normalizedAddHaar _ {x | ∀ a b, ‖x a b‖ ≤ 1}) * W' h *
    (‖h.val.det‖ : ℂ) ^ (s - ((n : ℂ) - m) / 2)
def PsiE (W W' : GLv (Fin n) v → ℂ) (Φ : (Fin n → Fv K v) → ℂ) (s : ℂ) : ℂ :=
  intN fun g => W g * W' g * Φ (SymplecticTransfer.eA n _ ᵥ* g.val) * (‖g.val.det‖ : ℂ) ^ s
def hat (ψ : AddChar (Fv K v) Circle) (Φ : (Fin n → Fv K v) → ℂ) (y : Fin n → Fv K v) : ℂ :=
  (selfDualVolume₂ ψ ^ n : ℝ) * ∫ x, Φ x * (ψ (x ⬝ᵥ y) : ℂ) ∂SymplecticTransfer.integralVectorHaar n v
def Quot (v : Pl K) (P : Polynomial ℂ) (Ψ e : ℂ → ℂ) : Prop := LocalFactorsTheory.IsLaurentPolynomialInPower (SymplecticTransfer.qv v) e ∧
  ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → e s = Ψ s * P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s))
def GeneratesLFactorIdeal (v : Pl K) (𝓘 : Set (ℂ → ℂ)) (P : Polynomial ℂ) : Prop := P.eval 0 = 1 ∧
  (∀ Ψ ∈ 𝓘, ∃ e, Quot v P Ψ e) ∧ ∃ Ψ ∈ Submodule.span ℂ 𝓘, Quot v P Ψ 1
def LEpsilonFactorsOfLt (ρ : Rp (GLv (Fin n) v)) (ρ' : Rp (GLv (Fin m) v)) (ψ : AddChar (Fv K v) Circle)
    (P Pd : Polynomial ℂ) (ε : ℂ → ℂ) : Prop :=
  GeneratesLFactorIdeal v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, Ψ = PsiJ ψ 0 W W'} P ∧
  GeneratesLFactorIdeal v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, Ψ = PsiJ ψ 0 (tilde W) (tilde W')} Pd ∧
  ∀ W ∈ Wh ρ ψ, ∀ W' ∈ Wh ρ' ψ⁻¹, ∀ e e', Quot v P (PsiJ ψ 0 W W') e →
    Quot v Pd (PsiJ ψ (n - m - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ n m v) (tilde W)) (tilde W')) e' →
    ∀ s, e' (1 - s) = centralCharacterNegOne ρ' ^ (n - 1) * ε s * e s
def LEpsilonFactorsOfEq (ρ ρ' : Rp (GLv (Fin n) v)) (ψ : AddChar (Fv K v) Circle)
    (P Pd : Polynomial ℂ) (ε : ℂ → ℂ) : Prop :=
  GeneratesLFactorIdeal v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, ∃ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v, Ψ = PsiE W W' Φ} P ∧
  GeneratesLFactorIdeal v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, ∃ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v, Ψ = PsiE (tilde W) (tilde W') Φ} Pd ∧
  ∀ W ∈ Wh ρ ψ, ∀ W' ∈ Wh ρ' ψ⁻¹, ∀ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v, ∀ e e', Quot v P (PsiE W W' Φ) e →
    Quot v Pd (PsiE (tilde W) (tilde W') (hat ψ Φ)) e' →
    ∀ s, e' (1 - s) = centralCharacterNegOne ρ' ^ (n - 1) * ε s * e s
def HasPairLAndEpsilonFactors (ρ : Rp (GLv (Fin n) v)) (ρ' : Rp (GLv (Fin m) v)) (ψ : AddChar (Fv K v) Circle)
    (P Pd : Polynomial ℂ) (ε : ℂ → ℂ) : Prop :=
  (m < n ∧ LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε) ∨ (n < m ∧ LEpsilonFactorsOfLt ρ' ρ ψ P Pd ε) ∨ ∃ h : m = n, LEpsilonFactorsOfEq ρ (h ▸ ρ') ψ P Pd ε
def triv (H : Type) [Group H] : Rp H := ⟨ℂ, 1⟩
def borel (n : ℕ) : SymplecticTransfer.Blocks n := ⟨n, id, monotone_id, Function.surjective_id⟩
def IsSt (ρ : Rp (GLv (Fin n) v)) : Prop := ρ.Good ∧ ∃ z : ℂ,
  AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace (borel n) (fun _ => triv _) fun i : Fin n => z - rhoB n i) ρ
end AutomorphicRepresentationsGL
