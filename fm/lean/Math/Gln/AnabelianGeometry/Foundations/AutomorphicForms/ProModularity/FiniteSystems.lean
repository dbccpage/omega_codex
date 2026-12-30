import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.LatticeNeighbours

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PadicProModularity

open Classical Finset NumberField
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring RealQuadraticChain EigensystemSetClause sr IsGamma1CuspidalTuple NP)

section
variable (l : ℕ) [Fact l.Prime]

def cy (g : HE.GK ℚ) : PadicAlgCl l :=
  algebraMap ℚ_[l] (PadicAlgCl l) (((cyclotomicCharacter (HE.Cl ℚ) l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l])

def IsSqrtNearOne (s y : PadicAlgCl l) : Prop := s ^ 2 = y ∧ ‖s - 1‖ < ‖(2 : PadicAlgCl l)‖

def IsEisensteinTraceRep (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl l)) : Prop :=
  TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ S.Finite ∧ Continuous r ∧
    (∀ g : W, ‖(r g).1.trace - (1 + cy l g.1)‖ < 1 ∧ ‖(r g).1.det - cy l g.1‖ < 1) ∧
    (∀ c : W, TwoAdicTraceWeights.IsComplexConjugation₇ c.1 → (r c).1.det = -1) ∧
    ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), HE.InertAt g.1 u → UnramifiedTowerFamily.Off S u → r g = 1
end

def Mw (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ) {R : Type} [CommRing R]
    (D x : Ideal (𝓞 (Fx W)) → R) : Prop :=
  x ⊤ = 1 ∧ (∀ 𝔫, ¬ IsCoprime 𝔫 (Ideal.span {(N : 𝓞 (Fx W))}) → x 𝔫 = 0) ∧
    ∀ 𝔭 𝔫 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 →
      (¬ 𝔭 ∣ 𝔫 → x (𝔭 * 𝔫) = x 𝔭 * x 𝔫) ∧ x 𝔭 * x (𝔭 * 𝔫) = x (𝔭 ^ 2 * 𝔫) + D 𝔭 * x 𝔫

def IsNormMultiplicativeIdealSystem (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ) {R : Type} [CommRing R]
    (x : Ideal (𝓞 (Fx W)) → R) : Prop := Mw W N (fun 𝔭 => (Ideal.absNorm 𝔭 : R)) x

def IsPositiveOneModInIdeal {F : Type} [Field F] (𝔞 : Ideal (𝓞 F)) (N : ℕ) (ν : 𝓞 F) : Prop :=
  HilbertQuasimodularForms.Pos ν ∧ ν ∈ 𝔞 ∧ (N : 𝓞 F) ∣ ν - 1

def IsBoundedHouseInteger (Ω : IntermediateField ℚ Qb) (B : ℝ) (a : Qb) : Prop :=
  a ∈ Ω ∧ IsIntegral ℤ a ∧ ∀ σ : Qb ≃+* Qb, ‖((σ a : Qb) : ℂ)‖ ≤ B

def IsModularCoefficientSeries {F : Type} [Field F] [NumberField F] (V : HilbertQuasimodularForms.T F → ℤ) (ι : HilbertQuasimodularForms.T F → ℕ) (a : 𝓞 F → ℂ) : Prop :=
  ∃ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ ∧
    HilbertQuasimodularForms.IsHilbertModular Δ (fun τ => V τ - 2 * (ι τ : ℤ)) (HilbertQuasimodularForms.ev fun ν => a ν / ∏ τ : HilbertQuasimodularForms.T F, ((τ (ν : F) : ℝ) : ℂ) ^ ι τ)

section
variable (l : ℕ) [Fact l.Prime]

def IdealSystemTraceCondition (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] (r : W →* GL (Fin 2) (PadicAlgCl l)) (N : ℕ)
    (x : Ideal (𝓞 (Fx W')) → PadicAlgCl l) : Prop :=
  ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), g.1 ∈ W' → IsFrobeniusAtValuationSubring W' g.1 u → (N : 𝓞 (Fx W')) ∉ pu W' u →
    ∃ s, IsSqrtNearOne l s ((r g).1.det / (Ideal.absNorm (pu W' u) : PadicAlgCl l)) ∧ x (pu W' u) * s = (r g).1.trace

def IsProModularSystem (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ) (x : Ideal (𝓞 (Fx W)) → PadicAlgCl l) : Prop :=
  (∀ 𝔫, ‖x 𝔫‖ ≤ 1) ∧ ∃ (M : Ideal (𝓞 (Fx W)) → ℕ) (C : ℝ) (c : ℕ), (∀ 𝔞, M 𝔞 ≠ 0) ∧
    ∀ k : ℕ, ∃ (d : ℕ) (Y : Finset (Ideal (𝓞 (Fx W)) → Qb)),
      (d : ℝ) ≤ C * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) ^ c ∧ EigensystemSetClause W N M d Y ∧
      ∀ P : Ideal (𝓞 (Fx W)) →₀ ℤ, (∀ y ∈ Y, (P.sum fun 𝔫 z => (z : Qb) * y 𝔫) = 0) →
        ‖P.sum fun 𝔫 z => (z : PadicAlgCl l) * x 𝔫‖ ≤ ‖(l : PadicAlgCl l)‖ ^ k

def IsProModularOver (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] (r : W →* GL (Fin 2) (PadicAlgCl l)) : Prop :=
  2 ≤ Module.finrank ℚ (Fx W') ∧ ∃ N₀ : ℕ, N₀ ≠ 0 ∧ ∀ N : ℕ, N ≠ 0 → N₀ ∣ N →
    ∃ x : Ideal (𝓞 (Fx W')) → PadicAlgCl l, IsNormMultiplicativeIdealSystem W' N x ∧ IdealSystemTraceCondition l W W' r N x ∧ IsProModularSystem l W' N x

def IsSupportedCoefficientFamily (j : Qb →+* PadicAlgCl l) (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ)
    (x : Ideal (𝓞 (Fx W)) → PadicAlgCl l) (V : HilbertQuasimodularForms.T (Fx W) → ℤ) (𝔞 : Ideal (𝓞 (Fx W))) (c₀ : PadicAlgCl l)
    (a : 𝓞 (Fx W) → Qb) : Prop :=
  (∀ ν, a ν ≠ 0 → IsPositiveOneModInIdeal 𝔞 N ν) ∧ ∃ (Ω : IntermediateField ℚ Qb) (C : ℝ) (c : ℕ), FiniteDimensional ℚ Ω ∧
    ∀ ν, IsPositiveOneModInIdeal 𝔞 N ν → IsBoundedHouseInteger Ω ((C * ((HilbertQuasimodularForms.Tr ν : ℤ) : ℝ)) ^ c) (a ν) ∧ ∃ (p : Qb) (s : PadicAlgCl l),
      (p : ℂ) = ∏ τ : HilbertQuasimodularForms.T (Fx W), ((τ (ν : Fx W) : ℝ) : ℂ) ^ (V τ - 2) ∧ IsSqrtNearOne l s (j p) ∧
        j (a ν) = c₀ * x (Ideal.span {ν} / 𝔞) * s

def FiniteSystemStatement : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j : Qb →+* PadicAlgCl l) (N : ℕ)
  (x : Ideal (𝓞 (Fx W)) → PadicAlgCl l) (V : HilbertQuasimodularForms.T (Fx W) → ℤ) (a : 𝓞 (Fx W) → Qb),
  TwoAdicTraceWeights.IsOpenContainingConjugations W → 2 ≤ Module.finrank ℚ (Fx W) → N ≠ 0 → 4 * l ∣ N → IsNormMultiplicativeIdealSystem W N x → IsProModularSystem l W N x → IsSupportedCoefficientFamily l j W N x V ⊤ 1 a →
  ∃ ι : HilbertQuasimodularForms.T (Fx W) → ℕ, (∀ τ, 2 * (ι τ : ℤ) < V τ) ∧
    ∀ (𝔞 : Ideal (𝓞 (Fx W))) (c₀ : PadicAlgCl l) (a' : 𝓞 (Fx W) → Qb),
      IsCoprime 𝔞 (Ideal.span {(N : 𝓞 (Fx W))}) → IsSupportedCoefficientFamily l j W N x V 𝔞 c₀ a' → IsModularCoefficientSeries V ι fun ν => ((a' ν : Qb) : ℂ)

def HasIntegralTraceBounds (j : Qb →+* PadicAlgCl l) (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ))
    (r : W →* GL (Fin 2) (PadicAlgCl l)) (w : ℕ) (B : ℕ → ℝ) : Prop :=
  (∃ m : ℕ, m ≠ 0 ∧ (l = 2 ∨ ¬ l ∣ m) ∧ ∀ g : W, (r g).1.det ^ m = cy l g.1 ^ (w * m)) ∧
    ∃ Ω : IntermediateField ℚ Qb, FiniteDimensional ℚ Ω ∧
      ∀ (p f : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → UnramifiedTowerFamily.Off S u → HE.Fr p g.1 u f →
        ∃ a : Qb, IsBoundedHouseInteger Ω (B (p ^ f)) a ∧ j a = (r g).1.trace

def MatchesFrobeniusData (j : Qb →+* PadicAlgCl l) (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')]
    (r : W →* GL (Fin 2) (PadicAlgCl l)) (N : ℕ) (D a : Ideal (𝓞 (Fx W')) → Qb) : Prop :=
  ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), g.1 ∈ W' → IsFrobeniusAtValuationSubring W' g.1 u → (N : 𝓞 (Fx W')) ∉ pu W' u →
    j (a (pu W' u)) = (r g).1.trace ∧ j (D (pu W' u)) = (r g).1.det

def IsModularOfWeight₂ (j : Qb →+* PadicAlgCl l) (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')]
    (r : W →* GL (Fin 2) (PadicAlgCl l)) (w : ℕ) : Prop :=
  ∃ (N : ℕ) (D a : Ideal (𝓞 (Fx W')) → Qb) (ι : HilbertQuasimodularForms.T (Fx W') → ℕ), N ≠ 0 ∧ 4 ∣ N ∧ Mw W' N D a ∧
    MatchesFrobeniusData l j W W' r N D a ∧ (∀ τ, 2 * ι τ ≤ w) ∧ ∀ 𝔞 : Ideal (𝓞 (Fx W')),
      IsCoprime 𝔞 (Ideal.span {(N : 𝓞 (Fx W'))}) → IsModularCoefficientSeries (fun _ => (w : ℤ) + 1) ι (sr W' a 0 𝔞 N)

def HasAssociatedEigensystem (j : Qb →+* PadicAlgCl l) (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')]
    (r : W →* GL (Fin 2) (PadicAlgCl l)) : Prop :=
  ∃ (N M : ℕ) (x : Ideal (𝓞 (Fx W')) → Qb), IsGamma1CuspidalTuple W' N x ∧
    MatchesFrobeniusData l j W W' r N (fun 𝔭 => (Ideal.absNorm 𝔭 : Qb)) x ∧ M ≠ 0 ∧
    LatticeNeighbourCongruence.HasGamma0LevelOnLatticePairs (fun 𝔫 => ((x 𝔫 : Qb) : ℂ)) M ∧ LatticeNeighbourCongruence.HeckeNeighbourSumRelation (fun 𝔫 => ((x 𝔫 : Qb) : ℂ)) M
end

def PI : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl 2)),
  IsEisensteinTraceRep 2 W S r → ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')), RealQuadraticChain W W' ∧ IsProModularOver 2 W W' r

def TwoAdicRepProperty : Prop := ∀ (j : Qb →+* PadicAlgCl 2) (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ))
  (r : W →* GL (Fin 2) (PadicAlgCl 2)) (w c : ℕ), IsEisensteinTraceRep 2 W S r → HasIntegralTraceBounds 2 j W S r w (fun q => (q : ℝ) ^ c) →
  ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')), RealQuadraticChain W W' ∧ 2 ≤ Module.finrank ℚ (Fx W') ∧ IsModularOfWeight₂ 2 j W W' r w

def M2 : Prop := ∀ (j : Qb →+* PadicAlgCl 2) (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ))
  (r : W →* GL (Fin 2) (PadicAlgCl 2)), IsEisensteinTraceRep 2 W S r → HasIntegralTraceBounds 2 j W S r 1 (fun q => 2 * Real.sqrt q) →
  ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')), RealQuadraticChain W W' ∧ 2 ≤ Module.finrank ℚ (Fx W') ∧ HasAssociatedEigensystem 2 j W W' r

def IntegralTwoAdicRepProperty : Prop := ∀ (j : Qb →+* PadicAlgCl 2) (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ))
  (r : W →* GL (Fin 2) ℤ_[2]), NP W S r →
  let r' : W →* GL (Fin 2) (PadicAlgCl 2) := (Matrix.GeneralLinearGroup.map
    ((algebraMap ℚ_[2] (PadicAlgCl 2)).comp PadicInt.Coe.ringHom)).comp r
  ∃ S' : Set (ValuationSubring ℚ), IsEisensteinTraceRep 2 W S' r' ∧ HasIntegralTraceBounds 2 j W S' r' 1 (fun q => 2 * Real.sqrt q)

end PadicProModularity
end G
end PadicSections
