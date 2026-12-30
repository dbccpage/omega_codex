import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.Statement
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

def EvalAtGenerators (M : GaussModel b F) (x : F) (G : Polynomial (Polynomial Ω)) : F :=
  G.eval₂ (Polynomial.aeval M.t : Polynomial Ω →ₐ[Ω] F).toRingHom x

def IsIntegralGenerator (M : GaussModel b F) (x : F) (P : Polynomial (Polynomial Ω)) : Prop :=
  P.Monic ∧ P.natDegree = Module.finrank Ω⟮M.t⟯ F ∧ EvalAtGenerators M x P = 0 ∧
    IntermediateField.adjoin Ω {M.t, x} = ⊤

def IsIntegralPlanePoint (b : ConstantFieldWithResidueMap l Ω κ) (P : Polynomial (Polynomial Ω)) (c ξ : Ω) : Prop :=
  ‖b.j c‖ ≤ 1 ∧ (P.map (Polynomial.evalRingHom c)).eval ξ = 0

def EvalAtPoint (G : Polynomial (Polynomial Ω)) (c ξ : Ω) : Ω := (G.map (Polynomial.evalRingHom c)).eval ξ

def MonomialSpan₂ (M : GaussModel b F) (x : F) (m : ℕ) : Submodule Ω F :=
  Submodule.span Ω {f | ∃ a ≤ m, ∃ i < Module.finrank Ω⟮M.t⟯ F, f = M.t ^ a * x ^ i}

def IsOrthonormalInMonomialSpan (M : GaussModel b F) (x : F) (m N : ℕ) (lam : Fin N → F) : Prop :=
  (∀ k, lam k ∈ MonomialSpan₂ M x m) ∧ (∀ k i, lam k ∈ M.V i) ∧
  ∀ c : Fin N → Ω, (∀ k, ‖b.j (c k)‖ ≤ 1) → (∃ k, ‖b.j (c k)‖ = 1) →
    ∃ i, (M.V i).valuation (∑ k, algebraMap Ω F (c k) * lam k) = 1

end

def MonicRootsInFiniteFreeAlgebra : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (r : ℕ) (P : Fin r → Polynomial R), (∀ j, (P j).Monic) →
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B), Module.Free R B ∧ Module.Finite R B ∧
    ∃ y : Fin r → B, (∀ j, (P j).eval₂ (algebraMap R B) (y j) = 0) ∧
      ∀ (φ : R →+* S) (ξ : Fin r → S), (∀ j, ((P j).map φ).eval (ξ j) = 0) →
        ∃ ψ : B →+* S, ψ.comp (algebraMap R B) = φ ∧ ∀ j, ψ (y j) = ξ j

def SpecializedCharpolyRootsAreValues : Prop := ∀ (R B Ω : Type) [CommRing R] [CommRing B] [Algebra R B] [Module.Free R B] [Module.Finite R B]
  [Field Ω] [IsAlgClosed Ω] (φ : R →+* Ω) (D : B) (z : Ω),
  (((LinearMap.mulLeft R D).charpoly).map φ).eval z = 0 ↔ ∃ ψ : B →+* Ω, ψ.comp (algebraMap R B) = φ ∧ ψ D = z

def MaxRootNormAttained : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (r : ℕ)
  (ch : Polynomial (MvPolynomial (Fin r) Ω)), ch.Monic → 0 < ch.natDegree →
  ∃ (c : Fin r → Ω) (ξ : Ω), (∀ j, ‖b.j (c j)‖ ≤ 1) ∧ (ch.map (MvPolynomial.eval c)).eval ξ = 0 ∧
    (∀ (c' : Fin r → Ω) (ξ' : Ω), (∀ j, ‖b.j (c' j)‖ ≤ 1) → (ch.map (MvPolynomial.eval c')).eval ξ' = 0 →
      ‖b.j ξ'‖ ≤ ‖b.j ξ‖) ∧
    (∀ k < ch.natDegree, ∀ μ, ‖b.j ((ch.coeff k).coeff μ)‖ ≤ ‖b.j ξ‖ ^ (ch.natDegree - k)) ∧
    ∃ k < ch.natDegree, ∃ μ, ‖b.j ((ch.coeff k).coeff μ)‖ = ‖b.j ξ‖ ^ (ch.natDegree - k)

def SupNormEqNewtonBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (x : F) (P : Polynomial (Polynomial Ω)) (hX : IsIntegralGenerator M x P)
  (G : Polynomial (Polynomial Ω)),
  ∃ c ξ, IsIntegralPlanePoint b P c ξ ∧ (∀ c' ξ', IsIntegralPlanePoint b P c' ξ' → ‖b.j (EvalAtPoint G c' ξ')‖ ≤ ‖b.j (EvalAtPoint G c ξ)‖) ∧
    (∀ k < (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis (AdjoinRoot.mk P G)).charpoly.natDegree, ∀ μ,
      ‖b.j (((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis (AdjoinRoot.mk P G)).charpoly.coeff k).coeff μ)‖ ≤
        ‖b.j (EvalAtPoint G c ξ)‖ ^ ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis (AdjoinRoot.mk P G)).charpoly.natDegree - k)) ∧
    ∃ k < (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis (AdjoinRoot.mk P G)).charpoly.natDegree, ∃ μ,
      ‖b.j (((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis (AdjoinRoot.mk P G)).charpoly.coeff k).coeff μ)‖ =
        ‖b.j (EvalAtPoint G c ξ)‖ ^ ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis (AdjoinRoot.mk P G)).charpoly.natDegree - k)

def TensorSupNormAttained : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (x : F) (P : Polynomial (Polynomial Ω)), IsIntegralGenerator M x P →
  ∀ (r : ℕ) (K : Type) [Fintype K] (g : K → Fin r → Polynomial (Polynomial Ω)),
  ∃ c ξ : Fin r → Ω, (∀ j, IsIntegralPlanePoint b P (c j) (ξ j)) ∧ ∀ c' ξ' : Fin r → Ω, (∀ j, IsIntegralPlanePoint b P (c' j) (ξ' j)) →
    ‖b.j (∑ k, ∏ j, EvalAtPoint (g k j) (c' j) (ξ' j))‖ ≤ ‖b.j (∑ k, ∏ j, EvalAtPoint (g k j) (c j) (ξ j))‖

def SupNormIntegralityCriterion : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (x : F) (P : Polynomial (Polynomial Ω)), IsIntegralGenerator M x P → ∀ G : Polynomial (Polynomial Ω),
  ((∀ c ξ, IsIntegralPlanePoint b P c ξ → ‖b.j (EvalAtPoint G c ξ)‖ ≤ 1) → ∀ i, EvalAtGenerators M x G ∈ M.V i) ∧
  ((∀ i, (M.V i).valuation (EvalAtGenerators M x G) < 1) → ∀ c ξ, IsIntegralPlanePoint b P c ξ → ‖b.j (EvalAtPoint G c ξ)‖ < 1)

def BoundedDegreeElementFamily : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (x : F) (P : Polynomial (Polynomial Ω)), IsIntegralGenerator M x P → ∀ m : ℕ,
  ∃ lam : Fin ((m + 1) * Module.finrank Ω⟮M.t⟯ F) → F, IsOrthonormalInMonomialSpan M x m _ lam

def RiemannRochSpaceCountBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (x : F) (P : Polynomial (Polynomial Ω)), IsIntegralGenerator M x P → ∃ c₀ : ℕ, ∀ (m : ℕ)
  (lam : Fin ((m + 1) * Module.finrank Ω⟮M.t⟯ F) → F), IsOrthonormalInMonomialSpan M x m _ lam →
    (m + 1) * Module.finrank Ω⟮M.t⟯ F ≤ (m + c₀) * ∑ i, Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) + Module.finrank Ω⟮M.t⟯ F

def ExistsIntegralPrimitiveElement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), ∃ (x : F) (P : Polynomial (Polynomial Ω)), IsIntegralGenerator M x P

theorem noDefect_of_primitive_of_count_bound (hx : ExistsIntegralPrimitiveElement) (hc : BoundedDegreeElementFamily) (hd : RiemannRochSpaceCountBound) (he : ResidueDegreeSumInequality) : NoDefect₂ := by
  intro l _ Ω κ F _ _ _ _ b M
  obtain ⟨x, P, hX⟩ := hx l Ω κ F b M
  obtain ⟨c₀, hc₀⟩ := hd l Ω κ F b M x P hX
  have hS := he l Ω κ F b M
  set n := Module.finrank Ω⟮M.t⟯ F
  set S := ∑ i, Module.finrank κ⟮M.red i M.t⟯ (M.Fb i)
  by_contra hne
  have hlt : S + 1 ≤ n := by omega
  obtain ⟨lam, hlam⟩ := hc l Ω κ F b M x P hX (c₀ * n + 1)
  have h1 := hc₀ (c₀ * n + 1) lam hlam
  have h2 : (c₀ * n + 1 + c₀) * (S + 1) ≤ (c₀ * n + 1 + c₀) * n := Nat.mul_le_mul_left _ hlt
  nlinarith

end PadicSections.G.LocalCurveModels
