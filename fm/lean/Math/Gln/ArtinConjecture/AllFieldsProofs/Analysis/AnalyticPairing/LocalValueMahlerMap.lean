import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}

theorem pair_monomial' {I A : Type} [CommRing A] (𝔣 : (I →₀ ℕ) → A) (n : I →₀ ℕ) (a : A) :
    Vec.pair 𝔣 (MvPolynomial.monomial n a) = a * 𝔣 n := by
  have e : MvPolynomial.monomial n a = a • MvPolynomial.basisMonomials I A n := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [e, LinearMap.map_smul, show Vec.pair 𝔣 = (MvPolynomial.basisMonomials I A).constr A 𝔣 from rfl,
    Module.Basis.constr_basis, smul_eq_mul]

theorem map_pair' {I A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (𝔣 : (I →₀ ℕ) → A)
    (P : MvPolynomial I A) : f (Vec.pair 𝔣 P) = Vec.pair (f ∘ 𝔣) (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial n a => rw [MvPolynomial.map_monomial, pair_monomial', pair_monomial', map_mul]; rfl
  | add P Q hP hQ => rw [map_add, map_add, map_add, map_add, hP, hQ]

theorem map_mahlerCoeff_comp {I A B : Type} [Fintype I] [CommRing A] [CommRing B] (f : A →+* B) (z : I → A)
    (𝔣 : (I →₀ ℕ) → A) (m : I →₀ ℕ) : f (Vec.mahlerCoefficient z 𝔣 m) = Vec.mahlerCoefficient (f ∘ z) (f ∘ 𝔣) m := by
  simp only [Vec.mahlerCoefficient]
  rw [map_pair']
  congr 1
  simp [map_prod, map_pow, map_sub, MvPolynomial.map_X, MvPolynomial.map_C]

theorem map_centre' {ι A B : Type} [DecidableEq ι] [CommRing A] [CommRing B] (f : A →+* B) (o : ι) (T : A) :
    f ∘ Vec.centre o T = Vec.centre o (f T) := by
  funext i
  simp only [Function.comp_apply, Vec.centre]
  split_ifs <;> simp

end ArtinAllFieldsProofs.AnalyticPairing
