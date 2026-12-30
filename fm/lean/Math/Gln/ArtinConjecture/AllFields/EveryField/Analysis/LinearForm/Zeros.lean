import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TrivialZeros.Main
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ}




variable {θ : E.𝔸 Λ} {z ϖ : Kˣ} {ω a : Λ} {n q : ℕ} {χ : Chars G C} {m : Emb p K → ℤ}

variable (hρ : P.IsSub ρ)
include hρ


variable (hι : IsPointWithWeightVariable K ι)
include hι

theorem Eig.dilate (hz : (z : K) = p) (h : Eig F P ρ S Z (P.ctr ρ z) 1 ω) (big : ∀ σ ∈ cmType K P.s, P.big ≤ m σ) (hχ : χ ∈ hyp C S.π (cmType K P.s) m) (n : ℕ) :
    thetaU S ι P ρ Z χ = ((χ (S.π z) : C) ^ N • ι ω) ^ n *
      ∑' α, dilate n (tt F P.s fun x => (χ (S.π x.det) : C)⁻¹ • ev ι (poleMeasure Z α (P.hk ρ 1 x)) χ) α := TrivialZeros.eig_dilate hρ hι hz h big hχ n

theorem Eig.zero (ho : P.o = true) (hN : 2 ≤ N) (hϖ : IsUnif ϖ q) (hn : n ≠ 0) (h : Eig F P ρ S Z (P.hk ρ (dg N (N - 1) ϖ)) n a)
    (big : ∀ σ ∈ cmType K P.s, (N + ∑ i, P.𝒱.hw i : ℕ) ≤ m σ) (neg : ∀ σ ∈ cmType K !P.s, m σ ≤ 0) (hχ : S.Lifts χ (algHom (m · + P.k)))
    (e : (χ (S.π ϖ) : C) • ι a = algebraMap ℂ_[p] A (n * (cycPow P.k (ϖ : K) : PadicAlgCl p) * algHom m ϖ)) : thetaU S ι P ρ Z χ = 0 :=
  TrivialZeros.eig_zero hρ hι ho hN hϖ hn h big neg hχ e

theorem Eig.zero_companion (ho : P.o = false) (h0 : algebraMap (NormalClosureIntegers K)[X] B .X = 0) (hϖ : IsUnif ϖ q) (hn : n ≠ 0)
    (h : Eig F P ρ S Z (P.hk ρ (dg N 1 ϖ)) n a) (hω : Eig F P ρ S Z (P.ctr ρ ϖ) 1 ω)
    (sing : ∃ h c : ℕ, ∀ (d : GL (Fin N) K →₀ NormalClosureIntegers K) (e : ℕ), ↑d.support ⊆ plus N K false →
      (∀ g ∈ doms N K P.s h, ‖d.sum fun x a => algebraMap _ ℂ_[p] a * algHom m x.det * g x‖ ≤ (p : ℝ)⁻¹ ^ (e + c)) →
      (p : B) ^ e ∣ d.sum fun x a => Polynomial.C a • ρ (dg N 0 x.det * idOrInverseTranspose false x))
    (hχ : S.Lifts χ (algHom (m · + P.k - (∑ i, P.𝒱.hw i : ℕ))))
    (e : (χ (S.π ϖ) : C) • ι (a * ω) = algebraMap ℂ_[p] A (n * (cycPow (P.k * (1 - N)) (ϖ : K) : PadicAlgCl p) * algHom m ϖ)) :
    thetaU S ι P ρ Z χ = 0 := TrivialZeros.eig_companion hρ hι ho h0 hϖ hn h hω sing hχ e

end ArtinAllFields.EF.An
