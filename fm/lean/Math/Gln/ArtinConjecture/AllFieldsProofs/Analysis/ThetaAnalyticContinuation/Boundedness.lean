import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Zeros
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.UniformDominance
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ}
  {θ : E.𝔸 Λ} {z : Kˣ} {ω : Λ}

theorem cont_bdd (hρ : P.IsSub ρ) (hι : IsPointWithWeightVariable K ι) (h : HasBdry F P ρ S Z θ) (hz : (z : K) = p) (hω : Eig F P ρ S Z (P.ctr ρ z) 1 ω)
    (sc : IsScal C F S P.s b ι l c (P.hiIn Λ)) (hb : P.big ≤ b) :
    ∀ m : Emb p K → ℤ, (∀ σ ∈ cmType K P.s, b ≤ m σ) → ∀ r < 1, ∃ M : ℝ,
      ∀ χ ∈ hyp C S.π (cmType K P.s) m ∩ Chars.ball C E.D r, ‖thetaU (C := C) S ι P ρ Z χ‖ ≤ M :=
  fun _ hm _ hr => PoleMeasureCoefficients.bdd_thetaU hρ hι hb hm hr

end ThetaMeasures.MeasureCoefficientBound
