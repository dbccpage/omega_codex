import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Zeros
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.ValueFormula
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

theorem cont_value (hρ : P.IsSub ρ) (hι : IsPointWithWeightVariable K ι) (h : HasBdry F P ρ S Z θ) (hz : (z : K) = p) (hω : Eig F P ρ S Z (P.ctr ρ z) 1 ω)
    (hw : HasAdicSumModPowers (fun α => mu F P.s S Λ (fun x => algebraMap _ _ (poleMeasure Z α (P.hk ρ 1 x))) α) θ)
    (hdiv : ∀ (n : ℕ) (x : E.𝔸 Λ), n ≠ 0 → (n * x).IsOver → x.IsOver)
    (sc : IsScal C F S P.s b ι l c (P.hiIn Λ)) (hb : P.big ≤ b) :
    ∀ᶠ y in farOn C 𝔈 S P.s b, thetaU (C := C) S ι P ρ Z y.2 =
      ev ι (ω • Iwasawa.of Λ (S.π z ^ N)) y.2 ^ (y.1.n / 2) * c y.1 * E.val ι (l * θ) y.2 :=
  cval.cont_value_aux hρ hι hz hω hw hdiv sc hb

end ThetaMeasures.MeasureCoefficientBound
