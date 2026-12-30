import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.IdentityPrinciple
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

open Classical in
variable (Z) in
def poleMeasure (α : Pole p (F.Idx N)) (v : B) : Iwasawa Λ G := Classical.epsilon fun x => ∀ (U : OpenSubgroup G) (g : G),
  (Iwasawa.proj U x).coeff g = Z fun c β => if g⁻¹ * c ∈ U ∧ β = α then v else 0

variable (S ι P ρ Z) in
def thetaU (χ : Chars G C) : A := ∑' α, tt F P.s (fun x => (χ (S.π x.det) : C)⁻¹ • ev ι (poleMeasure Z α (P.hk ρ 1 x)) χ) α

variable (P ρ) in
def Par.ctr (z : Kˣ) (x : GL (Fin N) K) : B := P.hk ρ 1 ((dg N 0 z)⁻¹ * x)

end ArtinAllFields.EF.An
