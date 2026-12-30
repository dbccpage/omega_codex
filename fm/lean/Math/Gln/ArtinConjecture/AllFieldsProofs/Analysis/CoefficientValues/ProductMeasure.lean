import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.PairOnMonomials
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

variable (F S s) in
theorem mu₂_mul {f g : GL (Fin N) K → E.𝔸 Λ} (hf : IsCont (E.𝕀 Λ) f) (hg : IsCont (E.𝕀 Λ) g) (α β : Pole p (F.Idx N)) :
    mu₂ F S s (fun k => f k.1 * g k.2) α β = mu F s S Λ f α * mu F (!s) S Λ g β := by
  have k {s} {h : GL (Fin N) K → E.𝔸 Λ} (hh : IsCont (E.𝕀 Λ) h) (a : E.𝔸 Λ) (γ : Pole p (F.Idx N)) :
      mu F s S Λ (fun x => a * h x) γ = a * mu F s S Λ h γ := congrFun (mu_smul (f := h) hh a) γ
  have e : (fun x => f x * mu F (!s) S Λ g β) = fun x => mu F (!s) S Λ g β * f x := funext fun x => mul_comm _ _
  simp only [mu₂, k hg]
  rw [e, k hf, mul_comm]

end ArtinAllFieldsProofs.AnalyticCoefficientValues
