import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.ZetaMeasureAdditivity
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

open Classical in
theorem poleMeasure_spec (α : Pole p (F.Idx N)) (v : B) (U : OpenSubgroup G) (g : G) :
    (Iwasawa.proj U (poleMeasure Z α v)).coeff g = Z fun c β => if g⁻¹ * c ∈ U ∧ β = α then v else 0 :=
  PoleMeasureCoefficients.poleMeasure_spec Z α v U g

theorem poleMeasure_cont (hρ : P.IsSub ρ) (α : Pole p (F.Idx N)) :
    ArtinAllFields.EF.Op.IsCont (E.𝕀 Λ) fun x => algebraMap (Iwasawa Λ G) (E.𝔸 Λ) (poleMeasure Z α (P.hk ρ 1 x)) := by
  obtain ⟨c, hc⟩ := zm.pow_dvd_heckeFunction_mul_sub₂ (P := P) hρ
  refine Overconvergence.isCont (h := c) (a := 1) (fun x hx => ?_) fun e x u hu => ?_
  · rw [zm.hk_eq_zero_of_notMem_cpt hx, zm.poleMeasure_zero₂, map_zero]
  · rw [one_mul] at hu
    rw [← map_sub, ← zm.poleMeasure_sub₂]
    simpa only [map_pow, map_natCast] using map_dvd (algebraMap (Iwasawa Λ G) (E.𝔸 Λ)) (zm.poleMeasure_dvd Z α (hc e x u hu))

end ThetaMeasures.MeasureCoefficientBound
