import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Zeros
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.ZetaMeasure
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.MeasureCoefficientBound
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.WeakLimitOverconvergence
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

theorem cont_isOver (hρ : P.IsSub ρ) (hι : IsPointWithWeightVariable K ι) (h : HasBdry F P ρ S Z θ) (hz : (z : K) = p) (hω : Eig F P ρ S Z (P.ctr ρ z) 1 ω)
    (sc : IsScal C F S P.s b ι l c (P.hiIn Λ)) (hb : P.big ≤ b)
    (hw : HasAdicSumModPowers (fun α => mu F P.s S Λ (fun x => algebraMap _ _ (poleMeasure Z α (P.hk ρ 1 x))) α) θ)
    (hdiv : ∀ (n : ℕ) (x : E.𝔸 Λ), n ≠ 0 → (n * x).IsOver → x.IsOver) : (l * θ).IsOver := by
  classical
  obtain ⟨c0, hc⟩ := ThetaMeasures.MeasureCoefficientBound.PoleMeasureCoefficients.coef_poleMeasure Z hρ
  obtain ⟨r, hr⟩ := sc.coef_over
  set a : E.𝔸 Λ := (p : E.𝔸 Λ) ^ c0 with ha
  have key : ∀ α, Bdry.Over r r ((a * l) * mu F P.s S Λ (fun x => algebraMap _ _ (poleMeasure Z α (P.hk ρ 1 x))) α) := by
    intro α
    have hφ : P.IsCoef (fun x => (p : Iwasawa Λ G) ^ c0 * poleMeasure Z α (P.hk ρ 1 x)) := by
      refine ThetaMeasures.MeasureCoefficientBound.cover.isCoef_of_coeff fun U g => ?_
      convert hc U g α using 2 with x
      rw [map_mul, map_pow, map_natCast, ← map_natCast (algebraMap Λ (Iwasawa.Level Λ U)), ← map_pow, ← Algebra.smul_def,
        MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    have h1 := hr _ hφ α
    have e : (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ fun x => (p : Iwasawa Λ G) ^ c0 * poleMeasure Z α (P.hk ρ 1 x)) =
        a • fun x => algebraMap (Iwasawa Λ G) (E.𝔸 Λ) (poleMeasure Z α (P.hk ρ 1 x)) := by
      funext x
      simp [ha]
    rw [e, mu_smul (ThetaMeasures.MeasureCoefficientBound.poleMeasure_cont hρ α) a] at h1
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc] using h1
  have h2 := ThetaMeasures.MeasureCoefficientBound.cover.over_mul_of_weakSum hw (a * l) key
  refine hdiv (p ^ c0) (l * θ) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) ⟨r, r, ?_⟩
  simpa only [ha, Nat.cast_pow, mul_assoc] using h2

end ThetaMeasures.MeasureCoefficientBound
