import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.DualBasesStatement
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.PointDescent
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.DegreeZero
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXRIs
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B] {Y : TiltedEllipticCover E B}
theorem reading_eq_comp_of_points_differ (hU0 : U0) (hW1 : W1) (hN1 : N1) (U : TiltedModelCover X Y) {i : Fin M.n} {u w : PtL a (M.Fb i)} {J J' : CoverHom E S}
    (hJ : IsInducedByPoint X E i u J) (hJ' : IsInducedByPoint X E i w J') (G : Module.End ℚ_[l] E.toSv.Z) (δ : AddMonoid.End (Pt (algebraMap κ B a)))
    (hG : ∀ z n, Y.β (G z) n = δ (Y.β z n))
    (hpu : ∀ x ∈ P0 B (U.L i), pu _ (U.up i w) x = δ (pu _ (U.up i u) x)) : J' = G ∘ₗ J := by
  apply LinearMap.ext
  intro z
  apply Y.be.1
  funext n
  rw [((hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i w).2.2 J' hJ').2 z n, LinearMap.comp_apply, hG,
    ((hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u).2.2 J hJ).2 z n]
  exact hpu _ (partClass_mem_degreeZero hW1 hN1 U z n i)
end PXRIs
theorem stableUnderQuaternions_of (hT1 : T1) (hU0 : U0) (hW1 : W1) (hN1 : N1) : StableUnderQuaternions := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U q j hj
  induction hj using AddSubgroup.closure_induction with
  | mem J hJ =>
    obtain ⟨i, u, hJ⟩ := hJ
    have hRe : IsRationalEndomorphism _ (Set.range (algebraMap κ B)) (Y.I' q) := by
      fin_cases q
      · exact Y.tt.2.1.1
      · exact Y.tt.2.1.2.1
    have hXt := U.xt.1 i
    have hRt : HasCoordsIn₂ (Set.range (algebraMap (M.Fb i) (U.L i))) (U.up i u) := rt_range_im _ _ u
    obtain ⟨-, hT2⟩ := hT1 l κ (M.Fb i) B (U.L i) hXt a ε E.ok.2.1 (U.up i u) hRt
    obtain ⟨u', hu'R, hu'⟩ := hT2 _ hRe
    obtain ⟨w, hw⟩ := exists_im_eq_of_rt_range (algebraMap (M.Fb i) (U.L i)) (algebraMap (M.Fb i) (U.L i)).injective
      (hXt.2.2.2.2.2.2.2.2 a) u' hu'R
    have hw' : U.up i w = u' := hw
    obtain ⟨Jw, hJw, -⟩ := (hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i w).2.1
    have e := reading_eq_comp_of_points_differ hU0 hW1 hN1 U hJ hJw (Y.I q) (Y.I' q) (fun z n => Y.tt.2.2 q z n)
      (fun x hx => by rw [hw']; exact hu' x hx)
    rw [← e]
    exact AddSubgroup.subset_closure ⟨i, w, hJw⟩
  | zero => rw [LinearMap.comp_zero]; exact zero_mem _
  | add j j' _ _ h1 h2 => rw [LinearMap.comp_add]; exact add_mem h1 h2
  | neg j _ h => rw [LinearMap.comp_neg]; exact neg_mem h
end PadicSections.G.LocalCurveModels
