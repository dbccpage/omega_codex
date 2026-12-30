import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.DiracSums
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.CoefficientLift
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Vanishing
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.VanishingLimit
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.PointEvaluation
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.FormLimit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
open ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedCommRing A] [NormedAlgebra ℂ_[p] A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

theorem sym_core (hι : IsPointWithWeightVariable K ι) (hS : S.IsUniv) {h a : ℕ} (H : P.Holds F h a) :
    ∀ᶠ y in farOn ℂ_[p] 𝔈 S P.s P.big, ∀ φ : GL (Fin N) K → Iwasawa Λ G, P.IsCoef φ → ∀ α β γ,
      E.val ι (mu F (!P.s) S Λ (algebraMap _ _ ∘ (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G))) β *
              mu F P.s S Λ (algebraMap _ _ ∘ φ) α) y.2 * tn F P.s (fun x => ev ι (P.hiIn (Iwasawa Λ G) x) y.2) y.1 γ =
        E.val ι (mu F (!P.s) S Λ (algebraMap _ _ ∘ (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G))) β *
              mu F P.s S Λ (algebraMap _ _ ∘ P.hiIn (Iwasawa Λ G)) γ) y.2 * tn F P.s (fun x => ev ι (φ x) y.2) y.1 α := by
  filter_upwards [dirac (A := A) hS hι H, Par.sym F P hS H] with y D Y φ hφ α β γ
  obtain ⟨T, c, h1, h2, h3⟩ := D α β γ
  have cls : ∀ (w : ℕ) (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), ω.w = w → ∀ x ∈ iwahoriSubgroup₈ K N, ω.y = mats x.val →
      Tendsto (fun n => ∑ t ∈ T n, c n t * (Polynomial.aeval ω.w t.2 * P.coef f ω t.1)) atTop (𝓝 0) := by
    intro w f ω hw x hx hy
    obtain ⟨⟨φ₀, e₀⟩, ψ₀, e₁⟩ := coef_lift P w f ω hw x hx hy
    have k := h3 w f ω hw x hx hy φ₀ ψ₀ e₀ e₁
    rwa [Y w f ω hw x hx hy φ₀ ψ₀ e₀ e₁ α β γ, sub_self] at k
  obtain ⟨j, hj, ⟨M, hM⟩, ok⟩ := point_hom (A := A) (Λ := Λ) hι y.2
  have k := carry_lim P j hM ok φ hφ T c (vanish P T c h2 cls)
  simp only [hj] at k
  exact sub_eq_zero.1 (tendsto_nhds_unique (h1 φ hφ) k)

end ArtinAllFieldsProofs.AnalyticCoefficientValues
