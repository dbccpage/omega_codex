import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.HeckeCalculus
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FunctionalCalculus.ClosedSpanOperatorsKey
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus

def SpecOut {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type}
    (T : ι → H →L[ℂ] H) (Φ : ((ι → ℂ) → ℂ) → H →L[ℂ] H) (μ : H → Measure (ι → ℂ)) : Prop := Φ 1 = 1 ∧
  (∀ w, IsFiniteMeasure (μ w) ∧ ∀ᵐ x ∂μ w, ∀ i, ‖x i‖ ≤ ‖T i‖) ∧ ∀ m, IsBoundedMeasurable₃ m →
    (∀ w, ‖Φ m w‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ w) ∧ Φ (star m) = star (Φ m) ∧ (∀ c : ℂ, Φ (c • m) = c • Φ m) ∧
    (∀ m', IsBoundedMeasurable₃ m' → Φ (m * m') = Φ m * Φ m' ∧ Φ (m + m') = Φ m + Φ m') ∧
    (∀ i, IsBoundedMeasurable₃ (fun x => x i * m x) → Φ (fun x => x i * m x) = T i * Φ m) ∧
    ∀ A : H →L[ℂ] H, (∀ i, Commute A (T i) ∧ Commute A (star (T i))) → Commute A (Φ m)

def Ops : Prop := SpecThm → SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ Sg : Finset (RamanujanSelberg.Pl k), ∃ (ι : Type) (_ : Countable ι) (T : ι → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) (π : (ι → ℂ) → Dat k)
    (Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z), Measurable π ∧
    (∀ i j, Commute (T i) (T j) ∧ Commute (T i) (star (T j))) ∧
    (∀ β, IsAdelicTestFunction₂ Sg β → ∀ i, Commute (Rop β) (T i) ∧ Commute (Rop β) (star (T i))) ∧
    (∀ (β u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u) (hv : MemLp (Z.R β u) 2 (Z.μ.restrict Z.D)), IsAdelicTestFunction₂ Sg β →
      Rop β (hu.2.2.2.toLp u) = hv.toLp (Z.R β u)) ∧
    ∀ Φ μ, SpecOut T Φ μ → ∀ (u u' : RamanujanSelberg.G k r → ℂ) ν d G (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u'), Z.IsMixedSpectralMeasure Sg u u' ν d →
      IsBoundedMeasurable₃ G → ∫ x, G x * d x ∂ν = inner ℂ (hu'.2.2.2.toLp u') (Φ (G ∘ π) (hu.2.2.2.toLp u))


def Fn : Prop := SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z => ∀ Sg : Finset (RamanujanSelberg.Pl k),
  (∀ v ∉ Sg, ∀ g : GL (Fin r) (v.adicCompletion k), ∃ T : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z, ∀ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u),
    ∃ hv : Z.L2 Sg (RamanujanSelberg.hecke v g u), T (hu.2.2.2.toLp u) = hv.2.2.2.toLp (RamanujanSelberg.hecke v g u)) ∧
  (∀ v ∉ Sg, ∀ (g : GL (Fin r) (v.adicCompletion k)) (u u' : RamanujanSelberg.G k r → ℂ), Z.L2 Sg u → Z.L2 Sg u' →
    ∫ x in Z.D, RamanujanSelberg.hecke v g u x * star (u' x) ∂Z.μ = ∫ x in Z.D, u x * star (RamanujanSelberg.hecke v g⁻¹ u' x) ∂Z.μ) ∧
  (∀ β, IsAdelicTestFunction₂ Sg β → ∃ R : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z, ∀ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u)
    (hv : MemLp (Z.R β u) 2 (Z.μ.restrict Z.D)), R (hu.2.2.2.toLp u) = hv.toLp (Z.R β u)) ∧
  (∀ β, IsAdelicTestFunction₂ Sg β → ∀ v ∉ Sg, ∀ (g : GL (Fin r) (v.adicCompletion k)) (u : RamanujanSelberg.G k r → ℂ), Z.L2 Sg u →
    Z.R β (RamanujanSelberg.hecke v g u) = RamanujanSelberg.hecke v g (Z.R β u))

def HeckeBoundedOnSphericalL2 : Prop := SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z => ∀ Sg : Finset (RamanujanSelberg.Pl k),
  ∀ v ∉ Sg, ∀ g : GL (Fin r) (v.adicCompletion k), ∃ T : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z, ∀ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u),
    ∃ hv : Z.L2 Sg (RamanujanSelberg.hecke v g u), T (hu.2.2.2.toLp u) = hv.2.2.2.toLp (RamanujanSelberg.hecke v g u)
def FnAdj : Prop := SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z => ∀ Sg : Finset (RamanujanSelberg.Pl k),
  ∀ v ∉ Sg, ∀ (g : GL (Fin r) (v.adicCompletion k)) (u u' : RamanujanSelberg.G k r → ℂ), Z.L2 Sg u → Z.L2 Sg u' →
    ∫ x in Z.D, RamanujanSelberg.hecke v g u x * star (u' x) ∂Z.μ = ∫ x in Z.D, u x * star (RamanujanSelberg.hecke v g⁻¹ u' x) ∂Z.μ
def FnR : Prop := SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z => ∀ Sg : Finset (RamanujanSelberg.Pl k),
  ∀ β, IsAdelicTestFunction₂ Sg β → ∃ R : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z, ∀ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u)
    (hv : MemLp (Z.R β u) 2 (Z.μ.restrict Z.D)), R (hu.2.2.2.toLp u) = hv.toLp (Z.R β u)
def SmoothingCommutesHecke : Prop := SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z => ∀ Sg : Finset (RamanujanSelberg.Pl k),
  ∀ β, IsAdelicTestFunction₂ Sg β → ∀ v ∉ Sg, ∀ (g : GL (Fin r) (v.adicCompletion k)) (u : RamanujanSelberg.G k r → ℂ), Z.L2 Sg u →
    Z.R β (RamanujanSelberg.hecke v g u) = RamanujanSelberg.hecke v g (Z.R β u)

def Link : Prop := SpecThm → SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z => ∀ Sg : Finset (RamanujanSelberg.Pl k),
  ∃ (ι : Type) (_ : Countable ι) (hk : ι → Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k)) (π : (ι → ℂ) → Dat k),
    Measurable π ∧ (∀ i, (hk i).1 ∉ Sg) ∧ (∀ i, ∃ j, hk j = ⟨(hk i).1, (hk i).2⁻¹⟩) ∧
    ∀ T : ι → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z,
      (∀ i (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u), ∃ hv : Z.L2 Sg (RamanujanSelberg.hecke (hk i).1 (hk i).2 u),
        T i (hu.2.2.2.toLp u) = hv.2.2.2.toLp (RamanujanSelberg.hecke (hk i).1 (hk i).2 u)) →
      (∀ i w, (∀ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u), inner ℂ (hu.2.2.2.toLp u) w = 0) → T i w = 0) →
      (∀ i j, Commute (T i) (T j) ∧ Commute (T i) (star (T j))) →
      ∀ Φ μ, SpecOut T Φ μ → ∀ (u u' : RamanujanSelberg.G k r → ℂ) ν d G (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u'),
        Z.IsMixedSpectralMeasure Sg u u' ν d → IsBoundedMeasurable₃ G → ∫ x, G x * d x ∂ν = inner ℂ (hu'.2.2.2.toLp u') (Φ (G ∘ π) (hu.2.2.2.toLp u))

end ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements

namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements

theorem xCalc_of_ops (hO : Ops) : ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus.HeckeCalculusInput := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus.HeckeCalculusInput Calc
  intro hS hSat hSp hK hA k _ _ _ r Z hr Sg
  obtain ⟨ι, hι, T, π, Rop, hπ, hT, hR, hR4, hL⟩ := hO hS hSat hSp hK hA k r Z hr Sg
  obtain ⟨Φ, μ, hΦ⟩ := hS (FundamentalDomainL2 Z) ι T hT
  have hΦ' : SpecOut T Φ μ := hΦ
  have hBM : ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G → IsBoundedMeasurable₃ (G ∘ π) := fun G hG =>
    ⟨hG.1.comp hπ, hG.2.elim fun B hB => ⟨B, fun x => hB _⟩⟩
  refine ⟨fun G => Φ (G ∘ π), Rop, ?_, ?_, ?_, hR4, fun u u' ν d G hu hu' h hG => hL Φ μ hΦ' u u' ν d G hu hu' h hG⟩
  · intro G G' hG hG'
    exact ((hΦ'.2.2 _ (hBM G hG)).2.2.2.1 _ (hBM G' hG')).1
  · intro G hG
    exact (hΦ'.2.2 _ (hBM G hG)).2.1
  · intro β G hβ hG
    exact (hΦ'.2.2 _ (hBM G hG)).2.2.2.2.2 (Rop β) (hR β hβ)

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def SphericalL2Set (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) : Set (FundamentalDomainL2 Z) := {s | ∃ u, ∃ hu : Z.L2 Sg u, hu.2.2.2.toLp u = s}

theorem toLp_congr {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : f = g) : hf.toLp f = hg.toLp g := by
  subst h; rfl

end ArtinGaloisProofs.ClosedSpanOperatorsKey

namespace ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus
def HeckeOperatorsCommuteProjection : Prop := SpecThm → SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ Sg : Finset (RamanujanSelberg.Pl k), ∃ (ι : Type) (_ : Countable ι) (T : ι → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) (π : (ι → ℂ) → Dat k)
    (Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z), Measurable π ∧
    (∀ i j, Commute (T i) (T j) ∧ Commute (T i) (star (T j))) ∧
    (∀ β, IsAdelicTestFunction₂ Sg β → ∀ i, Commute (Rop β) (T i) ∧ Commute (Rop β) (star (T i))) ∧
    (∀ (β u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u) (hv : MemLp (Z.R β u) 2 (Z.μ.restrict Z.D)), IsAdelicTestFunction₂ Sg β →
      Rop β (hu.2.2.2.toLp u) = hv.toLp (Z.R β u)) ∧
    (∀ Φ μ, SpecOut T Φ μ → ∀ (u u' : RamanujanSelberg.G k r → ℂ) ν d G (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u'), Z.IsMixedSpectralMeasure Sg u u' ν d →
      IsBoundedMeasurable₃ G → ∫ x, G x * d x ∂ν = inner ℂ (hu'.2.2.2.toLp u') (Φ (G ∘ π) (hu.2.2.2.toLp u))) ∧
    ∀ i, Commute (ArtinGaloisProofs.ClosedSpanOperatorsKey.ClosedSpan₂ (ArtinGaloisProofs.ClosedSpanOperatorsKey.SphericalL2Set Z Sg)).starProjection (T i) ∧
      Commute (ArtinGaloisProofs.ClosedSpanOperatorsKey.ClosedSpan₂ (ArtinGaloisProofs.ClosedSpanOperatorsKey.SphericalL2Set Z Sg)).starProjection (star (T i))
end ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements

namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements

theorem heckeOperatorsCommuteProjection_of (hF : Fn) (hL : Link) : HeckeOperatorsCommuteProjection := by
  unfold HeckeOperatorsCommuteProjection
  intro hS hSat hSp hK hA k _ _ _ r Z hr Sg
  obtain ⟨hFa, hFb, hFc, hFd⟩ := hF hSat hSp hK hA k r Z hr Sg
  obtain ⟨ι, hι, hk, π, hπ, hkS, hkinv, hlink⟩ := hL hS hSat hSp hK hA k r Z hr Sg
  choose H hH using hFa
  choose Rf hRf using hFc
  have hP1 : ∀ w ∈ ClosedSpan₂ (SphericalL2Set Z Sg), (ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection w = w := proj_self _
  have hP0 : ∀ w ∈ (ClosedSpan₂ (SphericalL2Set Z Sg))ᗮ, (ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection w = 0 := proj_orth _
  have hPK : ∀ w, (ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection w ∈ ClosedSpan₂ (SphericalL2Set Z Sg) := Submodule.starProjection_apply_mem _
  have hSK : ∀ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u), hu.2.2.2.toLp u ∈ ClosedSpan₂ (SphericalL2Set Z Sg) :=
    fun u hu => subset_K _ ⟨u, hu, rfl⟩
  let T : ι → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z := fun i => (H (hk i).1 (hkS i) (hk i).2).comp (ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection
  have hTS : ∀ i (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u), ∃ hv : Z.L2 Sg (RamanujanSelberg.hecke (hk i).1 (hk i).2 u),
      T i (hu.2.2.2.toLp u) = hv.2.2.2.toLp (RamanujanSelberg.hecke (hk i).1 (hk i).2 u) := by
    intro i u hu
    obtain ⟨hv, e⟩ := hH (hk i).1 (hkS i) (hk i).2 u hu
    refine ⟨hv, ?_⟩
    show H (hk i).1 (hkS i) (hk i).2 ((ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection (hu.2.2.2.toLp u)) = _
    rw [hP1 _ (hSK u hu)]; exact e
  have hT0 : ∀ i, ∀ w ∈ (ClosedSpan₂ (SphericalL2Set Z Sg))ᗮ, T i w = 0 := by
    intro i w hw
    show H (hk i).1 (hkS i) (hk i).2 ((ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection w) = 0
    rw [hP0 w hw, map_zero]
  have hTK : ∀ i w, T i w ∈ ClosedSpan₂ (SphericalL2Set Z Sg) := by
    intro i w
    refine mapsTo_closedSpan _ (H (hk i).1 (hkS i) (hk i).2) ?_ _ (hPK w)
    rintro s ⟨u, hu, rfl⟩
    obtain ⟨hv, e⟩ := hH (hk i).1 (hkS i) (hk i).2 u hu
    rw [e]; exact hSK _ hv
  have hTin : ∀ i (u u' : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u'),
      inner ℂ (hu'.2.2.2.toLp u') (T i (hu.2.2.2.toLp u)) =
        ∫ x in Z.D, RamanujanSelberg.hecke (hk i).1 (hk i).2 u x * star (u' x) ∂Z.μ := by
    intro i u u' hu hu'
    obtain ⟨hv, e⟩ := hTS i u hu
    rw [e, ip]
  have hcomm : ∀ i j, T i * T j = T j * T i := by
    intro i j
    apply ext_K (SphericalL2Set Z Sg)
    · intro w hw; rw [ContinuousLinearMap.mul_apply, hT0 j w hw, map_zero]
    · intro w hw; rw [ContinuousLinearMap.mul_apply, hT0 i w hw, map_zero]
    · rintro s ⟨u, hu, rfl⟩
      rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      apply eq_of_inner _ _ _ (hTK _ _) (hTK _ _)
      rintro s ⟨u', hu', rfl⟩
      obtain ⟨hv, e⟩ := hTS j u hu
      obtain ⟨hv2, e2⟩ := hTS i u hu
      rw [e, e2, hTin i _ u' hv hu', hTin j _ u' hv2 hu']
      obtain ⟨⟨ν, d, hsp, -⟩, -⟩ := hSp k r Z hr Sg u u' hu hu'
      have hs : ∀ a b : ι, ∀ p ∈ [hk a, hk b] ++ [], p.1 ∉ Sg := by
        intro a b p hp
        simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> exact hkS _
      have h1 := hsp.2.2.2.2 [hk i, hk j] [] (hs i j)
      have h2 := hsp.2.2.2.2 [hk j, hk i] [] (hs j i)
      simp only [hkW, List.foldr_cons, List.foldr_nil] at h1 h2
      rw [← h1, ← h2]
      congr 1; ext x
      simp only [evW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hstar : ∀ j, ∃ j', star (T j) = T j' := by
    intro j
    obtain ⟨j', hj'⟩ := hkinv j
    refine ⟨j', ?_⟩
    have hsv : ∀ w ∈ (ClosedSpan₂ (SphericalL2Set Z Sg))ᗮ, star (T j) w = 0 := by
      intro w hw
      have : inner ℂ (star (T j) w) (star (T j) w) = 0 := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        exact Submodule.inner_left_of_mem_orthogonal (hTK _ _) hw
      exact inner_self_eq_zero.mp this
    apply ext_K (SphericalL2Set Z Sg) _ _ hsv (hT0 j')
    rintro s ⟨u, hu, rfl⟩
    have hm : star (T j) (hu.2.2.2.toLp u) ∈ ClosedSpan₂ (SphericalL2Set Z Sg) := by
      apply mem_K
      intro w hw
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hT0 j w hw, inner_zero_left]
    apply eq_of_inner _ _ _ hm (hTK _ _)
    rintro s ⟨u', hu', rfl⟩
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hTin j' u u' hu hu']
    obtain ⟨hv, e⟩ := hTS j u' hu'
    rw [e, ip, hj']
    dsimp only
    have := hFb (hk j).1 (hkS j) (hk j).2⁻¹ u u' hu hu'
    rw [inv_inv] at this
    exact this.symm
  let Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z := fun β =>
    if h : IsAdelicTestFunction₂ Sg β then (Rf β h).comp (ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection else 0
  have hR4 : ∀ (β u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u) (hv : MemLp (Z.R β u) 2 (Z.μ.restrict Z.D)), IsAdelicTestFunction₂ Sg β →
      Rop β (hu.2.2.2.toLp u) = hv.toLp (Z.R β u) := by
    intro β u hu hv hβ
    have hRdef : Rop β = (Rf β hβ).comp (ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection := dif_pos hβ
    rw [hRdef, ContinuousLinearMap.comp_apply, hP1 _ (hSK u hu)]
    exact hRf β hβ u hu hv
  have hRT : ∀ β, IsAdelicTestFunction₂ Sg β → ∀ i, Rop β * T i = T i * Rop β := by
    intro β hβ i
    have hRdef : Rop β = (Rf β hβ).comp (ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection := dif_pos hβ
    rw [hRdef]
    apply ext_K (SphericalL2Set Z Sg)
    · intro w hw; rw [ContinuousLinearMap.mul_apply, hT0 i w hw, map_zero]
    · intro w hw
      have a0 : ((Rf β hβ).comp (ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection) w = 0 := by
        rw [ContinuousLinearMap.comp_apply, hP0 w hw, map_zero]
      rw [ContinuousLinearMap.mul_apply, a0, map_zero]
    · rintro s ⟨u, hu, rfl⟩
      obtain ⟨hv, e⟩ := hTS i u hu
      have hRu := (hA k r Z hr Sg u hu).1 β hβ
      have hRv := (hA k r Z hr Sg _ hv).1 β hβ
      obtain ⟨hw, e2⟩ := hTS i _ hRu
      have a1 : ((Rf β hβ).comp (ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection) (hu.2.2.2.toLp u) = hRu.2.2.2.toLp (Z.R β u) := by
        rw [ContinuousLinearMap.comp_apply, hP1 _ (hSK u hu)]; exact hRf β hβ u hu _
      have a2 : ((Rf β hβ).comp (ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection) (hv.2.2.2.toLp _) = hRv.2.2.2.toLp _ := by
        rw [ContinuousLinearMap.comp_apply, hP1 _ (hSK _ hv)]; exact hRf β hβ _ hv _
      rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, e, a2, a1, e2]
      exact toLp_congr _ _ (hFd β hβ (hk i).1 (hkS i) (hk i).2 u hu)
  have hstarT : ∀ i j, Commute (T i) (T j) ∧ Commute (T i) (star (T j)) := by
    intro i j
    obtain ⟨j', hj⟩ := hstar j
    exact ⟨hcomm i j, by rw [hj]; exact hcomm i j'⟩
  have hPc : ∀ j, Commute (ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection (T j) := by
    intro j
    show _ * _ = _ * _
    refine ContinuousLinearMap.ext fun w => ?_
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hP1 _ (hTK j w)]
    show T j w = H (hk j).1 (hkS j) (hk j).2 ((ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection ((ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection w))
    rw [hP1 _ (hPK w)]
    rfl
  refine ⟨ι, hι, T, π, Rop, hπ, hstarT, ?_, hR4, ?_, ?_⟩
  · intro β hβ i
    obtain ⟨i', hi⟩ := hstar i
    exact ⟨hRT β hβ i, by rw [hi]; exact hRT β hβ i'⟩
  · refine hlink T hTS ?_ hstarT
    intro i w hw
    exact hT0 i w (orth_of _ w (by rintro s ⟨u, hu, rfl⟩; exact hw u hu))
  · intro i
    obtain ⟨i', hi⟩ := hstar i
    exact ⟨hPc i, by rw [hi]; exact hPc i'⟩

theorem ops_of (hF : Fn) (hL : Link) : Ops := by
  intro hS hSat hSp hK hA k _ _ _ r Z hr Sg
  obtain ⟨ι, hι, T, π, Rop, h1, h2, h3, h4, h5, -⟩ := heckeOperatorsCommuteProjection_of hF hL hS hSat hSp hK hA k r Z hr Sg
  exact ⟨ι, hι, T, π, Rop, h1, h2, h3, h4, h5⟩

theorem xCalc_of_fn_link (hF : Fn) (hL : Link) : ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus.HeckeCalculusInput := xCalc_of_ops (ops_of hF hL)

theorem fn_of (h1 : HeckeBoundedOnSphericalL2) (h2 : FnAdj) (h3 : FnR) (h4 : SmoothingCommutesHecke) : Fn := by
  intro hSat hSp hK hA k _ _ _ r Z hr Sg
  exact ⟨h1 hSat hSp hK hA k r Z hr Sg, h2 hSat hSp hK hA k r Z hr Sg, h3 hSat hSp hK hA k r Z hr Sg,
    h4 hSat hSp hK hA k r Z hr Sg⟩

theorem xCalc_of_parts (h1 : HeckeBoundedOnSphericalL2) (h2 : FnAdj) (h3 : FnR) (h4 : SmoothingCommutesHecke) (hL : Link) : ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus.HeckeCalculusInput :=
  xCalc_of_fn_link (fn_of h1 h2 h3 h4) hL

end ArtinGaloisProofs.ClosedSpanOperatorsKey
